//! Binary circuit implementation of scalar field multiplication
//! Uses karatsuba for multiplication and pseudo mersenne prime reduction for modular reduction

use super::builder::CircuitTrait;

pub(crate) const FR_LEN: usize = 232;
pub type Fr = [usize; FR_LEN];

const REDUCTION_SPLIT: usize = 231; // 2^231 limb boundary
const THRESH: usize = 16;

#[cfg(test)]
const MOD_HEX: &str = "8000000000000000000000000000069d5bb915bcd46efb1ad5f173abdf"; // n

type Bits = Vec<usize>;

#[inline]
fn not<T: CircuitTrait>(b: &mut T, x: usize) -> usize {
    let one_gate = b.one();
    b.xor_wire(x, one_gate)
}

// ───────── unsigned ADD  (variable length, ripple-carry, 1 AND/bit) ─────────
pub(crate) fn add_unsigned<T: CircuitTrait>(b: &mut T, a: &[usize], c: &[usize]) -> Vec<usize> {
    let n = a.len().max(c.len());
    let zero = b.zero();
    let mut out = Vec::with_capacity(n + 1);
    let mut carry = zero;

    for i in 0..n {
        let ai = *a.get(i).unwrap_or(&zero);
        let ci = *c.get(i).unwrap_or(&zero);
        let (s, co) = full_add(b, ai, ci, carry);
        out.push(s);
        carry = co;
    }
    out.push(carry); // keep final carry (matches reference)
    out
}

// ───────── unsigned SUB with borrow out (1 AND/bit, 0 ORs) ─────────
// borrow_out = maj(!a, c, borrow) = borrow ^ ((!a ^ borrow) & (c ^ borrow))
fn sub_with_borrow<T: CircuitTrait>(b: &mut T, a: &[usize], c: &[usize]) -> (Vec<usize>, usize) {
    let n = a.len().max(c.len());
    let zero = b.zero();
    let one = b.one();
    let mut out = Vec::with_capacity(n);
    let mut borrow = zero;

    for i in 0..n {
        let ai = *a.get(i).unwrap_or(&zero);
        let ci = *c.get(i).unwrap_or(&zero);
        let ac = b.xor_wire(ai, ci);
        let diff = b.xor_wire(ac, borrow);
        out.push(diff);
        borrow = if borrow == zero {
            let na = b.xor_wire(ai, one);
            b.and_wire(na, ci)
        } else {
            let ab = b.xor_wire(ai, borrow);
            let nab = b.xor_wire(ab, one);
            let cb = b.xor_wire(ci, borrow);
            let t = b.and_wire(nab, cb);
            b.xor_wire(borrow, t)
        };
    }
    (out, borrow)
}

// ───────── unsigned SUB  (assumes a ≥ b, but lengths may differ, 1 AND/bit) ─────────
pub(crate) fn sub_unsigned<T: CircuitTrait>(b: &mut T, a: &[usize], c: &[usize]) -> Vec<usize> {
    let n = a.len(); // a is the minuend, guaranteed ≥ b
    let (mut out, _) = sub_with_borrow(b, a, c);
    out.truncate(n);
    out
}

/// 1-AND full adder under Free-XOR: `maj(a, b, cin) = cin ⊕ ((a ⊕ cin) ∧ (b ⊕ cin))`.
fn full_add<T: CircuitTrait>(b: &mut T, a: usize, b_: usize, cin: usize) -> (usize, usize) {
    let zero = b.zero();
    if cin == zero {
        let sum = b.xor_wire(a, b_);
        let carry = b.and_wire(a, b_);
        return (sum, carry);
    }
    let ac = b.xor_wire(a, cin);
    let sum = b.xor_wire(ac, b_);
    let bc = b.xor_wire(b_, cin);
    let t = b.and_wire(ac, bc);
    let carry = b.xor_wire(cin, t);
    (sum, carry)
}

// ───────────────────  a ≥ b   (one wire, 1 AND/bit, 0 ORs)  ─────────────────────
pub(crate) fn ge_unsigned<T: CircuitTrait>(b: &mut T, a: &[usize], c: &[usize]) -> usize {
    let (_, borrow) = sub_with_borrow(b, a, c);
    not(b, borrow)
}

/// shift-left by `k` bits  (prepend `k` zeros, keep length = v.len()+k)
///
/// * `v` – little-endian bit slice (LSB first, one wire-ID per bit)
/// * returns a fresh `Vec<usize>` with `k` leading zeros.
///
/// **Gate cost:** zero (just copies wire IDs).
pub(crate) fn emit_shl_bits<T: CircuitTrait>(b: &mut T, v: &[usize], k: usize) -> Vec<usize> {
    let zero_wire = b.zero();
    let mut out = Vec::with_capacity(v.len() + k);
    out.extend(std::iter::repeat_n(zero_wire, k)); // k leading zeros
    out.extend_from_slice(v); // then the input bits
    out
}

fn csa<T: CircuitTrait>(b: &mut T, x: usize, y: usize, z: usize) -> (usize, usize) {
    full_add(b, x, y, z) // 1-AND full adder, carry shifted ↑1
}

pub(crate) fn mul_school<T: CircuitTrait>(bld: &mut T, a: &Bits, b: &Bits) -> Bits {
    let max_len = a.len() + b.len();

    // 1. collect ANDs per column
    let mut cols: Vec<Vec<usize>> = vec![Vec::new(); max_len];
    for i in 0..a.len() {
        for j in 0..b.len() {
            let bit = bld.and_wire(a[i], b[j]);
            cols[i + j].push(bit);
        }
    }

    // 2. Wallace reduction with 3:2 CSAs
    let mut col = 0;
    while col < cols.len() {
        while cols[col].len() >= 3 {
            let (s, c) = {
                let z = cols[col].pop().unwrap();
                let y = cols[col].pop().unwrap();
                let x = cols[col].pop().unwrap();
                csa(bld, x, y, z)
            };
            cols[col].push(s);
            if col + 1 == cols.len() {
                cols.push(Vec::new());
            }
            cols[col + 1].push(c);
        }
        col += 1;
    }

    // 3. gather the two rows
    let zero = bld.zero();
    let mut row0 = Vec::with_capacity(cols.len());
    let mut row1 = Vec::with_capacity(cols.len());
    for col in cols {
        match col.as_slice() {
            [a, b] => {
                row0.push(*a);
                row1.push(*b);
            }
            [a] => {
                row0.push(*a);
                row1.push(zero);
            }
            [] => {
                row0.push(zero);
                row1.push(zero);
            }
            _ => unreachable!(),
        }
    }

    // 4. final carry‑propagate once

    add_unsigned(bld, &row0, &row1)
}

pub(crate) fn mul_kara_rec<T: CircuitTrait>(bld: &mut T, a: &Bits, b: &Bits) -> Bits {
    if a.len() <= THRESH || b.len() <= THRESH {
        return mul_school(bld, a, b);
    }
    let n = a.len().max(b.len());
    let m = n / 2; // split position

    // split a and b
    let a0: Bits = a[..m].to_vec();
    let a1: Bits = a[m..].to_vec();
    let b0: Bits = b[..m].to_vec();
    let b1: Bits = b[m..].to_vec();
    let z0 = mul_kara_rec(bld, &a0, &b0);
    let z2 = mul_kara_rec(bld, &a1, &b1);
    let a0p1 = add_unsigned(bld, &a0, &a1);
    let b0p1 = add_unsigned(bld, &b0, &b1);
    let z1 = mul_kara_rec(bld, &a0p1, &b0p1);
    let t0 = &sub_unsigned(bld, &z1, &z0);
    let t = sub_unsigned(bld, t0, &z2);
    let t1 = &emit_shl_bits(bld, &z2, 2 * m);
    let t2 = &emit_shl_bits(bld, &t, m);
    let t3 = &add_unsigned(bld, t2, &z0);
    add_unsigned(bld, t1, t3)
}

// ──────────────────────────  2-way mux  (sel ? a : b)  ────────────────────
#[inline]
fn mux<T: CircuitTrait>(b: &mut T, sel: usize, a: usize, d: usize) -> usize {
    let m0 = b.xor_wire(a, d);
    let m1 = b.and_wire(sel, m0);
    b.xor_wire(d, m1)
}
fn mux_vec<T: CircuitTrait>(b: &mut T, sel: usize, a: &[usize], d: &[usize]) -> Vec<usize> {
    a.iter().zip(d).map(|(&x, &y)| mux(b, sel, x, y)).collect()
}

#[inline]
pub(crate) fn pad_to<T: CircuitTrait>(b: &mut T, mut v: Vec<usize>, n: usize) -> Vec<usize> {
    if v.len() < n {
        v.extend(std::iter::repeat_n(b.zero(), n - v.len()));
    }
    v
}

/// t · C      with C = 0x69d5bb915bcd46efb1ad5f173abdf   (115 bit)
/// Uses the published w‑NAF‑6 table but **never propagates carries**
/// until the very end: all partial products are merged in two Wallace
/// trees (positive / negative digits).
pub(crate) fn emit_mul_const_c_csa<T: CircuitTrait>(b: &mut T, t: &[usize]) -> Vec<usize> {
    /* w‑NAF‑6 digits:  (shift , signed_digit) */
    const TABLE: &[(usize, i8)] = &[
        (0, 31),
        (6, -17),
        (12, -5),
        (18, 29),
        (24, -15),
        (33, -21),
        (40, 27),
        (48, -5),
        (56, -17),
        (63, -23),
        (69, -25),
        (78, 23),
        (84, 17),
        (91, -9),
        (98, 23),
        (104, 29),
        (111, 13),
    ];

    /* ── 1. buckets “per bit‑position” for +ve and –ve digits ───────── */
    let max_len = t.len() + 120; // generous upper bound
    let mut cols_pos: Vec<Vec<usize>> = vec![Vec::new(); max_len];
    let mut cols_neg: Vec<Vec<usize>> = vec![Vec::new(); max_len];

    for &(shift, digit) in TABLE {
        let neg = digit < 0;
        let mag = digit.unsigned_abs(); // 1 … 31 (odd)

        /* decompose ‘mag’ into its set bits  (k = Σ 2^bit) */
        for bit in 0..5 {
            if (mag >> bit) & 1 == 0 {
                continue;
            }
            let global_shift = shift + bit as usize; // (t << bit) << shift
            for (i, &w) in t.iter().enumerate() {
                let bucket = if neg { &mut cols_neg } else { &mut cols_pos };
                bucket[i + global_shift].push(w);
            }
        }
    }

    /* ── 2. Wallace‑tree reduction  (identical for pos / neg) ───────── */
    fn reduce_cols<T: CircuitTrait>(
        b: &mut T,
        mut cols: Vec<Vec<usize>>,
    ) -> (Vec<usize>, Vec<usize>) {
        let mut k = 0;
        while k < cols.len() {
            while cols[k].len() >= 3 {
                let z = cols[k].pop().unwrap();
                let y = cols[k].pop().unwrap();
                let x = cols[k].pop().unwrap();
                let (s, c) = csa(b, x, y, z);
                cols[k].push(s);
                if k + 1 == cols.len() {
                    cols.push(Vec::new());
                }
                cols[k + 1].push(c);
            }
            k += 1;
        }
        /* collect the *two* remaining rows */
        let zero = b.zero();
        let mut r0 = Vec::with_capacity(cols.len());
        let mut r1 = Vec::with_capacity(cols.len());
        for col in cols {
            match col.as_slice() {
                [a, b] => {
                    r0.push(*a);
                    r1.push(*b);
                }
                [a] => {
                    r0.push(*a);
                    r1.push(zero);
                }
                [] => {
                    r0.push(zero);
                    r1.push(zero);
                }
                _ => unreachable!(),
            }
        }
        (r0, r1)
    }

    let (p0, p1) = reduce_cols(b, cols_pos);
    let (n0, n1) = reduce_cols(b, cols_neg);

    /* ── 3. final carry‑propagate once per side ───────── */
    let pos = add_unsigned(b, &p0, &p1); // ≤ 2·|t|+120 bits
    let neg = add_unsigned(b, &n0, &n1);

    /* ── 4. compute  pos − neg  (pos ≥ neg, proof: C > 0) ──────────── */
    let len = pos.len().max(neg.len());
    let pos_pad = pad_to(b, pos, len);
    let neg_pad = pad_to(b, neg, len);

    sub_unsigned(b, &pos_pad, &neg_pad) // 3 AND/bit once
}

/// little-endian bit vector of the modulus  n
pub(crate) fn const_mod_n<T: CircuitTrait>(b: &mut T) -> Vec<usize> {
    const MOD_HEX: &str = "08000000000000000000000000000069d5bb915bcd46efb1ad5f173abdf";
    let mut out = Vec::<usize>::new();
    for ch in MOD_HEX.chars().rev() {
        let nib = ch.to_digit(16).unwrap();
        for i in 0..4 {
            let bit = (nib >> i) & 1 == 1;
            out.push(if bit { b.one() } else { b.zero() });
        }
    }
    out.truncate(FR_LEN);
    out
}

// little-endian bit vector of the 2^156
pub(crate) fn two_to_156<T: CircuitTrait>(b: &mut T) -> Vec<usize> {
    let mut out = vec![b.zero(); FR_LEN];
    out[156] = b.one();
    out
}
pub(crate) fn emit_reduce_pseudo_mersenne<T: CircuitTrait>(
    b: &mut T,
    prod: &[usize],
) -> Vec<usize> {
    /* base case: prod < 2²³¹  → already <  n  */
    if prod.len() <= REDUCTION_SPLIT {
        return prod.to_vec(); // just wires, no gates
    }

    /* split prod = t0  +  t1 · 2²³¹ */
    let t0 = prod[..REDUCTION_SPLIT].to_vec(); // low 231 bits
    let t1 = prod[REDUCTION_SPLIT..].to_vec(); // high limb

    /* p1 = (t1 · C)   with C = n − 2²³¹  (115-bit) */
    let p1_unreduced = emit_mul_const_c_csa(b, &t1);
    let p1_reduced = emit_reduce_pseudo_mersenne(b, &p1_unreduced); // recurse

    /* r1 = t0 - p1; if borrow (t0 < p1), add n mod 2^len -> t0 - p1 + n */
    let len = t0.len().max(p1_reduced.len());
    let t0_pad = pad_to(b, t0, len);
    let p1_pad = pad_to(b, p1_reduced, len);
    let n_bits = const_mod_n(b);
    let n_pad = pad_to(b, n_bits.clone(), len);
    let (r1, borrow) = sub_with_borrow(b, &t0_pad, &p1_pad);
    let r2 = add_unsigned(b, &r1, &n_pad);
    let mut r = mux_vec(b, borrow, &r2[..len], &r1);

    /* final guard: if r ≥ n, subtract once more */
    let len2 = r.len().max(n_bits.len());
    r = pad_to(b, r, len2);
    let n2 = pad_to(b, n_bits, len2);
    let (r_sub, borrow2) = sub_with_borrow(b, &r, &n2);
    r = mux_vec(b, borrow2, &r, &r_sub);

    r
}

// -----------------------------------------------------------------------------
// Public API
// -----------------------------------------------------------------------------
pub(crate) fn emit_fr_mul<T: CircuitTrait>(bld: &mut T, a: &Fr, b: &Fr) -> Fr {
    let prod = mul_kara_rec(bld, &a.to_vec(), &b.to_vec());
    let res: [usize; FR_LEN] = emit_reduce_pseudo_mersenne(bld, &prod).try_into().unwrap();
    res
}

// fr add
pub(crate) fn emit_fr_add<T: CircuitTrait>(bld: &mut T, a: &Fr, b: &Fr) -> Fr {
    let sum = add_unsigned(bld, a, b); // a+b (FR_LEN + 1 bits)
    let mut modul = const_mod_n(bld);
    modul.push(bld.zero());
    let (reduced, borrow) = sub_with_borrow(bld, &sum, &modul); // borrow = (sum < n)
    let res = mux_vec(bld, borrow, &sum[..FR_LEN], &reduced[..FR_LEN]);
    res.try_into().unwrap()
}

pub(crate) fn emit_fr_sub<T: CircuitTrait>(bld: &mut T, a: &Fr, b: &Fr) -> Fr {
    let (diff, borrow) = sub_with_borrow(bld, a, b); // borrow = (a < b)
    let modul = const_mod_n(bld);
    let diff_plus_n = add_unsigned(bld, &diff, &modul); // mod 2^FR_LEN = a - b + n when a < b
    let res = mux_vec(bld, borrow, &diff_plus_n[..FR_LEN], &diff[..FR_LEN]);
    res.try_into().unwrap()
}

pub(crate) fn emit_neg_fr_with_selector<T: CircuitTrait>(bld: &mut T, a: &Fr, neg: usize) -> Fr {
    let fr_zero = Fr::from([bld.zero(); FR_LEN]);
    let neg_a = emit_fr_sub(bld, &fr_zero, a);
    let res = mux_vec(bld, neg, &neg_a, a);
    assert_eq!(res.len(), FR_LEN);
    let res: Fr = res.try_into().unwrap();
    res
}
#[cfg(test)]
mod tests {
    use super::super::{builder::CircuitAdapter, fr_ref::frref_to_bits};

    use super::*;
    use num_bigint::{BigUint, RandomBits};
    use num_traits::Num;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    #[test]
    fn test_fr_mul() {
        let mut bld = CircuitAdapter::default();

        let a_labels: Fr = bld.fresh();
        let b_labels: Fr = bld.fresh();

        let c_labels = emit_fr_mul(&mut bld, &a_labels, &b_labels);

        for i in 0..100 {
            let mut rng = rand::thread_rng();
            let a_bi: BigUint = rng.sample(RandomBits::new((i + 1) * 2));
            let b_bi: BigUint = rng.sample(RandomBits::new((i + 1) * 2));

            let n = BigUint::from_str_radix(MOD_HEX, 16).unwrap();
            let ref_r = (&a_bi * &b_bi) % n;

            let mut witness = Vec::<bool>::new();

            let a_bits = frref_to_bits(&a_bi);
            let b_bits = frref_to_bits(&b_bi);
            witness.extend_from_slice(&a_bits);
            witness.extend_from_slice(&b_bits);

            let wires = bld.eval_gates(&witness);

            let c_bits_calc: [bool; FR_LEN] = c_labels.map(|id| wires[id]);
            assert_eq!(c_bits_calc, frref_to_bits(&ref_r));
        }
    }

    #[test]
    fn test_fr_add_batch() {
        let mut bld = CircuitAdapter::default();
        let a_labels: Fr = bld.fresh();
        let b_labels: Fr = bld.fresh();

        let c_labels = emit_fr_add(&mut bld, &a_labels, &b_labels);

        let mut rng = StdRng::seed_from_u64(42);

        for i in 0..300 {
            let a_bi: BigUint = rng.sample(RandomBits::new((i + 1) % 2));
            let b_bi: BigUint = rng.sample(RandomBits::new((i + 1) % 2));

            let n = BigUint::from_str_radix(MOD_HEX, 16).unwrap();
            let ref_r = (&a_bi + &b_bi) % n;

            let mut witness = Vec::<bool>::new();

            let a_bits = frref_to_bits(&a_bi);
            let b_bits = frref_to_bits(&b_bi);
            witness.extend_from_slice(&a_bits);
            witness.extend_from_slice(&b_bits);

            let wires = bld.eval_gates(&witness);

            let c_bits_calc: [bool; FR_LEN] = c_labels.map(|id| wires[id]);
            assert_eq!(c_bits_calc, frref_to_bits(&ref_r));
        }
    }

    #[test]
    fn test_fr_sub_batch() {
        let mut bld = CircuitAdapter::default();
        let a_labels: Fr = bld.fresh();
        let b_labels: Fr = bld.fresh();

        let c_labels = emit_fr_sub(&mut bld, &a_labels, &b_labels);

        let mut rng = StdRng::seed_from_u64(42);

        for i in 0..300 {
            let a_bi: BigUint = rng.sample(RandomBits::new((i + 1) % 2));
            let b_bi: BigUint = rng.sample(RandomBits::new((i + 1) % 2));

            let n = BigUint::from_str_radix(MOD_HEX, 16).unwrap();
            let ref_r = if a_bi >= n { (&a_bi - &b_bi) % n } else { (&a_bi + &n - &b_bi) % n };

            let mut witness = Vec::<bool>::new();

            let a_bits = frref_to_bits(&a_bi);
            let b_bits = frref_to_bits(&b_bi);
            witness.extend_from_slice(&a_bits);
            witness.extend_from_slice(&b_bits);

            let wires = bld.eval_gates(&witness);

            let c_bits_calc: [bool; FR_LEN] = c_labels.map(|id| wires[id]);
            assert_eq!(c_bits_calc, frref_to_bits(&ref_r));
        }
    }

    #[test]
    fn test_neg_fr_with_selector() {
        let a_be_bytes = vec![
            0, 0, 0, 112, 122, 134, 9, 72, 42, 50, 80, 245, 101, 17, 165, 12, 108, 176, 165, 95,
            152, 65, 135, 42, 147, 166, 230, 198, 50, 28, 173, 159,
        ];
        let a_w = BigUint::from_bytes_be(&a_be_bytes);
        let expected_neg_a_be_bytes = vec![
            0, 0, 0, 15, 133, 121, 246, 183, 213, 205, 175, 10, 154, 238, 90, 243, 147, 85, 247,
            252, 32, 212, 53, 169, 219, 84, 52, 15, 191, 86, 254, 64,
        ];

        let mut bld = CircuitAdapter::default();
        let a: Fr = bld.fresh();
        let neg: usize = bld.fresh_one();
        let neg = emit_neg_fr_with_selector(&mut bld, &a, neg);
        let stats = bld.gate_counts();
        println!("{stats}");

        let mut witness = Vec::<bool>::new();
        let awitness = frref_to_bits(&a_w);
        witness.extend_from_slice(&awitness);
        witness.push(true); // neg selector

        let wires = bld.eval_gates(&witness);
        let neg_a_bits: [bool; FR_LEN] = neg.map(|id| wires[id]);
        let neg_a_w = BigUint::from_bytes_be(&expected_neg_a_be_bytes);
        assert_eq!(neg_a_bits, frref_to_bits(&neg_a_w));
    }

    #[test]
    fn test_fr_decompose_mod() {
        // test k1 = x1/z mod r and k2 = x2/z mod r
        let k1_be_bytes = vec![
            0, 0, 0, 51, 96, 176, 10, 90, 39, 174, 104, 4, 29, 148, 187, 28, 109, 98, 171, 127,
            230, 48, 143, 66, 84, 143, 149, 177, 187, 210, 141, 20,
        ];
        let k2_be_bytes = vec![
            0, 0, 0, 26, 108, 65, 9, 244, 48, 225, 36, 47, 208, 219, 69, 144, 176, 74, 146, 191,
            44, 28, 58, 190, 137, 175, 120, 202, 225, 15, 139, 63,
        ];
        let x1_be_bytes = vec![
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 131, 96, 158, 213, 110, 156, 186, 202, 3, 203,
            165, 199, 221, 172, 156, 232, 214, 228, 39,
        ];
        let x2_be_bytes = vec![
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 174, 223, 194, 147, 141, 52, 233, 166, 56, 189,
            163, 209, 209, 141, 210, 79, 165, 145, 131,
        ];
        let z_be_bytes = vec![
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 100, 192, 131, 198, 143, 204, 6, 70, 212, 104,
            61, 59, 3, 251, 190, 41, 255, 150, 205,
        ];
        let x1 = BigUint::from_bytes_be(&x1_be_bytes);
        let x2 = BigUint::from_bytes_be(&x2_be_bytes);
        let z = BigUint::from_bytes_be(&z_be_bytes);
        let k1 = BigUint::from_bytes_be(&k1_be_bytes);
        let k2 = BigUint::from_bytes_be(&k2_be_bytes);
        let x1_neg_w = false;
        let x2_neg_w = true;
        let z_neg_w = false;

        let mut bld = CircuitAdapter::default();
        let k1_fr: Fr = bld.fresh();
        let k2_fr: Fr = bld.fresh();
        let x1_fr: Fr = bld.fresh();
        let x1_neg = bld.fresh_one();
        let x2_fr: Fr = bld.fresh();
        let x2_neg = bld.fresh_one();
        let z_fr: Fr = bld.fresh();
        let z_neg = bld.fresh_one();
        let new_x1 = emit_neg_fr_with_selector(&mut bld, &x1_fr, x1_neg);
        let new_x2 = emit_neg_fr_with_selector(&mut bld, &x2_fr, x2_neg);
        let new_z = emit_neg_fr_with_selector(&mut bld, &z_fr, z_neg);
        let k1z = emit_fr_mul(&mut bld, &k1_fr, &new_z);
        let diff1 = emit_fr_sub(&mut bld, &k1z, &new_x1);
        let k2z = emit_fr_mul(&mut bld, &k2_fr, &new_z);
        let diff2 = emit_fr_sub(&mut bld, &k2z, &new_x2);
        let stats = bld.gate_counts();
        println!("{stats}");

        let mut witness = Vec::<bool>::new();
        let k1witness = frref_to_bits(&k1);
        let k2witness = frref_to_bits(&k2);
        let x1witness = frref_to_bits(&x1);
        let x2witness = frref_to_bits(&x2);
        let zwitness = frref_to_bits(&z);

        witness.extend_from_slice(&k1witness);
        witness.extend_from_slice(&k2witness);
        witness.extend_from_slice(&x1witness);
        witness.push(x1_neg_w);
        witness.extend_from_slice(&x2witness);
        witness.push(x2_neg_w);
        witness.extend_from_slice(&zwitness);
        witness.push(z_neg_w);

        let wires = bld.eval_gates(&witness);
        let diff1_bits: [bool; FR_LEN] = diff1.map(|id| wires[id]);
        let diff2_bits: [bool; FR_LEN] = diff2.map(|id| wires[id]);
        let zero = [false; FR_LEN];
        assert_eq!(diff1_bits, zero);
        assert_eq!(diff2_bits, zero);
    }
}
