//! Natural numbers as slices of 64-bit limbs, least significant first.
//!
//! Every function accepts operands with leading zero limbs unless stated
//! otherwise. Every returned vector is trimmed.

use std::cmp::Ordering;

/// Operands with at least this many limbs are multiplied recursively.
const KARATSUBA: usize = 40;

pub(super) fn trim(limbs: &mut Vec<u64>) {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
}

fn trimmed(mut limbs: &[u64]) -> &[u64] {
    while let [head @ .., 0] = limbs {
        limbs = head;
    }
    limbs
}

/// Compares trimmed operands.
pub(super) fn compare(left: &[u64], right: &[u64]) -> Ordering {
    left.len()
        .cmp(&right.len())
        .then_with(|| left.iter().rev().cmp(right.iter().rev()))
}

pub(super) fn bits(limbs: &[u64]) -> usize {
    match trimmed(limbs) {
        [] => 0,
        limbs => 64 * limbs.len() - limbs[limbs.len() - 1].leading_zeros() as usize,
    }
}

/// Adds `right` at limb zero of `left`.
pub(super) fn add_assign(left: &mut Vec<u64>, right: &[u64]) {
    if left.len() < right.len() {
        left.resize(right.len(), 0);
    }
    if add_within(left, right) {
        left.push(1);
    }
}

/// Adds in place and returns the carry. `left` must be at least as long.
fn add_within(left: &mut [u64], right: &[u64]) -> bool {
    let (low, high) = left.split_at_mut(right.len());
    let mut carry = false;
    for (a, &b) in low.iter_mut().zip(right) {
        let (sum, first) = a.overflowing_add(b);
        let (sum, second) = sum.overflowing_add(u64::from(carry));
        *a = sum;
        carry = first | second;
    }
    for a in high {
        if !carry {
            return false;
        }
        (*a, carry) = a.overflowing_add(1);
    }
    carry
}

/// Subtracts in place. Requires `left >= right`.
pub(super) fn sub_assign(left: &mut Vec<u64>, right: &[u64]) {
    let right = trimmed(right);
    let borrow = sub_within(left, right);
    debug_assert!(!borrow);
    trim(left);
}

fn sub_within(left: &mut [u64], right: &[u64]) -> bool {
    let (low, high) = left.split_at_mut(right.len());
    let mut borrow = false;
    for (a, &b) in low.iter_mut().zip(right) {
        let (rest, first) = a.overflowing_sub(b);
        let (rest, second) = rest.overflowing_sub(u64::from(borrow));
        *a = rest;
        borrow = first | second;
    }
    for a in high {
        if !borrow {
            return false;
        }
        (*a, borrow) = a.overflowing_sub(1);
    }
    borrow
}

/// Replaces `left` by `left * factor + addend`.
pub(super) fn mul_add_word(left: &mut Vec<u64>, factor: u64, addend: u64) {
    let mut carry = addend;
    for limb in left.iter_mut() {
        let value = u128::from(*limb) * u128::from(factor) + u128::from(carry);
        *limb = value as u64;
        carry = (value >> 64) as u64;
    }
    if carry != 0 {
        left.push(carry);
    }
    trim(left);
}

/// Adds `right * factor` in place, for a sum that fits.
pub(super) fn add_multiple(left: &mut [u64], right: &[u64], factor: u64) {
    let (low, high) = left.split_at_mut(right.len());
    let mut carry = 0;
    for (slot, &limb) in low.iter_mut().zip(right) {
        let value = u128::from(limb) * u128::from(factor) + u128::from(*slot) + u128::from(carry);
        *slot = value as u64;
        carry = (value >> 64) as u64;
    }
    for slot in high {
        if carry == 0 {
            break;
        }
        let (value, overflow) = slot.overflowing_add(carry);
        *slot = value;
        carry = u64::from(overflow);
    }
    debug_assert_eq!(carry, 0);
}

pub(super) fn mul(left: &[u64], right: &[u64]) -> Vec<u64> {
    let (left, right) = (trimmed(left), trimmed(right));
    if left.is_empty() || right.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0; left.len() + right.len()];
    accumulate_product(&mut out, left, right);
    trim(&mut out);
    out
}

/// Adds a product whose value, together with `out`, fits in `out`.
fn accumulate_product(out: &mut [u64], left: &[u64], right: &[u64]) {
    let (short, long) = if left.len() <= right.len() {
        (left, right)
    } else {
        (right, left)
    };
    if short.len() < KARATSUBA {
        for (i, &a) in short.iter().enumerate() {
            add_multiple(&mut out[i..], long, a);
        }
        return;
    }
    if 2 * short.len() <= long.len() {
        for (i, part) in long.chunks(short.len()).enumerate() {
            accumulate_product(&mut out[i * short.len()..], short, part);
        }
        return;
    }
    // (a0 + a1 X)(b0 + b1 X), with the middle term from (a0 + a1)(b0 + b1).
    let half = long.len().div_ceil(2);
    let (a0, a1) = short.split_at(half);
    let (b0, b1) = long.split_at(half);
    let low = mul(a0, b0);
    let high = mul(a1, b1);
    let mut left_sum = a0.to_vec();
    add_assign(&mut left_sum, a1);
    let mut right_sum = b0.to_vec();
    add_assign(&mut right_sum, b1);
    let mut middle = mul(&left_sum, &right_sum);
    sub_assign(&mut middle, &low);
    sub_assign(&mut middle, &high);
    for (offset, part) in [(0, low), (half, middle), (2 * half, high)] {
        let carry = add_within(&mut out[offset..], &part);
        debug_assert!(!carry);
    }
}

/// Divides in place by a nonzero word and returns the remainder.
pub(super) fn div_word(limbs: &mut Vec<u64>, divisor: u64) -> u64 {
    let mut rest = 0;
    for limb in limbs.iter_mut().rev() {
        let value = u128::from(rest) << 64 | u128::from(*limb);
        *limb = (value / u128::from(divisor)) as u64;
        rest = (value % u128::from(divisor)) as u64;
    }
    trim(limbs);
    rest
}

pub(super) fn rem_word(limbs: &[u64], divisor: u64) -> u64 {
    limbs.iter().rev().fold(0, |rest, &limb| {
        ((u128::from(rest) << 64 | u128::from(limb)) % u128::from(divisor)) as u64
    })
}

/// Shifts left by fewer than 64 bits into a buffer with one more limb.
fn shift_left(limbs: &[u64], shift: u32) -> Vec<u64> {
    let mut out = Vec::with_capacity(limbs.len() + 1);
    let mut carry = 0;
    for &limb in limbs {
        out.push(limb << shift | carry);
        carry = if shift == 0 { 0 } else { limb >> (64 - shift) };
    }
    out.push(carry);
    out
}

/// Returns the quotient and leaves the remainder in `left`.
///
/// This is Knuth's algorithm D. The divisor must be nonzero.
pub(super) fn div_assign_rem(left: &mut Vec<u64>, right: &[u64]) -> Vec<u64> {
    let right = trimmed(right);
    trim(left);
    if compare(left, right) == Ordering::Less {
        return Vec::new();
    }
    if let &[word] = right {
        let rest = div_word(left, word);
        let quotient = std::mem::take(left);
        if rest != 0 {
            left.push(rest);
        }
        return quotient;
    }
    let shift = right[right.len() - 1].leading_zeros();
    let mut divisor = shift_left(right, shift);
    divisor.pop();
    let size = divisor.len();
    let mut rest = shift_left(left, shift);
    let (top, second) = (u128::from(divisor[size - 1]), u128::from(divisor[size - 2]));
    let mut quotient = vec![0; rest.len() - size];
    for j in (0..quotient.len()).rev() {
        let window = &mut rest[j..=j + size];
        let head = u128::from(window[size]) << 64 | u128::from(window[size - 1]);
        let mut guess = head / top;
        let mut left_over = head % top;
        while guess >> 64 != 0 || guess * second > (left_over << 64 | u128::from(window[size - 2]))
        {
            guess -= 1;
            left_over += top;
            if left_over >> 64 != 0 {
                break;
            }
        }
        let mut guess = guess as u64;
        let mut carry = 0_u64;
        let mut borrow = false;
        for (slot, &d) in window.iter_mut().zip(&divisor) {
            let product = u128::from(guess) * u128::from(d) + u128::from(carry);
            carry = (product >> 64) as u64;
            let (value, first) = slot.overflowing_sub(product as u64);
            let (value, second) = value.overflowing_sub(u64::from(borrow));
            *slot = value;
            borrow = first | second;
        }
        let (value, first) = window[size].overflowing_sub(carry);
        let (value, second) = value.overflowing_sub(u64::from(borrow));
        window[size] = value;
        if first | second {
            guess -= 1;
            let carry = add_within(&mut window[..size], &divisor);
            window[size] = window[size].wrapping_add(u64::from(carry));
        }
        quotient[j] = guess;
    }
    rest.truncate(size);
    if shift != 0 {
        let mut carry = 0;
        for limb in rest.iter_mut().rev() {
            let value = *limb;
            *limb = value >> shift | carry;
            carry = value << (64 - shift);
        }
    }
    trim(&mut rest);
    *left = rest;
    trim(&mut quotient);
    quotient
}

pub(super) fn gcd_word(mut a: u64, mut b: u64) -> u64 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

/// A product of Euclidean quotient steps, `(a, b) -> (Aa + Bb, Ca + Db)`.
type Steps = [i64; 4];

/// Simulates Euclid's algorithm on the leading 61 bits of `a >= b`.
///
/// Returns `None` if the leading bits do not determine even one quotient.
/// Otherwise the steps are exactly those of the full operands (Lehmer 1938,
/// in the form of Cohen, *A Course in Computational Algebraic Number Theory*,
/// algorithm 1.3.7). Entries of the matrix stay below `2^61` in magnitude.
fn lehmer_steps(a: &[u64], b: &[u64]) -> Option<Steps> {
    let shift = bits(a) - 61;
    let window = |limbs: &[u64]| {
        let limb = |i: usize| limbs.get(i).copied().unwrap_or(0);
        let pair = u128::from(limb(shift / 64 + 1)) << 64 | u128::from(limb(shift / 64));
        ((pair >> (shift % 64)) & ((1 << 61) - 1)) as i64
    };
    let (mut x, mut y) = (window(a), window(b));
    let [mut p, mut q, mut r, mut s] = [1_i64, 0, 0, 1];
    while y + r != 0 && y + s != 0 {
        let quotient = (x + p) / (y + r);
        if quotient != (x + q) / (y + s) {
            break;
        }
        (p, r) = (r, p - quotient * r);
        (q, s) = (s, q - quotient * s);
        (x, y) = (y, x - quotient * y);
    }
    (q != 0).then_some([p, q, r, s])
}

/// Computes `left * a + right * b` for a nonnegative result, with
/// `|left|, |right| < 2^61`.
fn combine(left: i64, a: &[u64], right: i64, b: &[u64]) -> Vec<u64> {
    let size = a.len().max(b.len());
    let mut out = Vec::with_capacity(size + 1);
    let mut carry = 0_i128;
    let limb = |limbs: &[u64], i: usize| limbs.get(i).copied().unwrap_or(0) as i128;
    for i in 0..size {
        let value = i128::from(left) * limb(a, i) + i128::from(right) * limb(b, i) + carry;
        out.push(value as u64);
        carry = value >> 64;
    }
    debug_assert!(carry >= 0);
    if carry != 0 {
        out.push(carry as u64);
    }
    trim(&mut out);
    out
}

pub(super) fn gcd(left: &[u64], right: &[u64]) -> Vec<u64> {
    let (mut a, mut b) = (trimmed(left).to_vec(), trimmed(right).to_vec());
    if compare(&a, &b) == Ordering::Less {
        std::mem::swap(&mut a, &mut b);
    }
    while b.len() > 1 {
        if let Some([p, q, r, s]) = lehmer_steps(&a, &b) {
            (a, b) = (combine(p, &a, q, &b), combine(r, &a, s, &b));
        } else {
            div_assign_rem(&mut a, &b);
            std::mem::swap(&mut a, &mut b);
        }
    }
    match b.as_slice() {
        [] => a,
        &[word] => vec![gcd_word(rem_word(&a, word), word)],
        _ => unreachable!("the loop leaves at most one limb"),
    }
}

/// Continues Euclid's algorithm on `(modulus, residue)` to the first remainder
/// with at most `target` bits.
///
/// Returns that remainder `n`, the magnitude of its cofactor `d` and whether
/// `n = -d * residue` rather than `n = d * residue` modulo the modulus.
pub(super) fn half_euclid(
    modulus: &[u64],
    residue: &[u64],
    target: usize,
) -> (Vec<u64>, Vec<u64>, bool) {
    let (mut a, mut b) = (trimmed(modulus).to_vec(), trimmed(residue).to_vec());
    // Cofactors of the residue alternate in sign, so magnitudes only add.
    let (mut u, mut v) = (Vec::new(), vec![1_u64]);
    let mut negative = false;
    while bits(&b) > target {
        // One simulated block lowers the bit length by at most 61.
        let steps = (bits(&b) > target + 62)
            .then(|| lehmer_steps(&a, &b))
            .flatten();
        if let Some([p, q, r, s]) = steps {
            (a, b) = (combine(p, &a, q, &b), combine(r, &a, s, &b));
            (u, v) = (
                combine(p.abs(), &u, q.abs(), &v),
                combine(r.abs(), &u, s.abs(), &v),
            );
            // The last cofactor is negative after an odd number of steps.
            negative ^= s < 0;
        } else {
            let quotient = div_assign_rem(&mut a, &b);
            std::mem::swap(&mut a, &mut b);
            add_assign(&mut u, &mul(&quotient, &v));
            std::mem::swap(&mut u, &mut v);
            negative = !negative;
        }
    }
    (b, v, negative)
}
