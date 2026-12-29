//! Differential tests of the limb algorithms.

use super::limbs;
use super::{Integer, Rational};
use crate::linear::noise::Noise;

fn random(noise: &mut Noise, limbs: usize) -> Integer {
    let size = noise.below(limbs + 1);
    // Long runs of equal bits reach the rare corrections in division.
    let digits = (0..size)
        .map(|_| match noise.below(4) {
            0 => u64::MAX,
            1 => 0,
            2 => 1 << noise.below(64),
            _ => noise.word(),
        })
        .collect();
    Integer::from_limbs(noise.below(2) == 1, digits)
}

#[test]
fn machine_range() {
    let edge = [
        i64::MIN,
        i64::MIN + 1,
        -2,
        -1,
        0,
        1,
        2,
        3,
        i64::MAX - 1,
        i64::MAX,
    ];
    for &a in &edge {
        for &b in &edge {
            let (x, y) = (Integer::from(a), Integer::from(b));
            let (a, b) = (i128::from(a), i128::from(b));
            assert_eq!(&x + &y, (a + b).into());
            assert_eq!(&x - &y, (a - b).into());
            assert_eq!(&x * &y, (a * b).into());
            assert_eq!(x.cmp(&y), a.cmp(&b));
            assert_eq!((-&x).to_string(), (-a).to_string());
            if b != 0 {
                assert_eq!(x.div_rem(&y), ((a / b).into(), (a % b).into()));
            }
            let mut z = x.clone();
            z.add_product(&x, &y);
            assert_eq!(z, (a + a * b).into());
        }
    }
    assert_eq!(Integer::from(i128::MIN).to_string(), i128::MIN.to_string());
    assert_eq!(Integer::from(u128::MAX).to_string(), u128::MAX.to_string());
    assert_eq!(Integer::from(u64::MAX).bits(), 64);
}

#[test]
fn ring_laws() {
    let mut noise = Noise::new(1);
    for round in 0..3_000 {
        let size = if round % 100 == 0 { 130 } else { 6 };
        let [a, b, c] = [0; 3].map(|_| random(&mut noise, size));
        assert_eq!(&(&a + &b) - &b, a);
        assert_eq!(&(&a + &b) * &c, &(&a * &c) + &(&b * &c));
        assert_eq!(&(&a - &b) * &(&a + &b), &(&a * &a) - &(&b * &b));
        let mut sum = c.clone();
        sum.add_product(&a, &b);
        assert_eq!(sum, &(&a * &b) + &c);
        if !b.is_zero() {
            let (q, r) = a.div_rem(&b);
            assert_eq!(&(&q * &b) + &r, a);
            assert!(r.abs() < b.abs());
            assert!(r.is_zero() || r.is_negative() == a.is_negative());
        }
    }
}

#[test]
fn division_corrections() {
    // Dividends just below a multiple force the trial quotient to be too big.
    let mut noise = Noise::new(2);
    for _ in 0..3_000 {
        let divisor = random(&mut noise, 4).abs();
        if divisor.is_zero() {
            continue;
        }
        let quotient = random(&mut noise, 4).abs();
        let product = &divisor * &quotient;
        assert_eq!(product.div_rem(&divisor), (quotient.clone(), Integer::ZERO));
        if !product.is_zero() {
            let below = &product - &Integer::ONE;
            let (q, r) = below.div_rem(&divisor);
            assert_eq!(q, &quotient - &Integer::ONE);
            assert_eq!(r, &divisor - &Integer::ONE);
        }
    }
}

#[test]
fn text() {
    let mut noise = Noise::new(3);
    for _ in 0..500 {
        let a = random(&mut noise, 12);
        assert_eq!(a.to_string().parse(), Ok(a));
    }
    for text in ["0", "-0", "007", "-9223372036854775808"] {
        let value: Integer = text.parse().unwrap();
        assert_eq!(value.to_i64(), text.parse().ok());
    }
    for text in ["", "-", "+1", "1 ", "--1", "1e3", "１"] {
        assert!(text.parse::<Integer>().is_err(), "{text:?}");
    }
    for text in ["1/0", "1/-2", "/2", "1/", "1/2/3", "1.5"] {
        assert!(text.parse::<Rational>().is_err(), "{text:?}");
    }
    assert_eq!("-6/4".parse(), Ok(Rational::new(-3, 2)));
    assert_eq!(format!("{:>6}", Rational::new(1, -2)), "  -1/2");
}

fn plain_gcd(mut a: Integer, mut b: Integer) -> Integer {
    while !b.is_zero() {
        (a, b) = (b.clone(), a.div_rem(&b).1);
    }
    a.abs()
}

#[test]
fn common_divisors() {
    let mut noise = Noise::new(4);
    for _ in 0..2_000 {
        let [a, b, c] = [0; 3].map(|_| random(&mut noise, 5));
        let (x, y) = (&a * &c, &b * &c);
        let common = x.gcd(&y);
        assert_eq!(common, plain_gcd(x.clone(), y.clone()));
        if !common.is_zero() {
            assert_eq!(x.div_rem(&common).1, Integer::ZERO);
            assert_eq!(&x.lcm(&y) * &common, (&x * &y).abs());
        }
    }
}

/// Compares the accelerated half algorithm with one division at a time.
#[test]
fn partial_remainders() {
    let mut noise = Noise::new(5);
    for _ in 0..2_000 {
        let modulus = &random(&mut noise, 8).abs() + &Integer::from(u128::MAX);
        let value = random(&mut noise, 8).abs().div_rem(&modulus).1;
        let target = noise.below(modulus.bits());
        let (mut a, mut b) = (modulus.clone(), value.clone());
        let (mut u, mut v) = (Integer::ZERO, Integer::ONE);
        while b.bits() > target {
            let (q, r) = a.div_rem(&b);
            (a, b) = (b, r);
            (u, v) = (v.clone(), &u - &(&q * &v));
        }
        let (n, d, negative) =
            modulus.with_limbs(|_, m| value.with_limbs(|_, x| limbs::half_euclid(m, x, target)));
        assert_eq!(Integer::from_limbs(false, n), b);
        assert_eq!(Integer::from_limbs(negative, d), v);
    }
}

#[test]
fn rational_field_laws() {
    let mut noise = Noise::new(6);
    let mut draw = |size| {
        let numerator = random(&mut noise, size);
        let denominator = &random(&mut noise, size).abs() + &Integer::ONE;
        Rational::new(numerator, denominator)
    };
    for round in 0..2_000 {
        let size = if round % 2 == 0 { 1 } else { 3 };
        let (a, b, c) = (draw(size), draw(size), draw(size));
        for x in [&a + &b, &a - &b, &a * &b] {
            assert!(!x.denominator().is_negative());
            assert!(x.numerator().gcd(x.denominator()).is_one());
        }
        assert_eq!(&(&a + &b) - &b, a);
        assert_eq!(&(&a + &b) * &c, &(&a * &c) + &(&b * &c));
        assert_eq!(a.cmp(&b), (&a - &b).numerator().cmp(&Integer::ZERO));
        if let Some(inverse) = b.recip() {
            assert_eq!(&(&a / &b) * &b, a);
            assert_eq!(&inverse * &b, Rational::ONE);
        }
    }
}
