//! Kani proofs on finite-field Diffie-Hellman's checks and RFC 4419's
//! group choice. Compiled only under `cargo kani`, as a child module of
//! src/stdlib/protocols/ssh/transport/dh.rs, so they call the production
//! functions. Every input is symbolic within the bound each harness
//! names; no function is stubbed.

use super::*;

/// Big-endian bytes, up to three, as a number.
fn number(bytes: &[u8]) -> u32 {
    bytes.iter().fold(0, |n, &b| n << 8 | u32::from(b))
}

/// The range check on a peer's public value is `1 < value < p - 1` as
/// integers, for every value and odd prime of up to three bytes with no
/// leading zeros.
#[kani::proof]
#[kani::unwind(5)]
fn public_values_are_checked_as_integers() {
    let value_len: usize = kani::any();
    let prime_len: usize = kani::any();
    kani::assume(value_len <= 3 && prime_len >= 1 && prime_len <= 3);
    let value: [u8; 3] = kani::any();
    let prime: [u8; 3] = kani::any();
    let value = &value[..value_len];
    let prime = &prime[..prime_len];
    kani::assume(value.first().is_none_or(|&b| b != 0));
    kani::assume(prime[0] != 0 && prime[prime_len - 1] & 1 == 1);
    let (v, p) = (number(value), number(prime));
    assert!(between_one_and_prime_less_one(value, prime) == (v > 1 && v < p - 1));
}

/// RFC 4419 section 3's choice among three sizes within the bounds: the
/// size chosen is one of them; when one is at least the size asked for,
/// it is the smallest such; otherwise it is the largest. With none,
/// nothing is chosen.
#[kani::proof]
#[kani::unwind(5)]
fn the_closest_size_is_chosen() {
    let count: usize = kani::any();
    kani::assume(count <= 3);
    let sizes: [u32; 3] = kani::any();
    let sizes = &sizes[..count];
    let request = GroupRequest {
        min: 0,
        preferred: kani::any(),
        max: u32::MAX,
    };
    match best_size(sizes.iter().copied(), request) {
        None => assert!(count == 0),
        Some(best) => {
            assert!(sizes.contains(&best));
            let enough = sizes.iter().any(|&s| s >= request.preferred);
            for &size in sizes {
                if enough {
                    assert!(best >= request.preferred);
                    assert!(size < request.preferred || size >= best);
                } else {
                    assert!(size <= best);
                }
            }
        }
    }
}

/// The exponent for any amount of key material, in any group the
/// transport takes, has at least 512 bits, twice the material's, and
/// fewer than the prime's.
#[kani::proof]
fn exponents_are_twice_the_key_material_and_below_the_prime() {
    let bits: u32 = kani::any();
    kani::assume((MIN_GROUP_BITS..=MAX_GROUP_BITS).contains(&bits));
    let need: usize = kani::any();
    kani::assume(need <= 1 << 16);
    let group = DhGroup {
        prime: Cow::Borrowed(&[]),
        generator: Cow::Borrowed(&[]),
        bits,
    };
    let exponent = exponent_bits(&group, need);
    assert!(exponent < bits);
    assert!(exponent >= 512);
    assert!(exponent as usize >= (2 * 8 * need).min(bits as usize - 1));
}

/// Control: RFC 4419's rule with ties to the size asked for broken the
/// wrong way, taking any larger size over an equal one, must fail the
/// property above, and does.
#[kani::proof]
#[kani::unwind(5)]
#[kani::should_panic]
fn control_preferring_larger_over_equal_is_caught() {
    let count: usize = kani::any();
    kani::assume(count <= 3);
    let sizes: [u32; 3] = kani::any();
    let sizes = &sizes[..count];
    let preferred: u32 = kani::any();
    let wrong = sizes.iter().copied().fold(None, |best: Option<u32>, bits| {
        Some(match best {
            None => bits,
            Some(best) if bits > preferred && (best <= preferred || bits < best) => bits,
            Some(best) if best <= preferred && bits > best => bits,
            Some(best) => best,
        })
    });
    if let Some(best) = wrong {
        for &size in sizes {
            if sizes.iter().any(|&s| s >= preferred) {
                assert!(size < preferred || size >= best);
            }
        }
    }
}
