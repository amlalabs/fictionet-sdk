//! Finite-field Diffie-Hellman: the MODP groups of RFC 3526 that RFC 8268
//! names, and the group exchange of RFC 4419.
//!
//! Exponentiation is Montgomery multiplication in constant time
//! (`crypto-bigint`), so the time it takes does not depend on the private
//! exponent. Every value the peer sends is checked against the group
//! before it is used: RFC 4253 section 8 allows only `1 < e < p - 1`, and,
//! as OpenSSH's `dh_pub_is_valid` does, a value with fewer than four bits
//! set is refused, since its logarithm is easy to find.

use std::borrow::Cow;

use crypto_bigint::{
    BoxedUint, Odd,
    modular::{BoxedMontyForm, BoxedMontyParams},
};
use p256::elliptic_curve::zeroize::Zeroizing;
use rand_chacha::{ChaCha20Rng, rand_core::Rng};

use super::TransportError;

/// The fewest bits a group may have (RFC 8270 section 3).
pub const MIN_GROUP_BITS: u32 = 2048;
/// The most bits a group may have (RFC 4419 section 3).
pub const MAX_GROUP_BITS: u32 = 8192;
/// The most bytes a group's prime takes.
pub(super) const MAX_GROUP_BYTES: usize = (MAX_GROUP_BITS / 8) as usize;
/// How many prime-sized allocations a modular exponentiation takes at
/// most, live at once: the Montgomery parameters (the modulus, one, R^2
/// and R^3 with the division that finds them), the base and its
/// Montgomery form, the window table of sixteen powers, the accumulator,
/// the exponent, and the result with its bytes. The measured peak
/// (tests/it/heap_measure.rs) is under this.
const EXPONENTIATION_WORK: usize = 40;

/// The 2048-bit MODP group of RFC 3526 section 3, as hex.
const MODP_2048_HEX: &str = concat!(
    "FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74",
    "020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F1437",
    "4FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED",
    "EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF05",
    "98DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB",
    "9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3B",
    "E39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF695581718",
    "3995497CEA956AE515D2261898FA051015728E5A8AACAA68FFFFFFFFFFFFFFFF",
);
/// The 4096-bit MODP group of RFC 3526 section 5, as hex.
const MODP_4096_HEX: &str = concat!(
    "FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74",
    "020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F1437",
    "4FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED",
    "EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF05",
    "98DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB",
    "9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3B",
    "E39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF695581718",
    "3995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33",
    "A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7",
    "ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864",
    "D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E2",
    "08E24FA074E5AB3143DB5BFCE0FD108E4B82D120A92108011A723C12A787E6D7",
    "88719A10BDBA5B2699C327186AF4E23C1A946834B6150BDA2583E9CA2AD44CE8",
    "DBBBC2DB04DE8EF92E8EFC141FBECAA6287C59474E6BC05D99B2964FA090C3A2",
    "233BA186515BE7ED1F612970CEE2D7AFB81BDD762170481CD0069127D5B05AA9",
    "93B4EA988D8FDDC186FFB7DC90A6C08F4DF435C934063199FFFFFFFFFFFFFFFF",
);
/// The 8192-bit MODP group of RFC 3526 section 7, as hex.
const MODP_8192_HEX: &str = concat!(
    "FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74",
    "020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F1437",
    "4FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED",
    "EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF05",
    "98DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB",
    "9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3B",
    "E39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF695581718",
    "3995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33",
    "A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7",
    "ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864",
    "D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E2",
    "08E24FA074E5AB3143DB5BFCE0FD108E4B82D120A92108011A723C12A787E6D7",
    "88719A10BDBA5B2699C327186AF4E23C1A946834B6150BDA2583E9CA2AD44CE8",
    "DBBBC2DB04DE8EF92E8EFC141FBECAA6287C59474E6BC05D99B2964FA090C3A2",
    "233BA186515BE7ED1F612970CEE2D7AFB81BDD762170481CD0069127D5B05AA9",
    "93B4EA988D8FDDC186FFB7DC90A6C08F4DF435C93402849236C3FAB4D27C7026",
    "C1D4DCB2602646DEC9751E763DBA37BDF8FF9406AD9E530EE5DB382F413001AE",
    "B06A53ED9027D831179727B0865A8918DA3EDBEBCF9B14ED44CE6CBACED4BB1B",
    "DB7F1447E6CC254B332051512BD7AF426FB8F401378CD2BF5983CA01C64B92EC",
    "F032EA15D1721D03F482D7CE6E74FEF6D55E702F46980C82B5A84031900B1C9E",
    "59E7C97FBEC7E8F323A97A7E36CC88BE0F1D45B7FF585AC54BD407B22B4154AA",
    "CC8F6D7EBF48E1D814CC5ED20F8037E0A79715EEF29BE32806A1D58BB7C5DA76",
    "F550AA3D8A1FBFF0EB19CCB1A313D55CDA56C9EC2EF29632387FE8D76E3C0468",
    "043E8F663F4860EE12BF2D5B0B7474D6E694F91E6DBE115974A3926F12FEE5E4",
    "38777CB6A932DF8CD8BEC4D073B931BA3BC832B68D9DD300741FA7BF8AFC47ED",
    "2576F6936BA424663AAB639C5AE4F5683423B4742BF1C978238F16CBE39D652D",
    "E3FDB8BEFC848AD922222E04A4037C0713EB57A81A23F0C73473FC646CEA306B",
    "4BCBC8862F8385DDFA9D4B7FA2C087E879683303ED5BDD3A062B3CF5B3A278A6",
    "6D2A13F83F44F82DDF310EE074AB6A364597E899A0255DC164F31CC50846851D",
    "F9AB48195DED7EA1B1D510BD7EE74D73FAF36BC31ECFA268359046F4EB879F92",
    "4009438B481C6CD7889A002ED5EE382BC9190DA6FC026E479558E4475677E9AA",
    "9E3050E2765694DFC81F56E880B96E7160C980DD98EDD3DFFFFFFFFFFFFFFFFF",
);

/// RFC 3526's primes, as bytes.
const MODP_2048: [u8; 256] = hex(MODP_2048_HEX);
const MODP_4096: [u8; 512] = hex(MODP_4096_HEX);
const MODP_8192: [u8; 1024] = hex(MODP_8192_HEX);

/// `N` bytes from `2 * N` hex digits.
const fn hex<const N: usize>(digits: &str) -> [u8; N] {
    const fn digit(d: u8) -> u8 {
        match d {
            b'0'..=b'9' => d - b'0',
            b'A'..=b'F' => d - b'A' + 10,
            _ => panic!("a hex digit"),
        }
    }
    let digits = digits.as_bytes();
    assert!(digits.len() == 2 * N);
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        out[i] = digit(digits[2 * i]) << 4 | digit(digits[2 * i + 1]);
        i += 1;
    }
    out
}

/// A Diffie-Hellman group: its prime and generator, unsigned big-endian
/// with no leading zeros. RFC 3526's groups borrow their constants.
#[derive(Clone, PartialEq, Eq)]
pub struct DhGroup {
    prime: Cow<'static, [u8]>,
    generator: Cow<'static, [u8]>,
    bits: u32,
}

impl std::fmt::Debug for DhGroup {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DhGroup").field("bits", &self.bits).finish()
    }
}

impl DhGroup {
    /// A group with this prime and generator, unsigned big-endian. Refuses
    /// an even prime, one outside [`MIN_GROUP_BITS`] to
    /// [`MAX_GROUP_BITS`], or a generator not in `1 < g < p - 1`. Whether
    /// the prime is a safe prime is the caller's to know, as OpenSSH
    /// trusts its moduli file.
    pub fn new(prime: &[u8], generator: &[u8]) -> Result<Self, TransportError> {
        let prime = trimmed(prime);
        let generator = trimmed(generator);
        let bits = bit_length(prime);
        if !(MIN_GROUP_BITS..=MAX_GROUP_BITS).contains(&bits)
            || prime.last().is_none_or(|&b| b & 1 == 0)
            || !between_one_and_prime_less_one(generator, prime)
        {
            return Err(TransportError::Crypto);
        }
        Ok(Self {
            prime: Cow::Owned(prime.to_vec()),
            generator: Cow::Owned(generator.to_vec()),
            bits,
        })
    }

    /// An RFC 3526 group, generator 2, borrowing its prime.
    const fn rfc3526(prime: &'static [u8]) -> Self {
        Self {
            prime: Cow::Borrowed(prime),
            generator: Cow::Borrowed(&[2]),
            bits: prime.len() as u32 * 8,
        }
    }

    /// The 2048-bit group of RFC 3526 section 3, generator 2: group 14.
    pub const fn modp_2048() -> Self {
        Self::rfc3526(&MODP_2048)
    }

    /// The 4096-bit group of RFC 3526 section 5, generator 2: group 16.
    pub const fn modp_4096() -> Self {
        Self::rfc3526(&MODP_4096)
    }

    /// The 8192-bit group of RFC 3526 section 7, generator 2: group 18.
    pub const fn modp_8192() -> Self {
        Self::rfc3526(&MODP_8192)
    }

    /// The prime's length in bits.
    pub fn bits(&self) -> u32 {
        self.bits
    }

    /// The prime, unsigned big-endian.
    pub fn prime(&self) -> &[u8] {
        &self.prime
    }

    /// The generator, unsigned big-endian.
    pub fn generator(&self) -> &[u8] {
        &self.generator
    }

    /// What the group holds on the heap: nothing for RFC 3526's.
    pub(super) fn heap(&self) -> usize {
        let owned = |bytes: &Cow<'static, [u8]>| match bytes {
            Cow::Owned(bytes) => bytes.capacity(),
            Cow::Borrowed(_) => 0,
        };
        owned(&self.prime) + owned(&self.generator)
    }

    /// What one exponentiation in this group allocates at most.
    pub(super) fn exponentiation_scratch(&self) -> usize {
        exponentiation_scratch(self.bits)
    }
}

/// What a client asked for in KEX_DH_GEX_REQUEST, in bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupRequest {
    /// The smallest group it accepts.
    pub min: u32,
    /// The size it prefers.
    pub preferred: u32,
    /// The largest group it accepts.
    pub max: u32,
}

impl GroupRequest {
    /// The request with its bounds brought within [`MIN_GROUP_BITS`] and
    /// [`MAX_GROUP_BITS`], or `None` for one no group can meet: bounds out
    /// of order (RFC 4419 section 3 asks `min <= n <= max`), a largest
    /// group below the minimum, or bounds that clamping leaves out of
    /// order. These are OpenSSH's checks, before and after it clamps
    /// (`input_kex_dh_gex_request` in kexgexs.c and `mm_answer_moduli`
    /// in monitor.c).
    pub fn clamped(self) -> Option<GroupRequest> {
        let GroupRequest {
            min,
            preferred,
            max,
        } = self;
        if max < min || preferred < min || max < preferred || max < MIN_GROUP_BITS {
            return None;
        }
        let clamped = GroupRequest {
            min: min.max(MIN_GROUP_BITS),
            preferred: preferred.clamp(MIN_GROUP_BITS, MAX_GROUP_BITS),
            max: max.min(MAX_GROUP_BITS),
        };
        (clamped.min <= clamped.preferred && clamped.preferred <= clamped.max).then_some(clamped)
    }
}

/// The groups a server offers for group exchange, and how it picks one.
pub trait Moduli: Send + Sync + 'static {
    /// The group for a request [`clamped`](GroupRequest::clamped) already,
    /// or `None` when there is none. `draw(n)` is uniform below `n`, from
    /// the connection's seeded randomness.
    fn choose(
        &self,
        request: GroupRequest,
        draw: &mut dyn FnMut(usize) -> usize,
    ) -> Option<DhGroup>;

    /// The most bits a group [`choose`](Self::choose) gives for this
    /// request can have. The transport pays for work in a group this
    /// large before it chooses, and refuses a larger group.
    fn most_bits(&self, request: GroupRequest) -> u32;
}

/// Groups picked by RFC 4419 section 3's rule.
#[derive(Clone, Debug)]
pub struct Groups {
    groups: Vec<DhGroup>,
}

impl Groups {
    /// These groups.
    pub fn new(groups: impl IntoIterator<Item = DhGroup>) -> Self {
        Self {
            groups: groups.into_iter().collect(),
        }
    }

    /// RFC 3526's groups 14, 16 and 18: what a server that keeps no list
    /// of its own offers.
    pub const RFC3526: [DhGroup; 3] = [
        DhGroup::modp_2048(),
        DhGroup::modp_4096(),
        DhGroup::modp_8192(),
    ];

    /// The groups, in order.
    pub fn groups(&self) -> &[DhGroup] {
        &self.groups
    }

    /// RFC 4419 section 3's rule over `groups`: among those within the
    /// request's bounds, the smallest larger than the size it prefers,
    /// or else the largest; one of that size at random. `None` when no
    /// group is within the bounds.
    pub fn choose_among<'a>(
        groups: &'a [DhGroup],
        request: GroupRequest,
        draw: &mut dyn FnMut(usize) -> usize,
    ) -> Option<&'a DhGroup> {
        let within = || {
            groups
                .iter()
                .filter(move |g| (request.min..=request.max).contains(&g.bits))
        };
        let best = best_size(within().map(|g| g.bits), request)?;
        let count = within().filter(|g| g.bits == best).count();
        let which = draw(count);
        within().filter(|g| g.bits == best).nth(which)
    }
}

/// RFC 4419 section 3's choice of size among `sizes`, all within the
/// request's bounds: the smallest at least the size asked for, or else
/// the largest; `None` when there are none.
pub(super) fn best_size(sizes: impl Iterator<Item = u32>, request: GroupRequest) -> Option<u32> {
    sizes.fold(None, |best, bits| {
        Some(match best {
            None => bits,
            Some(best)
                if bits >= request.preferred && (best < request.preferred || bits < best) =>
            {
                bits
            }
            Some(best) if best < request.preferred && bits > best => bits,
            Some(best) => best,
        })
    })
}

impl Moduli for Groups {
    fn choose(
        &self,
        request: GroupRequest,
        draw: &mut dyn FnMut(usize) -> usize,
    ) -> Option<DhGroup> {
        Self::choose_among(&self.groups, request, draw).cloned()
    }

    /// The request's largest: a group outside its bounds is never chosen.
    fn most_bits(&self, request: GroupRequest) -> u32 {
        request.max
    }
}

/// What one exponentiation in a group of `bits` bits allocates at most.
pub(super) fn exponentiation_scratch(bits: u32) -> usize {
    EXPONENTIATION_WORK * precision_bytes(bits)
}

/// One side's ephemeral exponent and the public value it gives.
pub(super) struct Exponent {
    /// The private exponent, unsigned big-endian.
    secret: Zeroizing<Vec<u8>>,
    /// Its length in bits.
    secret_bits: u32,
    /// `g^x mod p`, unsigned big-endian with no leading zeros.
    pub(super) public: Vec<u8>,
}

impl Exponent {
    /// What [`Exponent`] holds for a group of `bits` bits, at most.
    pub(super) fn most_held(bits: u32) -> usize {
        2 * precision_bytes(bits)
    }

    /// What it holds.
    pub(super) fn held(&self) -> usize {
        self.secret.capacity() + self.public.capacity()
    }
}

/// The bits of a private exponent for `need` bytes of key material:
/// twice the bits of the material, as RFC 4419 section 6.2 asks, and at
/// least 512, below the prime's length. This is OpenSSH's `dh_gen_key`.
fn exponent_bits(group: &DhGroup, need: usize) -> u32 {
    let need = u32::try_from(need.saturating_mul(8))
        .unwrap_or(u32::MAX)
        .max(256);
    need.saturating_mul(2).min(group.bits - 1)
}

/// Draws a private exponent for `need` bytes of key material and its
/// public value `g^x mod p`.
pub(super) fn generate(
    group: &DhGroup,
    need: usize,
    rng: &mut ChaCha20Rng,
) -> Result<Exponent, TransportError> {
    let secret_bits = exponent_bits(group, need);
    let len = secret_bits.div_ceil(8) as usize;
    let mut secret = Zeroizing::new(vec![0; len]);
    loop {
        rng.fill_bytes(&mut secret);
        // Exactly `secret_bits` bits: the top one set, any above it clear.
        let excess = len as u32 * 8 - secret_bits;
        secret[0] &= 0xff >> excess;
        secret[0] |= 0x80 >> excess;
        let public = power(group, group.generator(), &secret, secret_bits)?;
        // A value the peer would refuse is drawn again, as it is
        // vanishingly rare.
        if valid_public(group, &public) {
            return Ok(Exponent {
                secret,
                secret_bits,
                public,
            });
        }
    }
}

/// The shared secret `e^x mod p` for the peer's public value `peer`,
/// unsigned big-endian with no leading zeros. Refuses a value
/// [`valid_public`] refuses.
pub(super) fn agree(
    group: &DhGroup,
    exponent: &Exponent,
    peer: &[u8],
) -> Result<Zeroizing<Vec<u8>>, TransportError> {
    if !valid_public(group, peer) {
        return Err(TransportError::Crypto);
    }
    power(group, peer, &exponent.secret, exponent.secret_bits).map(Zeroizing::new)
}

/// Whether `value`, unsigned big-endian, is a public value the group
/// accepts: `1 < value < p - 1` (RFC 4253 section 8), with at least four
/// bits set (OpenSSH's `dh_pub_is_valid`).
pub fn valid_public(group: &DhGroup, value: &[u8]) -> bool {
    let value = trimmed(value);
    let ones: u32 = value.iter().map(|b| b.count_ones()).sum();
    between_one_and_prime_less_one(value, &group.prime) && ones >= 4
}

/// `base^exponent mod p`, in constant time in the exponent.
fn power(
    group: &DhGroup,
    base: &[u8],
    exponent: &[u8],
    exponent_bits: u32,
) -> Result<Vec<u8>, TransportError> {
    let precision = precision_bits(group.bits);
    let decode = |bytes: &[u8]| {
        BoxedUint::from_be_slice(trimmed(bytes), precision).map_err(|_| TransportError::Crypto)
    };
    let modulus = Option::<Odd<BoxedUint>>::from(Odd::new(decode(&group.prime)?))
        .ok_or(TransportError::Crypto)?;
    let params = BoxedMontyParams::new(modulus);
    let mut secret = decode(exponent)?;
    let result = BoxedMontyForm::new(decode(base)?, &params)
        .pow_bounded_exp(&secret, exponent_bits)
        .retrieve();
    for limb in secret.as_mut_limbs() {
        *limb = crypto_bigint::Limb::ZERO;
    }
    let bytes = result.to_be_bytes();
    Ok(trimmed(&bytes).to_vec())
}

/// The bits of the integers a group of `bits` bits works in: whole
/// 64-bit limbs.
fn precision_bits(bits: u32) -> u32 {
    bits.div_ceil(64) * 64
}

fn precision_bytes(bits: u32) -> usize {
    (precision_bits(bits) / 8) as usize
}

/// `bytes` without its leading zeros.
fn trimmed(bytes: &[u8]) -> &[u8] {
    let start = bytes.iter().position(|&b| b != 0).unwrap_or(bytes.len());
    &bytes[start..]
}

/// The bits of an unsigned big-endian integer with no leading zeros.
fn bit_length(bytes: &[u8]) -> u32 {
    match bytes.first() {
        None => 0,
        Some(&top) => (bytes.len() as u32 - 1) * 8 + (8 - top.leading_zeros()),
    }
}

/// Whether `1 < value < p - 1`, both unsigned big-endian with no leading
/// zeros and `p` odd. The values compared are public.
fn between_one_and_prime_less_one(value: &[u8], prime: &[u8]) -> bool {
    let above_one = value.len() > 1 || value.first().is_some_and(|&b| b > 1);
    // An odd prime less one differs only in its last byte.
    let mut less_one = prime.to_vec();
    if let Some(last) = less_one.last_mut() {
        *last &= 0xfe;
    }
    let below = match value.len().cmp(&less_one.len()) {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Greater => false,
        std::cmp::Ordering::Equal => value < less_one.as_slice(),
    };
    above_one && below
}

#[cfg(kani)]
#[path = "../../../../../verification/ssh-layer/kani/dh.rs"]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use rand_chacha::rand_core::SeedableRng;

    /// Both sides of an exchange in a group agree, and the shared secret
    /// is what plain modular arithmetic gives, checked in a small
    /// example by `num-bigint-dig` through `rsa`.
    #[test]
    fn both_sides_agree_in_each_rfc3526_group() {
        use rsa::BigUint;
        let mut rng = ChaCha20Rng::from_seed([5; 32]);
        for group in [DhGroup::modp_2048(), DhGroup::modp_4096()] {
            let client = generate(&group, 32, &mut rng).unwrap();
            let server = generate(&group, 64, &mut rng).unwrap();
            let one = agree(&group, &server, &client.public).unwrap();
            let two = agree(&group, &client, &server.public).unwrap();
            assert_eq!(*one, *two);
            let p = BigUint::from_bytes_be(group.prime());
            let g = BigUint::from_bytes_be(group.generator());
            let x = BigUint::from_bytes_be(&server.secret);
            assert_eq!(g.modpow(&x, &p).to_bytes_be(), server.public);
            assert_eq!(exponent_bits(&group, 64), 1024);
            assert_eq!(BigUint::from_bytes_be(&server.secret).bits(), 1024);
        }
    }

    /// RFC 4253 section 8 and OpenSSH's check refuse 0, 1, p - 1, p and
    /// anything larger, and values with fewer than four bits set; a
    /// value just inside is taken.
    #[test]
    fn public_values_outside_the_group_are_refused() {
        let group = DhGroup::modp_2048();
        let p = group.prime().to_vec();
        let mut less_one = p.clone();
        *less_one.last_mut().unwrap() -= 1;
        let mut less_two = p.clone();
        *less_two.last_mut().unwrap() -= 2;
        let mut more = p.clone();
        more.insert(0, 1);
        for refused in [
            &[][..],
            &[0],
            &[1],
            &[2],
            &[0x07],
            &less_one,
            &p,
            &more,
            &[0x80, 0, 0, 1],
        ] {
            assert!(!valid_public(&group, refused), "{refused:02x?}");
        }
        for taken in [&[0x0f][..], &less_two, &[0, 0, 0x0f]] {
            assert!(valid_public(&group, taken), "{taken:02x?}");
        }
    }

    /// RFC 4419's rule: the smallest group above the size asked for,
    /// else the largest within bounds; equal sizes drawn at random.
    #[test]
    fn a_group_is_chosen_by_the_rfc_4419_rule() {
        let small = DhGroup::modp_2048();
        let large = DhGroup::modp_4096();
        let groups = Groups::new([small.clone(), large.clone(), small.clone()]);
        let request = |min, preferred, max| GroupRequest {
            min,
            preferred,
            max,
        };
        let chosen = |r| groups.choose(r, &mut |_| 0).map(|g| g.bits());
        assert_eq!(chosen(request(2048, 3072, 8192)), Some(4096));
        assert_eq!(chosen(request(2048, 2048, 8192)), Some(2048));
        assert_eq!(chosen(request(2048, 8192, 8192)), Some(4096));
        assert_eq!(chosen(request(3000, 3000, 3500)), None);
        let mut counts = [0; 2];
        let mut n = 0;
        let mut draw = |count: usize| {
            n += 1;
            n % count
        };
        for _ in 0..10 {
            let group = Groups::choose_among(groups.groups(), request(2048, 2048, 2048), &mut draw)
                .unwrap();
            counts[usize::from(std::ptr::eq(group, &groups.groups()[2]))] += 1;
        }
        assert_eq!(counts, [5, 5]);
    }

    /// OpenSSH's bounds: out of order, or a maximum below 2048, is
    /// refused; the rest are clamped to 2048..8192.
    #[test]
    fn requests_are_checked_and_clamped() {
        let request = |min, preferred, max| GroupRequest {
            min,
            preferred,
            max,
        };
        for refused in [
            request(4096, 2048, 8192),
            request(1024, 2048, 1536),
            request(1024, 1024, 1024),
            request(9000, 9000, 9000),
            request(1024, 1536, 2047),
            // Out of order before clamping, though in order after it:
            // the size asked for below the least, and above the most.
            request(2000, 1500, 8192),
            request(2048, 9000, 8500),
        ] {
            assert_eq!(refused.clamped(), None, "{refused:?}");
        }
        assert_eq!(
            request(1024, 2048, 9000).clamped(),
            Some(request(2048, 2048, 8192))
        );
        assert_eq!(
            request(2048, 3072, 8192).clamped(),
            Some(request(2048, 3072, 8192))
        );
    }
}
