//! The constant names the engine compares with (RFC 4253 sections 6.6, 8,
//! 10; RFC 4254 section 7.1; RFC 9142 section 3.2.2; RFC 8332 section 3;
//! RFC 8709 section 4; RFC 8308 section 2.1). Each is one constant byte
//! array; a test reads a slice of it.

use crate::world::Kex;

const SSH_USERAUTH: [u8; 12] = *b"ssh-userauth";
const SSH_CONNECTION: [u8; 14] = *b"ssh-connection";
const NONE: [u8; 4] = *b"none";
const PROTO_2_0: [u8; 3] = *b"2.0";
const SSH_PREFIX: [u8; 4] = *b"SSH-";
const GROUP1: [u8; 26] = *b"diffie-hellman-group1-sha1";
const GROUP14: [u8; 27] = *b"diffie-hellman-group14-sha1";
const GROUP14_SHA256: [u8; 29] = *b"diffie-hellman-group14-sha256";
const SSH_DSS: [u8; 7] = *b"ssh-dss";
const SSH_RSA: [u8; 7] = *b"ssh-rsa";
const PGP_SIGN_RSA: [u8; 12] = *b"pgp-sign-rsa";
const PGP_SIGN_DSS: [u8; 12] = *b"pgp-sign-dss";
pub(crate) const EXT_INFO_S: [u8; 10] = *b"ext-info-s";
pub(crate) const KEX_STRICT_C: [u8; 12] = *b"kex-strict-c";
pub(crate) const KEX_STRICT_S: [u8; 12] = *b"kex-strict-s";
pub(crate) const KEX_STRICT_C_V00: [u8; 28] = *b"kex-strict-c-v00@openssh.com";
pub(crate) const KEX_STRICT_S_V00: [u8; 28] = *b"kex-strict-s-v00@openssh.com";
const RSA_SHA2_256: [u8; 12] = *b"rsa-sha2-256";
const RSA_SHA2_512: [u8; 12] = *b"rsa-sha2-512";
const SSH_ED25519: [u8; 11] = *b"ssh-ed25519";

/// Whether two byte strings are equal.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    a == b
}

pub fn is_userauth(label: &[u8]) -> bool {
    label == &SSH_USERAUTH[..]
}

pub fn is_connection(label: &[u8]) -> bool {
    label == &SSH_CONNECTION[..]
}

pub fn is_none(label: &[u8]) -> bool {
    label == &NONE[..]
}

pub fn is_version_2(proto: &[u8]) -> bool {
    proto == &PROTO_2_0[..]
}

/// Whether `text` starts with "SSH-" (`text.take 4 = "SSH-"`).
pub fn starts_ssh(text: &[u8]) -> bool {
    if text.len() < 4 {
        return false;
    }
    match text.get(..4) {
        Some(head) => head == &SSH_PREFIX[..],
        None => false,
    }
}

/// `SshSpec.kexOf`: the Diffie-Hellman method a key exchange name names,
/// for the methods RFC 4253 section 8 and RFC 9142 section 3.2.2 define.
pub fn kex_of(label: &[u8]) -> Option<Kex> {
    if label == &GROUP1[..] {
        return Some(Kex::Group1Sha1);
    }
    if label == &GROUP14[..] {
        return Some(Kex::Group14Sha1);
    }
    if label == &GROUP14_SHA256[..] {
        return Some(Kex::Group14Sha256);
    }
    None
}

/// `Ssh.signingKeyAlgs`: the host key algorithms whose key and signature
/// formats are stated (RFC 4253 section 6.6, RFC 8332 section 3, RFC 8709
/// section 4). The engine never reads a key or a signature; the world signs.
pub fn is_signing_key(label: &[u8]) -> bool {
    if label == &SSH_DSS[..] {
        return true;
    }
    if label == &SSH_RSA[..] {
        return true;
    }
    if label == &PGP_SIGN_RSA[..] {
        return true;
    }
    if label == &PGP_SIGN_DSS[..] {
        return true;
    }
    if label == &RSA_SHA2_256[..] {
        return true;
    }
    if label == &RSA_SHA2_512[..] {
        return true;
    }
    label == &SSH_ED25519[..]
}
