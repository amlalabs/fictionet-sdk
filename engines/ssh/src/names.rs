//! The constant names the engine compares with (RFC 4253 sections 6.6, 8,
//! 10; RFC 4254 section 7.1). Each is one constant byte array; a test reads
//! a slice of it.

const SSH_USERAUTH: [u8; 12] = *b"ssh-userauth";
const SSH_CONNECTION: [u8; 14] = *b"ssh-connection";
const NONE: [u8; 4] = *b"none";
const PROTO_2_0: [u8; 3] = *b"2.0";
const SSH_PREFIX: [u8; 4] = *b"SSH-";
const GROUP1: [u8; 26] = *b"diffie-hellman-group1-sha1";
const GROUP14: [u8; 27] = *b"diffie-hellman-group14-sha1";
const SSH_DSS: [u8; 7] = *b"ssh-dss";
const SSH_RSA: [u8; 7] = *b"ssh-rsa";
const PGP_SIGN_RSA: [u8; 12] = *b"pgp-sign-rsa";
const PGP_SIGN_DSS: [u8; 12] = *b"pgp-sign-dss";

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

/// `Ssh.dhGroupOf`, for the groups RFC 4253 section 8 defines.
pub fn is_dh_kex(label: &[u8]) -> bool {
    if label == &GROUP1[..] {
        return true;
    }
    label == &GROUP14[..]
}

/// Whether the method is "diffie-hellman-group1-sha1" (`SshSpec.groupPrime`
/// uses group 14 for every other method).
pub fn is_group1(label: &[u8]) -> bool {
    label == &GROUP1[..]
}

/// `Ssh.rfc4253KeyAlgs`: the host key formats of RFC 4253 section 6.6.
pub fn is_rfc4253_key(label: &[u8]) -> bool {
    if label == &SSH_DSS[..] {
        return true;
    }
    if label == &SSH_RSA[..] {
        return true;
    }
    if label == &PGP_SIGN_RSA[..] {
        return true;
    }
    label == &PGP_SIGN_DSS[..]
}
