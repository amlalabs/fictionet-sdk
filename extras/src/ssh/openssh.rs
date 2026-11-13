//! How OpenSSH 9.6's `sshd` meets a client that breaks its rules: which
//! version lines it takes, what it says as it drops a connection, what
//! it does with messages out of turn, and whom it tells its host keys.
//!
//! [`OpenSsh`] reads a version line as `kex_exchange_identification` in
//! [`kex.c`] does: up to 8192 bytes of any text but NUL, ended by any
//! number of CRs and an LF, then
//! `sscanf(line, "SSH-%d.%d-%[^\n]")`, so the software version may hold
//! minus signs, spaces and bytes that are not UTF-8. It turns away the
//! probes and scanners `compat_banner` in [`compat.c`] names. Its
//! farewells are the server's: a line of text for a version line it
//! refuses, a DISCONNECT for a broken strict key exchange
//! (`kex_protocol_error` and `kex_input_kexinit` in kex.c), for message
//! number 0 (`ssh_packet_read_poll2` in [`packet.c`]), for a service
//! other than `ssh-userauth` (`input_service_request` in [`auth2.c`]) and
//! for an authentication request whose user or service is not the first
//! one's (`input_userauth_request` in auth2.c), and silence for a broken packet and for the end of the login grace
//! time (`grace_alarm_handler` in [`sshd.c`]). A message it does not
//! expect gets UNIMPLEMENTED, an authentication request after success
//! among them, except message 255, which no dispatch table has room for
//! (`ssh_dispatch_run` in [`dispatch.c`]), and an answer to a challenge
//! or a GSS-API exchange that nothing waits for once authentication
//! requests have begun (`input_userauth_request` in auth2.c): for those
//! the connection just closes. Once a client has
//! authenticated it announces its host keys (`notify_hostkeys` in
//! sshd.c), except to the clients compat.c marks as unable to take them,
//! and proves the keys a client names, reading each blob as
//! `sshkey_from_blob` in [`sshkey.c`] does and finding the key by value.
//! It reads a user name as `input_userauth_request` does, the account
//! ending at a colon. Its transport ([`OpenSsh::DISPATCH`] and
//! [`OpenSsh::LIMITS`]) reads packets of up to `PACKET_MAX_SIZE`,
//! answers a message out of place with UNIMPLEMENTED, and starts no new
//! key exchange before login. Each was checked against the Noble server
//! running in QEMU (tests/ssh_diff.rs).
//!
//! [`kex.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/kex.c
//! [`compat.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/compat.c
//! [`packet.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/packet.c
//! [`auth2.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/auth2.c
//! [`sshd.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/sshd.c
//! [`dispatch.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/dispatch.c
//! [`sshkey.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/sshkey.c

use fictionet::stdlib::protocols::ssh::Reader;
use fictionet::stdlib::protocols::ssh::transport::{
    Curve, Dispatch, KeyBlobs, Limits, Misplaced, PublicKey, Rekeying, StrictKex, UserSignature,
};
use fictionet::stdlib::protocols::ssh::{
    CarriageReturns, DisconnectReason, Identification, Refusal, Strings, VersionRules,
};
use fictionet::stdlib::services::ssh::{
    Announcement, Answer, Farewell, Farewells, Fault, HostKeyRotation, OutOfTurn, Stage,
    Unexpected, UserNames,
};

/// OpenSSH 9.6's server, as it meets clients that break its rules.
#[derive(Clone, Copy, Debug, Default)]
pub struct OpenSsh;

/// `SSH_MAX_BANNER_LEN` in kex.h: the most bytes of a version line
/// before its line ending.
const MAX_BANNER_LEN: usize = 8192;

/// The room `ssh_packet_disconnect` in packet.c formats its text in,
/// counting the NUL that ends it.
const DISCONNECT_TEXT: usize = 1024;

/// What a `compat_banner` entry's flags change for a server meeting the
/// client.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Quirk {
    /// Nothing this server does.
    None,
    /// `SSH_BUG_SCANNER` or `SSH_BUG_PROBE`: the connection is dropped
    /// after the version line.
    TurnedAway,
    /// `SSH_BUG_HOSTKEYS`: the client is not told the host keys.
    NoHostKeys,
}

/// `compat_banner`'s table in compat.c, in its order, up to the last
/// entry with a flag this server acts on: the first pattern list the
/// client's software version matches decides, so the entries after it
/// change nothing.
const COMPAT: [(&str, Quirk); 20] = [
    ("OpenSSH_2.*,OpenSSH_3.0*,OpenSSH_3.1*", Quirk::None),
    ("OpenSSH_3.*", Quirk::None),
    ("Sun_SSH_1.0*", Quirk::None),
    ("OpenSSH_2*,OpenSSH_3*,OpenSSH_4*", Quirk::None),
    ("OpenSSH_5*", Quirk::None),
    ("OpenSSH_6.6.1*", Quirk::None),
    ("OpenSSH_6.5*,OpenSSH_6.6*", Quirk::None),
    ("OpenSSH_7.4*", Quirk::None),
    (
        "OpenSSH_7.0*,OpenSSH_7.1*,OpenSSH_7.2*,OpenSSH_7.3*,OpenSSH_7.5*,OpenSSH_7.6*,OpenSSH_7.7*",
        Quirk::None,
    ),
    ("OpenSSH*", Quirk::None),
    ("*MindTerm*", Quirk::None),
    ("3.0.*", Quirk::None),
    ("3.0 SecureCRT*", Quirk::None),
    ("1.7 SecureFX*", Quirk::None),
    ("Cisco-1.*", Quirk::NoHostKeys),
    ("*SSH_Version_Mapper*", Quirk::TurnedAway),
    (
        "PuTTY_Local:*,PuTTY-Release-0.5*,PuTTY_Release_0.5*,PuTTY_Release_0.60*,PuTTY_Release_0.61*,PuTTY_Release_0.62*,PuTTY_Release_0.63*,PuTTY_Release_0.64*",
        Quirk::None,
    ),
    ("FuTTY*", Quirk::None),
    ("Probe-*", Quirk::TurnedAway),
    (
        "TeraTerm SSH*,TTSSH/1.5.*,TTSSH/2.1*,TTSSH/2.2*,TTSSH/2.3*,TTSSH/2.4*,TTSSH/2.5*,TTSSH/2.6*,TTSSH/2.70*,TTSSH/2.71*,TTSSH/2.72*",
        Quirk::NoHostKeys,
    ),
];

/// The quirk `compat_banner` gives the software version `software`: the
/// first entry whose pattern list it matches decides.
fn quirk(software: &[u8]) -> Quirk {
    COMPAT
        .iter()
        .find(|(patterns, _)| {
            patterns
                .split(',')
                .any(|pattern| matches(pattern.as_bytes(), software))
        })
        .map_or(Quirk::None, |&(_, quirk)| quirk)
}

impl VersionRules for OpenSsh {
    /// `sscanf(line, "SSH-%d.%d-%[^\n]")` must fill all three, or the line
    /// is malformed. Protocol 2, or 1.99, is spoken; any other major
    /// version is unsupported. Then a software version that
    /// `compat_banner` marks as a probe or scanner is turned away.
    fn check(&self, version: &Identification) -> Result<(), Refusal> {
        let (major, minor, software) = scan(version.text()).ok_or(Refusal::Malformed)?;
        if !(major == 2 || (major == 1 && minor == 99)) {
            return Err(Refusal::Unsupported);
        }
        if quirk(software) == Quirk::TurnedAway {
            return Err(Refusal::TurnedAway);
        }
        Ok(())
    }

    /// `SSH_MAX_BANNER_LEN`: a line whose text passes it is invalid as
    /// soon as the byte past it arrives.
    fn longest(&self) -> usize {
        MAX_BANNER_LEN
    }

    /// Every CR is dropped as it comes (`expect_nl = 1; continue`), so
    /// CRs may repeat before the LF; any other byte after one is invalid.
    fn carriage_returns(&self) -> CarriageReturns {
        CarriageReturns::Any
    }
}

impl HostKeyRotation for OpenSsh {
    /// `notify_hostkeys` announces every host key unless the client's
    /// software has `SSH_BUG_HOSTKEYS`.
    fn announcement(&self, client: &Identification) -> Announcement {
        match scan(client.text()) {
            Some((.., software)) if quirk(software) == Quirk::NoHostKeys => Announcement::Nothing,
            _ => Announcement::HostKeys,
        }
    }
}

impl KeyBlobs for OpenSsh {
    /// `sshkey_from_blob`, as `userauth_pubkey` reads a user key and the
    /// host key a bound request names, and `server_input_hostkeys_prove`
    /// each key a proof is asked for, looking it up by value
    /// (`sshkey_equal`).
    fn key<'a>(&self, blob: &'a [u8]) -> Option<PublicKey<'a>> {
        key_from_blob(blob)
    }

    /// How `ssh_ed25519_verify`, `ssh_rsa_verify` and `ssh_ecdsa_verify`
    /// in sshkey.c's key types read a signature blob: its algorithm's name
    /// as a C string, which must be the algorithm's own (`ssh-ed25519`, the
    /// RSA signature's, or the ECDSA key type's), then the signature, and
    /// nothing after it. An Ed25519 signature is at most 64 bytes; an
    /// ECDSA signature's r and s are bignums with nothing after them.
    fn signature<'a>(&self, blob: &'a [u8], algorithm: &str) -> Option<UserSignature<'a>> {
        let mut fields = Reader::new(blob);
        if cstring(fields.string().ok()?)? != algorithm.as_bytes() {
            return None;
        }
        let bytes = fields.string().ok()?;
        fields.finish().ok()?;
        Some(match algorithm {
            "ssh-ed25519" => (bytes.len() <= 64).then_some(UserSignature::Ed25519(bytes))?,
            "rsa-sha2-256" | "rsa-sha2-512" => UserSignature::Rsa(bytes),
            _ => {
                let mut scalars = Reader::new(bytes);
                let r = bignum(&mut scalars)?;
                let s = bignum(&mut scalars)?;
                scalars.finish().ok()?;
                UserSignature::Ecdsa { r, s }
            }
        })
    }
}

/// How many bits `magnitude`, big-endian with no leading zero bytes,
/// takes (`BN_num_bits`).
fn bits(magnitude: &[u8]) -> usize {
    magnitude
        .first()
        .map_or(0, |&top| magnitude.len() * 8 - top.leading_zeros() as usize)
}

/// `sshkey_ec_validate_public` for an uncompressed point: on the curve
/// and not at infinity, each coordinate with more bits than half the
/// order's, and below the order less one.
fn valid(curve: Curve, point: &[u8]) -> bool {
    if !curve.holds(point) {
        return false;
    }
    let order = curve.order();
    let mut below = order.to_vec();
    // Each NIST order is odd, so less one is its last byte less one.
    *below.last_mut().unwrap() -= 1;
    let (x, y) = point[1..].split_at(order.len());
    let half = bits(order) / 2;
    [x, y].into_iter().all(|coordinate| {
        let zeros = coordinate.iter().take_while(|&&byte| byte == 0).count();
        bits(&coordinate[zeros..]) > half && coordinate < below.as_slice()
    })
}

/// `SSHBUF_MAX_BIGNUM` in sshbuf.h: the most bytes of a bignum, not
/// counting a leading zero.
const MAX_BIGNUM: usize = 16384 / 8;

/// `SSHBUF_MAX_ECPOINT` in sshbuf.h: the most bytes of an EC point.
const MAX_ECPOINT: usize = 528 * 2 / 8 + 1;

/// A key type a server can hold a host key of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KeyType {
    Ed25519,
    Rsa,
    Ecdsa(Curve),
}

/// `sshkey_from_blob` in sshkey.c, for the key types a server here can
/// hold: the type's name, as a C string, then its fields, and nothing
/// after them. A name is a key type's (`ssh-rsa`), an RSA signature's
/// (`rsa-sha2-512`), or for Ed25519 and RSA a short name in any case
/// (`ed25519`, `RSA`), as `sshkey_type_from_name` finds it. An Ed25519
/// key is 32 bytes. An RSA key's exponent and modulus are bignums. An
/// ECDSA key's curve is named again, as a C string, and its point is
/// uncompressed (`sshbuf_get_eckey`). Beyond the encoding, an RSA
/// modulus has 1024 to 16384 bits (`sshkey_check_rsa_length`), and an
/// ECDSA point is on its curve, neither coordinate has half the order's
/// bits or fewer, and each is below the order less one
/// (`sshkey_ec_validate_public`).
fn key_from_blob(blob: &[u8]) -> Option<PublicKey<'_>> {
    let mut fields = Reader::new(blob);
    let name = cstring(fields.string().ok()?)?;
    let key = match key_type(name)? {
        KeyType::Ed25519 => {
            let key = fields.string().ok()?;
            if key.len() != 32 {
                return None;
            }
            PublicKey::Ed25519(key)
        }
        KeyType::Rsa => {
            let e = bignum(&mut fields)?;
            let n = bignum(&mut fields)?;
            if !(1024..=16384).contains(&bits(n)) {
                return None;
            }
            PublicKey::Rsa { e, n }
        }
        KeyType::Ecdsa(curve) => {
            if cstring(fields.string().ok()?)? != curve.identifier() {
                return None;
            }
            let point = fields.string().ok()?;
            // POINT_CONVERSION_UNCOMPRESSED.
            if point.len() > MAX_ECPOINT || point.first() != Some(&4) || !valid(curve, point) {
                return None;
            }
            PublicKey::Ecdsa { curve, point }
        }
    };
    fields.finish().ok()?;
    Some(key)
}

/// `sshkey_type_from_name`, for the key types a server here can hold: a
/// type's name or an RSA signature's, or a plain type's short name in any
/// case. ECDSA's short name names no curve, so
/// `ssh_ecdsa_deserialize_public` refuses it.
fn key_type(name: &[u8]) -> Option<KeyType> {
    Some(match name {
        b"ssh-ed25519" => KeyType::Ed25519,
        b"ssh-rsa" | b"rsa-sha2-256" | b"rsa-sha2-512" => KeyType::Rsa,
        b"ecdsa-sha2-nistp256" => KeyType::Ecdsa(Curve::P256),
        b"ecdsa-sha2-nistp384" => KeyType::Ecdsa(Curve::P384),
        b"ecdsa-sha2-nistp521" => KeyType::Ecdsa(Curve::P521),
        _ if name.eq_ignore_ascii_case(b"ED25519") => KeyType::Ed25519,
        _ if name.eq_ignore_ascii_case(b"RSA") => KeyType::Rsa,
        _ => return None,
    })
}

/// `sshbuf_get_cstring`: a string with no NUL but one at its end, which
/// is dropped.
fn cstring(string: &[u8]) -> Option<&[u8]> {
    let text = string.strip_suffix(&[0]).unwrap_or(string);
    (!text.contains(&0)).then_some(text)
}

/// `sshbuf_get_bignum2`: an mpint that is not negative, of at most
/// [`MAX_BIGNUM`] bytes after a leading zero, with its leading zeros
/// dropped.
fn bignum<'a>(fields: &mut Reader<'a>) -> Option<&'a [u8]> {
    let mpint = fields.string().ok()?;
    let negative = mpint.first().is_some_and(|&byte| byte & 0x80 != 0);
    let long = mpint.len() > MAX_BIGNUM + 1 || (mpint.len() == MAX_BIGNUM + 1 && mpint[0] != 0);
    if negative || long {
        return None;
    }
    let zeros = mpint.iter().take_while(|&&byte| byte == 0).count();
    Some(&mpint[zeros..])
}

impl UserNames for OpenSsh {
    /// `input_userauth_request` reads the name as a C string
    /// ([`Strings::Cstrings`](OpenSsh::STRINGS)). It ends at its first
    /// colon, where an authentication style begins (`strchr(user, ':')`);
    /// the part before it is the account the server looks up and
    /// compares.
    fn account<'a>(&self, name: &'a [u8]) -> Option<&'a [u8]> {
        Some(name.split(|&byte| byte == b':').next().unwrap_or(name))
    }
}

impl OpenSsh {
    /// How OpenSSH reads every string a client sends as a name or text:
    /// with `sshbuf_get_cstring`, which takes any bytes, drops one NUL at
    /// the end and refuses one elsewhere. So it reads a KEXINIT's
    /// name-lists (`kex_buf2prop`, whose names `match_list` splits at the
    /// commas), the user, service, method and algorithm of an
    /// authentication request (`input_userauth_request`,
    /// `userauth_pubkey`), and the names and text of connection messages
    /// (serverloop.c, session.c).
    pub const STRINGS: Strings = Strings::Cstrings;

    /// What the transport does with the messages RFC 4253 leaves to it.
    /// Until the client has logged in, `do_authentication2` in auth2.c
    /// hands a KEXINIT to `dispatch_protocol_error`, so no new exchange
    /// starts then. A message out of place is answered with UNIMPLEMENTED
    /// (`kex_protocol_error` in kex.c during an exchange, and
    /// `dispatch_protocol_error` outside one), and during a later
    /// exchange the server loop takes every other message as at any time.
    pub const DISPATCH: Dispatch = Dispatch {
        rekeying: Rekeying::AfterAuthentication,
        misplaced: Misplaced::Unimplemented,
    };

    /// `PACKET_MAX_SIZE` in packet.c: `ssh_packet_read_poll2` reads a
    /// packet whose length field says up to 256 KiB, before keys and
    /// after, and holds a payload to no limit of its own. An inflated
    /// payload is held to the same 256 KiB: with `zlib@openssh.com`, the
    /// Noble server read an IGNORE of 262138 bytes and closed on one of
    /// 262140.
    pub const LIMITS: Limits = Limits {
        packet: PACKET_MAX_SIZE + 4,
        payload: PACKET_MAX_SIZE,
    };
}

/// `PACKET_MAX_SIZE` in packet.c.
const PACKET_MAX_SIZE: usize = 256 * 1024;

impl OutOfTurn for OpenSsh {
    /// `do_authentication2` answers every message it has no handler for
    /// with UNIMPLEMENTED (`dispatch_protocol_error` in dispatch.c), and so
    /// does the server loop after authentication, whose table
    /// (`server_init_dispatch` in serverloop.c) has no handler for an
    /// authentication request. Message 255 drops the connection at any
    /// time: `ssh_dispatch_run` takes it as a message with no handler, as
    /// the table ends at 254. And each authentication request takes the
    /// handlers for messages 61 and 63 away (`input_userauth_request`
    /// calls `auth2_challenge_stop`, and clears the GSS-API token and
    /// exchange-complete handlers), so from the first request until
    /// success either one, when nothing waits for it, drops the
    /// connection.
    fn answer(&self, message: Unexpected) -> Answer {
        match message {
            Unexpected { message: 255, .. }
            | Unexpected {
                message: 61 | 63,
                stage: Stage::Authenticating,
            } => Answer::Drop,
            _ => Answer::Unimplemented,
        }
    }
}

impl Farewells for OpenSsh {
    fn farewell(&self, fault: Fault<'_>) -> Farewell {
        let disconnect = |description: String| Farewell::Disconnect {
            reason: DisconnectReason::ProtocolError,
            description: description.into_bytes(),
        };
        match fault {
            // `send_error` writes these as plain lines.
            Fault::Version(Refusal::Malformed) => {
                Farewell::Line("Invalid SSH identification string.".to_owned())
            }
            Fault::Version(Refusal::Unsupported) => {
                Farewell::Line("Protocol major versions differ.".to_owned())
            }
            // "Don't panic": the connection just closes.
            Fault::Version(Refusal::TurnedAway) => Farewell::Silent,
            Fault::MessageZero => disconnect("Invalid ssh2 packet type: 0".to_owned()),
            Fault::StrictKex(StrictKex::NotFirst) => {
                disconnect("strict KEX violation: KEXINIT was not the first packet".to_owned())
            }
            // `kex_protocol_error` handles only the transport's messages,
            // 1 to 49; the server closes on any other without a word.
            Fault::StrictKex(StrictKex::Unexpected { message, sequence })
                if (1..=49).contains(&message) =>
            {
                disconnect(format!(
                    "strict KEX violation: unexpected packet type {message} (seqnr {sequence})"
                ))
            }
            Fault::StrictKex(StrictKex::Unexpected { .. }) | Fault::Framing | Fault::LoginGrace => {
                Farewell::Silent
            }
            // `auth_maxtries_exceeded` in auth.c, in place of the failure
            // that reached `MaxAuthTries`, and for the 1025th request.
            Fault::Attempts => disconnect("Too many authentication failures".to_owned()),
            // `ssh_dispatch_run` queues "protocol error: rcvd type %d", but
            // `sshpkt_fatal` ends the process before it is written.
            Fault::Unexpected(_) => Farewell::Silent,
            // `sshpkt_get_cstring` refuses a name holding NUL, and the
            // server closes without a word.
            Fault::Service(name) if name.contains(&0) => Farewell::Silent,
            // `ssh_packet_disconnect("bad service request %s")`, formatted
            // into its room: the name as it came, cut to fit.
            Fault::Service(name) => {
                let mut description = b"bad service request ".to_vec();
                description.extend_from_slice(name);
                description.truncate(DISCONNECT_TEXT - 1);
                Farewell::Disconnect {
                    reason: DisconnectReason::ProtocolError,
                    description,
                }
            }
            // `input_userauth_request`'s `ssh_packet_disconnect`, formatted
            // into its room. Each user is the account `UserNames` read,
            // the name up to its style, and each service as read, as C
            // strings.
            Fault::Changed { from, to } => {
                let mut description = [
                    &b"Change of username or service not allowed: ("[..],
                    from.user,
                    b",",
                    from.service,
                    b") -> (",
                    to.user,
                    b",",
                    to.service,
                    b")",
                ]
                .concat();
                description.truncate(DISCONNECT_TEXT - 1);
                Farewell::Disconnect {
                    reason: DisconnectReason::ProtocolError,
                    description,
                }
            }
        }
    }
}

/// `sscanf(text, "SSH-%d.%d-%[^\n]")` as glibc runs it: the two numbers
/// and what follows them, if all three are there.
fn scan(text: &[u8]) -> Option<(i32, i32, &[u8])> {
    let rest = text.strip_prefix(b"SSH-")?;
    let (major, rest) = number(rest)?;
    let rest = rest.strip_prefix(b".")?;
    let (minor, rest) = number(rest)?;
    let software = rest.strip_prefix(b"-")?;
    // `%[^\n]` needs at least one byte, and a line has no LF.
    (!software.is_empty()).then_some((major, minor, software))
}

/// glibc's `%d`: white space skipped, an optional sign, then at least one
/// digit. The value is `strtol`'s, which saturates at the 64-bit limits,
/// stored in an `int`, which keeps its low 32 bits.
fn number(text: &[u8]) -> Option<(i32, &[u8])> {
    let start = text
        .iter()
        .position(|&b| !matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
        .unwrap_or(text.len());
    let mut rest = &text[start..];
    let negative = match rest.first() {
        Some(b'-') => true,
        Some(b'+') => false,
        _ => {
            return digits(rest, false);
        }
    };
    rest = &rest[1..];
    digits(rest, negative)
}

fn digits(text: &[u8], negative: bool) -> Option<(i32, &[u8])> {
    let count = text.iter().take_while(|b| b.is_ascii_digit()).count();
    if count == 0 {
        return None;
    }
    let magnitude = text[..count].iter().fold(0i64, |value, &d| {
        value.saturating_mul(10).saturating_add(i64::from(d - b'0'))
    });
    // strtol saturates at LONG_MIN for a negative number too large.
    let value = if negative {
        if magnitude == i64::MAX {
            i64::MIN
        } else {
            -magnitude
        }
    } else {
        magnitude
    };
    Some((value as i32, &text[count..]))
}

/// OpenSSH's `match_pattern`: `*` matches any run of bytes and `?` any
/// one byte, case sensitively.
fn matches(pattern: &[u8], text: &[u8]) -> bool {
    match pattern.split_first() {
        None => text.is_empty(),
        Some((b'*', rest)) => (0..=text.len()).any(|skip| matches(rest, &text[skip..])),
        Some((&p, rest)) => text
            .split_first()
            .is_some_and(|(&t, text)| (p == b'?' || p == t) && matches(rest, text)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::codec::{Decode, Step, Wire};
    use fictionet::stdlib::protocols::ssh::{Line, Lines, Reading};

    /// Reads `line` as a server with these rules reads a client's, and
    /// checks it.
    fn check(line: &[u8]) -> Result<(), Refusal> {
        let mut lines = Lines::reading(Reading::client(&OpenSsh));
        match lines.decode(line, true) {
            Ok(Step::Item(Line::Version(version), used)) if used == line.len() => {
                OpenSsh.check(&version)
            }
            _ => Err(Refusal::Malformed),
        }
    }

    /// The version lines probed against the Noble server
    /// (OpenSSH_9.6p1 Ubuntu-3ubuntu13.20 in QEMU, 2026-11-12), and what
    /// it did: sent its KEXINIT (`Ok`), wrote "Invalid SSH identification
    /// string." (`Malformed`) or "Protocol major versions differ."
    /// (`Unsupported`), or closed without a word (`TurnedAway`).
    const NOBLE: [(&[u8], Result<(), Refusal>); 25] = [
        (b"SSH-2.0-libssh-0.6.3", Ok(())),
        (b"SSH-2.0-JSCH-0.1.54", Ok(())),
        (b"SSH-2.0-sshlib-0.1", Ok(())),
        (b"SSH-2.0-Nmap-SSH2-Hostkey", Ok(())),
        (b"SSH-2.0-OpenSSH-keyscan", Ok(())),
        (b"SSH-2.0-Go", Ok(())),
        (b"SSH-1.99-Cisco-1.25", Ok(())),
        (b"SSH-1.5-x", Err(Refusal::Unsupported)),
        (b"SSH-3.0-x", Err(Refusal::Unsupported)),
        (b"SSH-2.0-", Err(Refusal::Malformed)),
        (b"SSH-2.0- x", Ok(())),
        (b"SSH- 2.0-x", Ok(())),
        (b"SSH-+2.0-x", Ok(())),
        (b"SSH-2.00-x", Ok(())),
        (b"SSH-02.0-x", Ok(())),
        (b"SSH-2.0x-y", Err(Refusal::Malformed)),
        (b"SSH-2-x", Err(Refusal::Malformed)),
        (b"SSH-2.0-a\tb", Ok(())),
        (b"SSH-2.0-\xc3\xa9", Ok(())),
        (b"hello", Err(Refusal::Malformed)),
        (b"SSH-2.0-Probe-x", Err(Refusal::TurnedAway)),
        (b"SSH-2.0-x_SSH_Version_Mapper", Err(Refusal::TurnedAway)),
        (b"SSH-2.0-x\rb", Err(Refusal::Malformed)),
        (b"SSH-2.0-x \xff\xfe", Ok(())),
        (b"SSH-2.0-\xff", Ok(())),
    ];

    /// Lines longer than RFC 4253's 255 bytes, as the Noble server took
    /// them: text of 300 and of 8192 bytes, and not of 8193.
    const NOBLE_LENGTHS: [(usize, Result<(), Refusal>); 3] = [
        (300, Ok(())),
        (8192, Ok(())),
        (8193, Err(Refusal::Malformed)),
    ];

    #[test]
    fn version_lines_are_taken_as_the_noble_server_took_them() {
        for (line, noble) in NOBLE {
            let line = [line, b"\r\n"].concat();
            assert_eq!(check(&line), noble, "{:?}", String::from_utf8_lossy(&line));
        }
        for (text, noble) in NOBLE_LENGTHS {
            let mut line = b"SSH-2.0-".to_vec();
            line.resize(text, b'x');
            line.extend_from_slice(b"\r\n");
            assert_eq!(check(&line), noble, "{text} bytes");
        }
    }

    /// Line endings as the Noble server read them (tests/ssh_diff
    /// probes, 2026-11-12): CRs repeat before the LF, and a byte after a
    /// CR that is neither refuses the line. RFC 4253's rules take one CR.
    #[test]
    fn line_endings_are_read_as_the_noble_server_read_them() {
        use fictionet::stdlib::protocols::ssh::Rfc4253;
        for (line, noble) in [
            (&b"SSH-2.0-x\r\r\n"[..], Ok(())),
            (b"SSH-2.0-x\r\r\r\r\n", Ok(())),
            (b"SSH-2.0-x\n", Ok(())),
            (b"SSH-2.0-x\r\rb\r\n", Err(Refusal::Malformed)),
            (b"\r\nSSH-2.0-x\r\n", Err(Refusal::Malformed)),
        ] {
            assert_eq!(check(line), noble, "{line:?}");
        }
        let mut rfc = Lines::reading(Reading::client(&Rfc4253));
        assert!(rfc.decode(b"SSH-2.0-x\r\r\n", true).is_err());
    }

    /// Deliberately wrong parts are caught: RFC 4253's rules, which a
    /// server without this persona keeps, refuse lines the Noble server
    /// took; and a reader that ignores `compat_banner` takes the probe it
    /// turned away.
    #[test]
    fn rules_that_differ_are_caught() {
        use fictionet::stdlib::protocols::ssh::Rfc4253;
        let rfc = |line: &[u8]| {
            Identification::parse(&[line, &b"\r\n"[..]].concat())
                .map_or(Err(Refusal::Malformed), |version| Rfc4253.check(&version))
        };
        assert!(
            NOBLE
                .iter()
                .any(|&(line, noble)| noble.is_ok() && rfc(line).is_err())
        );
        let probe = Identification::parse(b"SSH-2.0-Probe-x\r\n").unwrap();
        let without_compat = scan(probe.text()).map(|(major, ..)| major);
        assert_eq!(without_compat, Some(2));
        assert_eq!(OpenSsh.check(&probe), Err(Refusal::TurnedAway));
    }

    /// glibc's `%d`: a sign, white space before the number, leading zeros,
    /// and an `int` that keeps the low 32 bits of a larger number.
    #[test]
    fn numbers_read_as_glibc_reads_them() {
        assert_eq!(number(b" +02-"), Some((2, &b"-"[..])));
        assert_eq!(number(b"-1."), Some((-1, &b"."[..])));
        assert_eq!(number(b"4294967298"), Some((2, &b""[..])));
        assert_eq!(number(b"99999999999999999999999"), Some((-1, &b""[..])));
        assert_eq!(number(b"+"), None);
        assert_eq!(number(b"x"), None);
        assert_eq!(check(b"SSH-4294967298.0-x\r\n"), Ok(()));
    }

    /// `match_pattern`'s wildcards, case sensitively.
    #[test]
    fn patterns_match_as_openssh_matches_them() {
        assert!(matches(b"Probe-*", b"Probe-"));
        assert!(matches(b"*SSH_Version_Mapper*", b"aSSH_Version_Mapperb"));
        assert!(matches(b"3.0.*", b"3.0.1"));
        assert!(matches(b"a?c", b"abc"));
        assert!(!matches(b"Probe-*", b"probe-x"));
        assert!(!matches(b"a?c", b"ac"));
        // The first list that matches decides: an OpenSSH client that
        // names the scanner in its comments is not turned away.
        assert_eq!(check(b"SSH-2.0-OpenSSH_9.6 SSH_Version_Mapper\r\n"), Ok(()));
    }

    /// The strings of a key blob.
    fn strings(blob: &[u8]) -> Vec<Vec<u8>> {
        let mut fields = Reader::new(blob);
        let mut strings = Vec::new();
        while !fields.remaining().is_empty() {
            strings.push(fields.string().unwrap().to_vec());
        }
        strings
    }

    /// `count` zeros put before `string`.
    fn zeros(string: &mut Vec<u8>, count: usize) {
        let mut padded = vec![0; count];
        padded.append(string);
        *string = padded;
    }

    /// A key blob of `strings`.
    fn blob(strings: &[Vec<u8>]) -> Vec<u8> {
        let mut blob = Vec::new();
        for string in strings {
            blob.extend_from_slice(&u32::try_from(string.len()).unwrap().to_be_bytes());
            blob.extend_from_slice(string);
        }
        blob
    }

    /// Each host key written another way, as the Noble server read it
    /// (tests/ssh_diff, `host_key_blobs_are_read_as_the_noble_server_reads_them`,
    /// 2026-11-12): `true` where it proved the key, `false` where it
    /// refused the blob. A key that is read names the server's key by
    /// value; a blob compared byte for byte would name none of them.
    #[test]
    fn host_key_blobs_are_read_as_the_noble_server_read_them() {
        use fictionet::stdlib::protocols::ssh::transport::HostKey;
        type Write = fn(&mut Vec<Vec<u8>>);
        let rsa = HostKey::rsa_from_seed([1; 32], 2048).unwrap();
        let ed25519 = HostKey::ed25519_from_seed([2; 32]).unwrap();
        let ecdsa = HostKey::ecdsa_from_seed(Curve::P256, [3; 32]).unwrap();
        let noble: [(&HostKey, Write, bool); 14] = [
            (&rsa, |s| s[0] = b"rsa-sha2-256".to_vec(), true),
            (&rsa, |s| s[0] = b"rSa".to_vec(), true),
            (&rsa, |s| s[0].push(0), true),
            (&rsa, |s| s[0].extend([0, 0]), false),
            (
                &rsa,
                |s| {
                    zeros(&mut s[1], 3);
                    zeros(&mut s[2], 1);
                },
                true,
            ),
            (
                &rsa,
                |s| {
                    let count = 2049 - s[2].len();
                    zeros(&mut s[2], count);
                },
                true,
            ),
            (
                &rsa,
                |s| {
                    let count = 2050 - s[2].len();
                    zeros(&mut s[2], count);
                },
                false,
            ),
            (
                &rsa,
                |s| {
                    s[2].remove(0);
                },
                false,
            ),
            (&ed25519, |s| s[0] = b"ED25519".to_vec(), true),
            (&ed25519, |s| s[0] = b"ed25519".to_vec(), true),
            (&ed25519, |s| s[1].truncate(31), false),
            (&ecdsa, |s| s[0] = b"ECDSA".to_vec(), false),
            (&ecdsa, |s| s[1].push(0), true),
            (
                &ecdsa,
                |s| {
                    let half = (s[2].len() - 1) / 2;
                    s[2] = [&[2 + (s[2][2 * half] & 1)][..], &s[2][1..=half]].concat();
                },
                false,
            ),
        ];
        for (index, (key, write, proved)) in noble.into_iter().enumerate() {
            let mut written = strings(key.public_key());
            write(&mut written);
            let written = blob(&written);
            assert_ne!(written, key.public_key(), "encoding {index}");
            let read = OpenSsh.key(&written);
            assert_eq!(read == Some(key.public()), proved, "encoding {index}");
        }
    }
    /// User keys and signatures as `sshkey_from_blob` and the key types'
    /// verifiers read them: a key type named in any case or with a NUL at
    /// the end, RSA bignums with leading zeros and an exponent of 0, a
    /// modulus of 1024 to 16384 bits, an ECDSA point on its curve whose
    /// coordinates are neither small nor at the order, and a signature
    /// whose name ends in NUL and whose ECDSA integers have leading zeros.
    #[test]
    fn keys_and_signatures_are_read_as_openssh_reads_them() {
        use fictionet::stdlib::protocols::ssh::transport::{HostKey, KeyBlobs, UserSignature};
        let string = |bytes: &[u8]| [&(bytes.len() as u32).to_be_bytes()[..], bytes].concat();
        let ed25519 = HostKey::ed25519_from_seed([1; 32]).unwrap();
        let fields = ed25519.public_key()[15..].to_vec();
        for name in [
            &b"ssh-ed25519"[..],
            b"ED25519",
            b"ed25519",
            b"ssh-ed25519\0",
        ] {
            let blob = [string(name), fields.clone()].concat();
            assert_eq!(OpenSsh.key(&blob), Some(ed25519.public()), "{name:?}");
        }
        let modulus = |bits: usize, zeros: usize| {
            let mut modulus = vec![0; zeros + bits.div_ceil(8)];
            modulus[zeros] = 1 << ((bits - 1) % 8);
            *modulus.last_mut().unwrap() |= 1;
            string(&modulus)
        };
        let rsa = |name: &[u8], e: &[u8], n: Vec<u8>| [string(name), string(e), n].concat();
        for (blob, read) in [
            (rsa(b"ssh-rsa", &[], modulus(1024, 1)), true),
            (rsa(b"RSA", &[0, 0, 3], modulus(2048, 3)), true),
            (rsa(b"rsa-sha2-512", &[3], modulus(16384, 1)), true),
            (rsa(b"ssh-rsa", &[3], modulus(1023, 1)), false),
            (rsa(b"ssh-rsa", &[3], modulus(16385, 1)), false),
        ] {
            assert_eq!(OpenSsh.key(&blob).is_some(), read, "{blob:?}");
        }
        let p256 = |point: Vec<u8>| {
            [
                string(b"ecdsa-sha2-nistp256"),
                string(b"nistp256"),
                string(&point),
            ]
            .concat()
        };
        let generator = HostKey::ecdsa_from_seed(Curve::P256, [2; 32]).unwrap();
        assert_eq!(
            OpenSsh.key(generator.public_key()),
            Some(generator.public())
        );
        // The point (5, y) is on P-256, but x has far fewer than 128 bits.
        let small = [
            &[4][..],
            &[0; 31],
            &[5],
            &[
                0x45, 0x92, 0x43, 0xb9, 0xaa, 0x58, 0x18, 0x06, 0xfe, 0x91, 0x3b, 0xce, 0x99, 0x81,
                0x7a, 0xde, 0x11, 0xca, 0x50, 0x3c, 0x64, 0xd9, 0xa3, 0xc5, 0x33, 0x41, 0x5c, 0x08,
                0x32, 0x48, 0xfb, 0xcc,
            ],
        ]
        .concat();
        assert!(Curve::P256.holds(&small));
        assert_eq!(OpenSsh.key(&p256(small)), None);

        let named = |name: &[u8], bytes: &[u8]| [string(name), string(bytes)].concat();
        assert_eq!(
            OpenSsh.signature(&named(b"ssh-ed25519\0", &[9; 64]), "ssh-ed25519"),
            Some(UserSignature::Ed25519(&[9; 64]))
        );
        assert_eq!(
            OpenSsh.signature(&named(b"ssh-ed25519", &[9; 65]), "ssh-ed25519"),
            None
        );
        let scalars = [string(&[0, 0, 1]), string(&[0, 2])].concat();
        assert_eq!(
            OpenSsh.signature(
                &named(b"ecdsa-sha2-nistp256", &scalars),
                "ecdsa-sha2-nistp256"
            ),
            Some(UserSignature::Ecdsa { r: &[1], s: &[2] })
        );
    }
}
