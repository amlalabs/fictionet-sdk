//! How OpenSSH 9.6's `sshd` meets a client that breaks its rules: which
//! version lines it takes, and what it says as it drops a connection.
//!
//! [`OpenSsh`] reads a version line as `kex_exchange_identification` in
//! [`kex.c`] does, with `sscanf(line, "SSH-%d.%d-%[^\n]")`: the software
//! version may hold minus signs, spaces and anything else but a line
//! ending. It turns away the probes and scanners `compat_banner` in
//! [`compat.c`] names. Its farewells are the server's: a line of text for
//! a version line it refuses, a DISCONNECT for a broken strict key
//! exchange (`kex_protocol_error` and `kex_input_kexinit` in kex.c) and
//! for message number 0 (`ssh_packet_read_poll2` in [`packet.c`]), and
//! silence for a broken packet and for the end of the login grace time
//! (`grace_alarm_handler` in [`sshd.c`]). Each was checked against the
//! Noble server running in QEMU (tests/ssh_diff.rs).
//!
//! [`kex.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/kex.c
//! [`compat.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/compat.c
//! [`packet.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/packet.c
//! [`sshd.c`]: https://github.com/openssh/openssh-portable/blob/V_9_6_P1/sshd.c

use fictionet::stdlib::protocols::ssh::transport::StrictKex;
use fictionet::stdlib::protocols::ssh::{
    DisconnectReason, Identification, MAX_VERSION_LINE, Refusal, VersionRules,
};
use fictionet::stdlib::services::ssh::{Farewell, Farewells, Fault};

/// OpenSSH 9.6's server, as it meets clients that break its rules.
#[derive(Clone, Copy, Debug, Default)]
pub struct OpenSsh;

/// `compat_banner`'s table in compat.c, in its order, up to the probe:
/// the first pattern list the client's software version matches decides,
/// and only the scanner and the probe are turned away, so the entries
/// after the probe change nothing.
const COMPAT: [(&str, bool); 19] = [
    ("OpenSSH_2.*,OpenSSH_3.0*,OpenSSH_3.1*", false),
    ("OpenSSH_3.*", false),
    ("Sun_SSH_1.0*", false),
    ("OpenSSH_2*,OpenSSH_3*,OpenSSH_4*", false),
    ("OpenSSH_5*", false),
    ("OpenSSH_6.6.1*", false),
    ("OpenSSH_6.5*,OpenSSH_6.6*", false),
    ("OpenSSH_7.4*", false),
    (
        "OpenSSH_7.0*,OpenSSH_7.1*,OpenSSH_7.2*,OpenSSH_7.3*,OpenSSH_7.5*,OpenSSH_7.6*,OpenSSH_7.7*",
        false,
    ),
    ("OpenSSH*", false),
    ("*MindTerm*", false),
    ("3.0.*", false),
    ("3.0 SecureCRT*", false),
    ("1.7 SecureFX*", false),
    ("Cisco-1.*", false),
    ("*SSH_Version_Mapper*", true),
    (
        "PuTTY_Local:*,PuTTY-Release-0.5*,PuTTY_Release_0.5*,PuTTY_Release_0.60*,PuTTY_Release_0.61*,PuTTY_Release_0.62*,PuTTY_Release_0.63*,PuTTY_Release_0.64*",
        false,
    ),
    ("FuTTY*", false),
    ("Probe-*", true),
];

impl VersionRules for OpenSsh {
    /// `sscanf(line, "SSH-%d.%d-%[^\n]")` must fill all three, or the line
    /// is malformed. Protocol 2, or 1.99, is spoken; any other major
    /// version is unsupported. Then a software version that
    /// `compat_banner` marks as a probe or scanner is turned away.
    fn check(&self, version: &Identification) -> Result<(), Refusal> {
        // The text on the stack: a version line fits in this.
        let mut line = [0; MAX_VERSION_LINE];
        let mut len = 0;
        for byte in version.text() {
            *line.get_mut(len).ok_or(Refusal::Malformed)? = byte;
            len += 1;
        }
        let (major, minor, software) = scan(&line[..len]).ok_or(Refusal::Malformed)?;
        if !(major == 2 || (major == 1 && minor == 99)) {
            return Err(Refusal::Unsupported);
        }
        let turned_away = COMPAT
            .iter()
            .find(|(patterns, _)| {
                patterns
                    .split(',')
                    .any(|pattern| matches(pattern.as_bytes(), software))
            })
            .is_some_and(|&(_, turned_away)| turned_away);
        if turned_away {
            return Err(Refusal::TurnedAway);
        }
        Ok(())
    }
}

impl Farewells for OpenSsh {
    fn farewell(&self, fault: Fault) -> Farewell {
        let disconnect = |description: String| Farewell::Disconnect {
            reason: DisconnectReason::ProtocolError,
            description,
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
    use fictionet::stdlib::codec::Wire;

    fn check(line: &[u8]) -> Result<(), Refusal> {
        match Identification::parse(line) {
            Ok(version) => OpenSsh.check(&version),
            Err(_) => Err(Refusal::Malformed),
        }
    }

    /// The version lines probed against the Noble server
    /// (OpenSSH_9.6p1 Ubuntu-3ubuntu13.20 in QEMU, 2026-11-12), and what
    /// it did: sent its KEXINIT (`Ok`), wrote "Invalid SSH identification
    /// string." (`Malformed`) or "Protocol major versions differ."
    /// (`Unsupported`), or closed without a word (`TurnedAway`).
    const NOBLE: [(&[u8], Result<(), Refusal>); 23] = [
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
    ];

    #[test]
    fn version_lines_are_taken_as_the_noble_server_took_them() {
        for (line, noble) in NOBLE {
            let line = [line, b"\r\n"].concat();
            assert_eq!(check(&line), noble, "{:?}", String::from_utf8_lossy(&line));
        }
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
        let without_compat = scan(&probe.text().collect::<Vec<_>>()).map(|(major, ..)| major);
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
}
