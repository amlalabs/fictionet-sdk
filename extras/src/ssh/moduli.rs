//! Ubuntu 24.04's `/etc/ssh/moduli`, and OpenSSH 9.6's way of choosing a
//! group from it for a group exchange.
//!
//! The file is the one `openssh-server` 1:9.6p1-3ubuntu13.20 installs,
//! copied from a running Noble server: 453 safe primes from 2048 to 8192
//! bits, the same as upstream's at `V_9_6_P1` but for its first comment
//! line. [`OpenSshModuli`] reads it as `parse_prime` in OpenSSH's
//! [`dh.c`](https://github.com/openssh/openssh-portable/blob/V_9_6_P1/dh.c)
//! does, and chooses as its `choose_dh` does, falling back as
//! `dh_new_group_fallback` does when no prime fits.

use fictionet::stdlib::protocols::ssh::transport::{DhGroup, GroupRequest, Moduli};

/// The file, as Ubuntu 24.04 installs it.
pub const UBUNTU_24_04: &str = include_str!("ubuntu-24.04-moduli");

/// A moduli file's groups, chosen from as OpenSSH chooses.
#[derive(Clone, Debug)]
pub struct OpenSshModuli {
    groups: Vec<DhGroup>,
}

/// Why a moduli file could not be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadModuli {
    /// The line, from one.
    pub line: usize,
}

impl std::fmt::Display for BadModuli {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "moduli line {} is not a tested safe prime", self.line)
    }
}

impl std::error::Error for BadModuli {}

impl OpenSshModuli {
    /// Ubuntu 24.04's file.
    pub fn ubuntu_24_04() -> Self {
        Self::parse(UBUNTU_24_04).expect("Ubuntu's moduli file")
    }

    /// The groups of a file in moduli(5) format: time, type, tests,
    /// tries, size, generator and prime on each line. As OpenSSH does, a
    /// line must name a safe prime (type 2) that passed a test and was
    /// tried, whose size is one less than its bits; comments and blank
    /// lines are skipped. OpenSSH skips a bad line; this refuses it, as
    /// the file is the world's own.
    pub fn parse(text: &str) -> Result<Self, BadModuli> {
        let mut groups = Vec::new();
        for (index, line) in text.lines().enumerate() {
            let bad = BadModuli { line: index + 1 };
            let line = line.trim_start();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let fields: Vec<&str> = line.split_ascii_whitespace().collect();
            let [_time, kind, tests, tries, size, generator, prime] = fields[..] else {
                return Err(bad);
            };
            let number = |field: &str| field.parse::<u64>().map_err(|_| bad);
            let tests = number(tests)?;
            let size = number(size)?;
            if number(kind)? != 2 || tests & 1 != 0 || tests & !1 == 0 || number(tries)? == 0 {
                return Err(bad);
            }
            let (prime, generator) = (hex(prime).ok_or(bad)?, hex(generator).ok_or(bad)?);
            let group = DhGroup::new(&prime, &generator).map_err(|_| bad)?;
            if u64::from(group.bits()) != size + 1 {
                return Err(bad);
            }
            groups.push(group);
        }
        Ok(Self { groups })
    }

    /// The groups, in file order.
    pub fn groups(&self) -> &[DhGroup] {
        &self.groups
    }
}

impl Moduli for OpenSshModuli {
    /// OpenSSH's `choose_dh`: in file order, the best size is the first
    /// within the bounds, then any larger while it is below the size
    /// asked for, or any smaller that is still above it; a prime of that
    /// size is drawn at random. With none within the bounds,
    /// `dh_new_group_fallback`: RFC 3526's group 14 for a largest size
    /// below 3072, group 16 below 6144, and group 18 otherwise.
    fn choose(
        &self,
        request: GroupRequest,
        draw: &mut dyn FnMut(usize) -> usize,
    ) -> Option<DhGroup> {
        match self.best(request) {
            Some((best, count)) => self
                .within(request)
                .filter(|g| g.bits() == best)
                .nth(draw(count))
                .cloned(),
            None => Some(fallback(request)),
        }
    }

    /// The size `choose` picks, which the fallback can put outside the
    /// request's bounds.
    fn most_bits(&self, request: GroupRequest) -> u32 {
        match self.best(request) {
            Some((best, _)) => best,
            None => fallback(request).bits(),
        }
    }
}

impl OpenSshModuli {
    /// The groups within the request's bounds, in file order.
    fn within(&self, request: GroupRequest) -> impl Iterator<Item = &DhGroup> {
        self.groups
            .iter()
            .filter(move |g| (request.min..=request.max).contains(&g.bits()))
    }

    /// `choose_dh`'s best size and how many primes have it, or `None`
    /// when no prime is within the bounds.
    fn best(&self, request: GroupRequest) -> Option<(u32, usize)> {
        let mut best = 0;
        let mut count = 0;
        for group in self.within(request) {
            let size = group.bits();
            if (size > request.preferred && size < best)
                || (size > best && best < request.preferred)
            {
                best = size;
                count = 0;
            }
            if size == best {
                count += 1;
            }
        }
        (count > 0).then_some((best, count))
    }
}

/// `dh_new_group_fallback`: RFC 3526's group 14 for a largest size below
/// 3072, group 16 below 6144, and group 18 otherwise.
fn fallback(request: GroupRequest) -> DhGroup {
    if request.max < 3072 {
        DhGroup::modp_2048()
    } else if request.max < 6144 {
        DhGroup::modp_4096()
    } else {
        DhGroup::modp_8192()
    }
}

/// The bytes of a hex number, an odd count of digits read with a leading
/// zero, as OpenSSL's `BN_hex2bn` reads the generator `5`.
fn hex(digits: &str) -> Option<Vec<u8>> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let padded;
    let digits = if digits.len().is_multiple_of(2) {
        digits
    } else {
        padded = format!("0{digits}");
        &padded
    };
    (0..digits.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).ok())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The file holds the primes a Noble server lists: 71 of 2048 bits,
    /// 60 of 3072, 82 of 4096, 82 of 6144, 78 of 7680 and 80 of 8192.
    #[test]
    fn ubuntus_file_reads_whole() {
        let moduli = OpenSshModuli::ubuntu_24_04();
        let mut sizes = std::collections::BTreeMap::new();
        for group in moduli.groups() {
            *sizes.entry(group.bits()).or_insert(0) += 1;
        }
        assert_eq!(
            sizes.into_iter().collect::<Vec<_>>(),
            [
                (2048, 71),
                (3072, 60),
                (4096, 82),
                (6144, 82),
                (7680, 78),
                (8192, 80)
            ]
        );
    }

    /// The group exchange requests probed against the Noble server
    /// (OpenSSH_9.6p1 Ubuntu-3ubuntu13.20 in QEMU, 2026-11-12) as
    /// minimum, preferred and maximum bits, and the size of the group it
    /// sent, or `None` where it closed the connection instead.
    const NOBLE: [((u32, u32, u32), Option<u32>); 18] = [
        ((2048, 3072, 8192), Some(3072)),
        ((1024, 1024, 1024), None),
        ((1024, 2048, 1536), None),
        ((4096, 2048, 8192), None),
        ((8192, 8192, 8192), Some(8192)),
        ((1024, 1536, 2047), None),
        ((9000, 9000, 9000), None),
        ((2048, 2048, 8192), Some(2048)),
        ((2048, 5000, 8192), Some(6144)),
        ((2048, 8192, 7000), None),
        ((5000, 5000, 5500), Some(4096)),
        ((1024, 2048, 9000), Some(2048)),
        ((2048, 7000, 7000), Some(6144)),
        ((2048, 7680, 8192), Some(7680)),
        // Nothing within the bounds: the fallback, below the least.
        ((3000, 3000, 3000), Some(2048)),
        // Nothing within the bounds: the fallback, above the most.
        ((3100, 3100, 3500), Some(4096)),
        // In order once clamped, but not as sent: the size asked for is
        // below the least, or above the most.
        ((2000, 1500, 8192), None),
        ((2048, 9000, 8500), None),
    ];

    /// What a server with this file sends for each probed request, the
    /// request checked by `check` first.
    fn answers(check: fn(GroupRequest) -> Option<GroupRequest>) -> Vec<Option<u32>> {
        let moduli = OpenSshModuli::ubuntu_24_04();
        NOBLE
            .iter()
            .map(|&((min, preferred, max), _)| {
                let request = GroupRequest {
                    min,
                    preferred,
                    max,
                };
                check(request)
                    .and_then(|r| moduli.choose(r, &mut |_| 0))
                    .map(|g| g.bits())
            })
            .collect()
    }

    fn noble() -> Vec<Option<u32>> {
        NOBLE.iter().map(|&(_, sent)| sent).collect()
    }

    /// The transport's check of a request and this file's choice answer
    /// every probed request as the Noble server did, refusals included,
    /// and the chosen group is never larger than `most_bits` says.
    #[test]
    fn requests_are_answered_as_the_noble_server_answered() {
        assert_eq!(answers(GroupRequest::clamped), noble());
        let moduli = OpenSshModuli::ubuntu_24_04();
        for &((min, preferred, max), sent) in &NOBLE {
            let request = GroupRequest {
                min,
                preferred,
                max,
            };
            if let (Some(request), Some(sent)) = (request.clamped(), sent) {
                assert_eq!(moduli.most_bits(request), sent, "{request:?}");
            }
        }
        // Every prime of the chosen size can come out.
        let moduli = OpenSshModuli::ubuntu_24_04();
        let request = GroupRequest {
            min: 2048,
            preferred: 3072,
            max: 8192,
        };
        let mut seen = std::collections::BTreeSet::new();
        for which in 0..60 {
            let group = moduli
                .choose(request, &mut |count| {
                    assert_eq!(count, 60);
                    which
                })
                .unwrap();
            seen.insert(group.prime().to_vec());
        }
        assert_eq!(seen.len(), 60);
    }

    /// A deliberately wrong part is caught: a server that checks the
    /// order of the bounds only after clamping them, not as they were
    /// sent, answers requests the Noble server refused, and the
    /// comparison fails.
    #[test]
    fn a_server_that_skips_the_order_check_is_caught() {
        fn after_clamping_only(request: GroupRequest) -> Option<GroupRequest> {
            if request.max < 2048 {
                return None;
            }
            let clamped = GroupRequest {
                min: request.min.max(2048),
                preferred: request.preferred.clamp(2048, 8192),
                max: request.max.min(8192),
            };
            (clamped.min <= clamped.preferred && clamped.preferred <= clamped.max)
                .then_some(clamped)
        }
        let wrong = answers(after_clamping_only);
        assert_ne!(wrong, noble());
        assert!(
            wrong
                .iter()
                .zip(noble())
                .any(|(wrong, noble)| wrong.is_some() && noble.is_none())
        );
    }

    /// Lines OpenSSH would not take are refused: not a safe prime, a
    /// composite flag, never tried, or a size that is not the prime's.
    #[test]
    fn bad_lines_are_refused() {
        let line = UBUNTU_24_04.lines().find(|l| !l.starts_with('#')).unwrap();
        let fields: Vec<&str> = line.split(' ').collect();
        for (field, value) in [(1, "4"), (2, "7"), (3, "0"), (4, "2048")] {
            let mut changed = fields.clone();
            changed[field] = value;
            assert_eq!(
                OpenSshModuli::parse(&changed.join(" ")).unwrap_err(),
                BadModuli { line: 1 },
                "field {field} as {value}"
            );
        }
        assert_eq!(OpenSshModuli::parse(line).unwrap().groups().len(), 1);
    }
}
