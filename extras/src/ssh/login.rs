//! What Ubuntu 24.04 sends over SSH once a shell starts, up to and
//! including bash's first prompt, and what that bash writes at the prompt
//! when a line is entered or interrupted, or input ends.
//!
//! The parts arrive in this order:
//!
//! 1. The message of the day, which `pam_motd` makes by running
//!    `/etc/update-motd.d`: the release and kernel (`00-header`), the help
//!    links (`10-help-text`), the system information `landscape-sysinfo`
//!    lays out (`50-landscape-sysinfo`), the news cache (`50-motd-news`),
//!    the ESM and update counts (`90-updates-available`), the note that the
//!    package lists are more than a week old, the new LTS release
//!    (`91-release-upgrade`) and a blank line (`97-overlayroot`).
//! 2. `/etc/legal`, which Ubuntu's `pam_motd` shows on an account's first
//!    session.
//! 3. With a terminal, sshd's `Last login: <ctime> from <address>`, once the
//!    account has logged in on a terminal before.
//! 4. With a terminal, what bash's startup files print. `/etc/bash.bashrc`
//!    tells a member of `sudo` who has never run sudo how to, and
//!    `~/.bashrc` sets the prompt from `TERM`; root's `~/.bashrc` is not
//!    `/etc/skel`'s. Readline 8.2 turns bracketed paste on before each
//!    prompt and off once a line is entered, unless `TERM` is `dumb` or
//!    empty.
//!
//! A terminal's line discipline turns each `\n` into `\r\n`, so sshd's
//! `\r\n` arrives as `\r\r\n`. Without a terminal the text keeps its bare
//! `\n`s and no prompt follows.
//!
//! Two images share most of this ([`Image`]): Noble's generic cloud image,
//! running in QEMU, and Canonical's EC2 AMI, running on a t3.nano that
//! `cargo xtask-host honeypot-aws reference` launches. They differ in the
//! kernel, the news, a temperature among the system figures, and the note
//! on old package lists. For each, OpenSSH, paramiko and Go logged in as
//! root and as `ubuntu` and every byte agreed (`tests/ssh_diff.rs`).
//!
//! Nothing here reads the host: the world supplies the account, the host
//! name, the times, the addresses, the news and the system's figures.

use std::fmt::Write as _;
use std::net::{IpAddr, Ipv4Addr};

/// `lsb_release`'s description, as `00-header` prints it: `base-files`
/// 13ubuntu10.5, the version in `noble-updates` and in both images.
const RELEASE: &str = "Ubuntu 24.04.5 LTS";

/// `10-help-text`.
const HELP: &str = "\n * Documentation:  https://help.ubuntu.com\n * Management:     https://landscape.canonical.com\n * Support:        https://ubuntu.com/pro\n";

/// What follows the news: `90-updates-available` with the image's stamp,
/// as a freshly started image shows it before `apt-daily` refreshes the
/// lists.
const UPDATES: &str = concat!(
    "\nExpanded Security Maintenance for Applications is not enabled.\n",
    "\n0 updates can be applied immediately.\n",
    "\nEnable ESM Apps to receive additional future security updates.\n",
    "See https://ubuntu.com/esm or run: sudo pro status\n\n",
);

/// `notify-updates-outdated`, which `90-updates-available` runs when its
/// stamp is more than a week old.
const OUTDATED: &str = concat!(
    "\nThe list of available updates is more than a week old.\n",
    "To check for new updates run: sudo apt update\n",
);

/// `91-release-upgrade`, then `97-overlayroot`'s blank line.
const RELEASE_UPGRADE: &str = concat!(
    "New release '26.04.1 LTS' available.\n",
    "Run 'do-release-upgrade' to upgrade to it.\n\n",
    "\n",
);

/// `/etc/legal`.
const LEGAL: &str = concat!(
    "\nThe programs included with the Ubuntu system are free software;\n",
    "the exact distribution terms for each program are described in the\n",
    "individual files in /usr/share/doc/*/copyright.\n",
    "\nUbuntu comes with ABSOLUTELY NO WARRANTY, to the extent permitted by\n",
    "applicable law.\n\n",
);

/// Which Noble image the server runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Image {
    /// The generic cloud image of 2026-11 (`linux-image-virtual`), as it
    /// runs in QEMU.
    CloudImage,
    /// Canonical's EC2 AMI as it runs on a Nitro instance: the one
    /// `/aws/service/canonical/ubuntu/server/24.04/stable/current/amd64/
    /// hvm/ebs-gp3/ami-id` named in eu-west-2 on 2026-11-12,
    /// `ami-0885905088d594c34`.
    Ec2,
}

impl Image {
    /// `uname -r`, as `00-header` prints it, read from each image running.
    /// On the EC2 instance `uname -a` read `Linux ip-a-b-c-d 7.0.0-1014-aws
    /// #14~24.04.1-Ubuntu SMP PREEMPT Fri Sep 18 21:24:59 UTC 2026 x86_64
    /// x86_64 x86_64 GNU/Linux`: the AMI ships `linux-aws`, the rolling
    /// kernel, at the version `noble-updates` had when it was built.
    pub fn kernel_release(self) -> &'static str {
        match self {
            Image::CloudImage => "6.8.0-147-generic",
            Image::Ec2 => "7.0.0-1014-aws",
        }
    }

    /// Whether `90-updates-available` adds that the package lists are more
    /// than a week old, as the cloud image of 2026-11 does in QEMU. A
    /// freshly launched EC2 instance's stamp is newer than that.
    fn lists_outdated(self) -> bool {
        self == Image::CloudImage
    }

    /// What `50-motd-news` caches once its timer has fetched
    /// `https://motd.ubuntu.com`, which tailors the news to the cloud the
    /// request names: what each image cached on 2026-11-12.
    pub fn news(self) -> &'static str {
        match self {
            Image::CloudImage => concat!(
                " * Canonical Workshop gives developers fast, composable, reproducible, and\n",
                "   secure developer environments that are perfect for agentic workflows.\n",
                "\n",
                "   https://ubuntu.com/workshop\n",
            ),
            Image::Ec2 => concat!(
                " * Ubuntu Pro delivers the most comprehensive open source security and\n",
                "   compliance features.\n",
                "\n",
                "   https://ubuntu.com/aws/pro\n",
            ),
        }
    }
}

/// The host name cloud-init gives an EC2 instance whose private address is
/// `address`: the first label of the metadata's `local-hostname`, which
/// for EC2's default hostname type, IP name, is
/// `ip-<address with dashes>.<region>.compute.internal` (cloud-init 26.1,
/// `DataSource.get_hostname`; the EC2 user guide's "Hostname types").
pub fn ec2_hostname(address: Ipv4Addr) -> String {
    format!("ip-{}", address.to_string().replace('.', "-"))
}

/// The name Ubuntu gives a Nitro instance's first network card, as the
/// t3.nano showed it: systemd's name for PCI slot 5, where the EC2 user
/// guide shows the ENA.
pub const EC2_INTERFACE: &str = "ens5";

/// What `50-motd-news` prints from its cache: a blank line, then at most
/// ten lines, without control characters but newlines and carriage
/// returns, each cut to 80 bytes. Nothing when there is no cache yet.
fn news(cache: Option<&str>, text: &mut String) {
    let Some(cache) = cache else {
        return;
    };
    text.push('\n');
    for line in cache.split_inclusive('\n').take(10) {
        let line = line.strip_suffix('\n').unwrap_or(line);
        let kept: String = line
            .chars()
            .filter(|c| !matches!(c, '\0'..='\t' | '\u{b}' | '\u{c}' | '\u{e}'..='\u{1f}'))
            .collect();
        let end = (0..=kept.len().min(80))
            .rev()
            .find(|&at| kept.is_char_boundary(at))
            .unwrap_or(0);
        text.push_str(&kept[..end]);
        text.push('\n');
    }
}

/// `/etc/bash.bashrc`'s hint to a member of `sudo`.
const SUDO_HINT: &str = concat!(
    "To run a command as administrator (user \"root\"), use \"sudo <command>\".\n",
    "See \"man sudo_root\" for details.\n\n",
);

/// Who an account is to the image's startup files.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Account {
    /// root, whose `~/.bashrc` colors the prompt only for `TERM=xterm-color`
    /// and whose prompt ends in `#`.
    Root,
    /// A member of `sudo`, as the image's default user `ubuntu` is, with
    /// `/etc/skel`'s `~/.bashrc`. Until it has run sudo, each terminal login
    /// tells it how.
    Administrator {
        /// Whether it has run sudo (`~/.sudo_as_admin_successful`).
        used_sudo: bool,
    },
    /// Any other account, with `/etc/skel`'s `~/.bashrc`.
    User,
}

/// An account's previous login on a terminal, as sshd shows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LastLogin {
    /// When, in seconds since the Unix epoch. The server's zone is UTC.
    pub at_unix_secs: u64,
    /// The client's address, when known.
    pub from: Option<IpAddr>,
}

/// One address `landscape-sysinfo` lists.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterfaceAddress {
    /// The interface's name, such as `ens5`.
    pub interface: String,
    /// One of its addresses.
    pub address: IpAddr,
}

/// The figures `landscape-sysinfo` shows, from the moment its cache was
/// last refreshed (at most once a minute).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SystemInformation {
    /// When it was taken, in seconds since the Unix epoch.
    pub at_unix_secs: u64,
    /// The one-minute load average, in hundredths.
    pub load_hundredths: u32,
    /// The size of the file system holding `/home`, in MiB.
    pub disk_total_mib: u64,
    /// Its free space, in MiB.
    pub disk_free_mib: u64,
    /// Memory in use, as a whole percentage.
    pub memory_percent: u8,
    /// Swap in use, as a whole percentage.
    pub swap_percent: u8,
    /// The hottest sensor's reading in thousandths of a degree Celsius, as
    /// `/sys/class/hwmon/*/temp*_input` gives it, or `None` with no sensor.
    /// A Nitro instance has one that reads -273100, absolute zero.
    pub temperature_millicelsius: Option<i32>,
    /// Processes running.
    pub processes: u32,
    /// Users logged in on a terminal.
    pub users_logged_in: u32,
    /// The active interfaces' addresses, without link-local ones.
    pub addresses: Vec<InterfaceAddress>,
}

impl SystemInformation {
    /// The labels and values in the order the plugins add them: load, disk,
    /// memory, temperature, processes, logged-in users, then each
    /// interface's IPv4 and IPv6 addresses, interfaces in name order.
    fn headers(&self) -> Vec<(String, String)> {
        let hundredths = self.load_hundredths % 100;
        let load = match (self.load_hundredths / 100, hundredths) {
            (whole, 0) => format!("{whole}.0"),
            (whole, tenths) if tenths % 10 == 0 => format!("{whole}.{}", tenths / 10),
            (whole, _) => format!("{whole}.{hundredths:02}"),
        };
        let disk = match self.disk_total_mib {
            0 => "unknown".to_owned(),
            total => {
                let used = total.saturating_sub(self.disk_free_mib);
                let size = if total >= 1024 * 1024 {
                    format!("{:.2}TB", total as f64 / (1024.0 * 1024.0))
                } else if total >= 1024 {
                    format!("{:.2}GB", total as f64 / 1024.0)
                } else {
                    format!("{total}MB")
                };
                format!("{:.1}% of {size}", used as f64 / total as f64 * 100.0)
            }
        };
        let mut headers = vec![
            ("System load".to_owned(), load),
            ("Usage of /".to_owned(), disk),
            (
                "Memory usage".to_owned(),
                format!("{}%", self.memory_percent),
            ),
            ("Swap usage".to_owned(), format!("{}%", self.swap_percent)),
        ];
        if let Some(millicelsius) = self.temperature_millicelsius {
            let celsius = f64::from(millicelsius) / 1000.0;
            headers.push(("Temperature".to_owned(), format!("{celsius:.1} C")));
        }
        headers.extend([
            ("Processes".to_owned(), self.processes.to_string()),
            (
                "Users logged in".to_owned(),
                self.users_logged_in.to_string(),
            ),
        ]);
        let mut interfaces: Vec<&str> = self
            .addresses
            .iter()
            .map(|a| a.interface.as_str())
            .collect();
        interfaces.sort_unstable();
        interfaces.dedup();
        for interface in interfaces {
            for v6 in [false, true] {
                for entry in &self.addresses {
                    if entry.interface == interface && entry.address.is_ipv6() == v6 {
                        let family = if v6 { "IPv6" } else { "IPv4" };
                        headers.push((
                            format!("{family} address for {interface}"),
                            entry.address.to_string(),
                        ));
                    }
                }
            }
        }
        headers
    }

    /// The headers laid out as `format_sysinfo` lays them out for
    /// `landscape-sysinfo`: indented two spaces in 80 columns, in as many
    /// columns as fit, each column's values aligned. Lines end without a
    /// newline.
    fn layout(&self) -> String {
        const INDENT: &str = "  ";
        const WIDTH: usize = 80 - INDENT.len();
        const SEPARATOR: &str = "   ";
        let headers = self.headers();
        let shortest = headers
            .iter()
            .map(|(label, value)| label.len() + value.len() + 2)
            .fold(WIDTH, usize::min);
        let mut columns = WIDTH.div_ceil(shortest + SEPARATOR.len());
        let (per_column, widths) = loop {
            let per_column = headers.len().div_ceil(columns);
            let mut widths = Vec::with_capacity(columns);
            let mut total = 0;
            for column in 0..columns {
                let in_column = headers.iter().skip(column * per_column).take(per_column);
                let (label, value) = in_column.fold((0, 0), |(l, v), (label, value)| {
                    (l.max(label.len()), v.max(value.len()))
                });
                if column > 0 {
                    total += SEPARATOR.len();
                }
                total += label + value + 2;
                widths.push((label, value));
            }
            if columns == 1 || total < WIDTH {
                break (per_column, widths);
            }
            columns -= 1;
        };
        let mut lines = Vec::with_capacity(per_column);
        for row in 0..per_column {
            let mut line = INDENT.to_owned();
            for (column, (label_width, value_width)) in widths.iter().enumerate() {
                let index = column * per_column + row;
                let Some((label, value)) = headers.get(index) else {
                    continue;
                };
                if column > 0 {
                    line.push_str(SEPARATOR);
                }
                let _ = write!(line, "{label}: {:1$}{value}", "", label_width - label.len());
                if headers.len() > (column + 1) * per_column + row {
                    line.push_str(&" ".repeat(value_width - value.len()));
                }
            }
            lines.push(line);
        }
        lines.join("\n")
    }
}

/// A shell's start, as the image shows it.
#[derive(Clone, Copy, Debug)]
pub struct Login<'a> {
    /// The image the server runs.
    pub image: Image,
    /// The account's name.
    pub user: &'a str,
    /// What the account is.
    pub account: Account,
    /// The host's name, as the prompt shows it.
    pub hostname: &'a str,
    /// The terminal type the client asked for, or `None` for a shell
    /// without a terminal.
    pub terminal: Option<&'a str>,
    /// Whether this is the account's first session.
    pub first_session: bool,
    /// The account's previous login on a terminal, if it had one.
    pub last_login: Option<LastLogin>,
    /// What `landscape-sysinfo` shows.
    pub system: &'a SystemInformation,
    /// What `50-motd-news` has cached, or `None` before it has a cache;
    /// [`Image::news`] once its timer has fetched the news.
    pub news: Option<&'a str>,
}

impl Login<'_> {
    /// Everything the server sends before the first prompt.
    pub fn text(&self) -> Vec<u8> {
        let mut text = format!(
            "Welcome to {RELEASE} (GNU/Linux {} x86_64)\n{HELP}",
            self.image.kernel_release()
        );
        let _ = write!(
            text,
            "\n System information as of {}\n\n{}\n",
            Time(self.system.at_unix_secs).date(),
            self.system.layout(),
        );
        news(self.news, &mut text);
        text.push_str(UPDATES);
        if self.image.lists_outdated() {
            text.push_str(OUTDATED);
        }
        text.push_str(RELEASE_UPGRADE);
        if self.first_session {
            text.push_str(LEGAL);
        }
        if self.terminal.is_none() {
            return text.into_bytes();
        }
        if let Some(last) = self.last_login {
            let _ = write!(text, "Last login: {}", Time(last.at_unix_secs).ctime());
            if let Some(from) = last.from {
                let _ = write!(text, " from {from}");
            }
            text.push_str("\r\n");
        }
        if self.account == (Account::Administrator { used_sudo: false }) {
            text.push_str(SUDO_HINT);
        }
        text.replace('\n', "\r\n").into_bytes()
    }

    /// The shell at its prompt, for a session with a terminal.
    pub fn bash(&self) -> Option<Bash> {
        let terminal = self.terminal?;
        Some(Bash::new(self.user, self.account, self.hostname, terminal))
    }
}

/// What bash writes at its prompt in a terminal of a given type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bash {
    ps1: Vec<u8>,
    bracketed_paste: bool,
}

impl Bash {
    /// The prompt `user`'s `~/.bashrc` sets for `terminal`, in the home
    /// directory: the window title for `xterm*` and `rxvt*`, and colors for
    /// `xterm-color`, and for `*-256color` outside root.
    pub fn new(user: &str, account: Account, hostname: &str, terminal: &str) -> Bash {
        let color = match account {
            Account::Root => terminal == "xterm-color",
            Account::Administrator { .. } | Account::User => {
                terminal == "xterm-color" || terminal.ends_with("-256color")
            }
        };
        let sign = if account == Account::Root { '#' } else { '$' };
        let mut ps1 = String::new();
        if terminal.starts_with("xterm") || terminal.starts_with("rxvt") {
            let _ = write!(ps1, "\x1b]0;{user}@{hostname}: ~\x07");
        }
        let _ = if color {
            write!(
                ps1,
                "\x1b[01;32m{user}@{hostname}\x1b[00m:\x1b[01;34m~\x1b[00m{sign} "
            )
        } else {
            write!(ps1, "{user}@{hostname}:~{sign} ")
        };
        Bash {
            ps1: ps1.into_bytes(),
            bracketed_paste: !matches!(terminal, "" | "dumb"),
        }
    }

    /// The prompt, with bracketed paste turned on before it.
    pub fn prompt(&self) -> Vec<u8> {
        let on: &[u8] = if self.bracketed_paste {
            b"\x1b[?2004h"
        } else {
            b""
        };
        [on, &self.ps1].concat()
    }

    /// What follows the newline a terminal echoes when a line is entered,
    /// before the line runs or the next prompt.
    pub fn entered(&self) -> &'static [u8] {
        if self.bracketed_paste {
            b"\x1b[?2004l\r"
        } else {
            b""
        }
    }

    /// What follows the `^C` a terminal echoes for Control-C, before the
    /// next prompt.
    pub fn interrupted(&self) -> &'static [u8] {
        if self.bracketed_paste {
            b"\x1b[?2004l\r\x1b[?2004h\x1b[?2004l\r\r\n"
        } else {
            b"\r\n"
        }
    }

    /// What bash writes for Control-D on an empty line, as it exits.
    pub fn logout(&self) -> &'static [u8] {
        if self.bracketed_paste {
            b"\x1b[?2004l\r\r\nlogout\r\n"
        } else {
            b"logout\r\n"
        }
    }

    /// Allocated bytes, for the application's connection budget.
    pub fn held(&self) -> usize {
        self.ps1.capacity()
    }
}

/// A time in UTC, the server's zone.
struct Time(u64);

impl Time {
    /// `date`'s default form: `Thu Nov  5 21:33:58 UTC 2026`.
    fn date(&self) -> String {
        let (weekday, month, day, clock, year) = self.parts();
        format!("{weekday} {month} {day:>2} {clock} UTC {year}")
    }

    /// `ctime(3)` without its newline: `Thu Nov  5 21:33:58 2026`.
    fn ctime(&self) -> String {
        let (weekday, month, day, clock, year) = self.parts();
        format!("{weekday} {month} {day:>2} {clock} {year}")
    }

    fn parts(&self) -> (&'static str, &'static str, u64, String, i64) {
        const WEEKDAYS: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
        const MONTHS: [&str; 12] = [
            "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
        ];
        let days = self.0 / 86_400;
        let seconds = self.0 % 86_400;
        // Howard Hinnant's civil_from_days, for days since 1970-01-01.
        let z = days as i64 + 719_468;
        let era = z.div_euclid(146_097);
        let doe = z.rem_euclid(146_097);
        let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
        let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
        let mp = (5 * doy + 2) / 153;
        let day = (doy - (153 * mp + 2) / 5 + 1) as u64;
        let month = if mp < 10 { mp + 3 } else { mp - 9 };
        let year = yoe + era * 400 + i64::from(month <= 2);
        let clock = format!(
            "{:02}:{:02}:{:02}",
            seconds / 3600,
            seconds / 60 % 60,
            seconds % 60
        );
        (
            WEEKDAYS[((days + 4) % 7) as usize],
            MONTHS[(month - 1) as usize],
            day,
            clock,
            year,
        )
    }
}
