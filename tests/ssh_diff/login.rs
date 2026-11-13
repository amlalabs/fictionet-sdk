//! A shell's start, from login to its first prompt, and bash's answers at
//! that prompt, compared byte for byte with the Noble server's
//! (`fictionet_extras::ssh::login`).
//!
//! Each client logs in to the Noble server with `SSH_DIFF_NOBLE_KEY` and
//! starts a shell on a terminal, as bots do: OpenSSH's `ssh -tt`, paramiko's
//! `invoke_shell` (`paramiko/login.py`), also without a terminal, and Go's
//! `RequestPty` (the Go client's `login`). The server needs the stock image's
//! accounts: cloud-init with `users: [default]`, `disable_root: false` and
//! the key in `ssh_authorized_keys`, so that `ubuntu` and `root` both take it.
//!
//! What belongs to the host and its moment is read from the Noble server and
//! given to ours: the time and figures `landscape-sysinfo` printed and the
//! last login, parsed from what it sent; its host name, its file system's
//! size, whether `ubuntu` has run sudo and the news `50-motd-news` cached,
//! read by commands run over SSH first, which also make sure the account
//! has had a session before. Ours then shows the same login to the same
//! client, and every byte must agree. The kernel is the image's
//! (`SSH_DIFF_NOBLE_IMAGE=ec2` for Canonical's EC2 AMI, otherwise the generic
//! cloud image), and news the server cached must be the news
//! [`Image::news`] gives that image.

use std::io::Read;
use std::net::IpAddr;
use std::sync::mpsc;
use std::time::Duration;

use fictionet_extras::ssh::login::{
    Account, Bash, Image, InterfaceAddress, LastLogin, Login, SystemInformation,
};
use fictionet_extras::ssh::terminal::{Event, Terminal};

use super::*;

/// What a login shows that belongs to the host and its moment.
#[derive(Clone, Debug)]
struct Facts {
    account: Account,
    hostname: String,
    last_login: Option<LastLogin>,
    system: SystemInformation,
    news: Option<String>,
}

/// Shows each shell the login `facts` hold, in the terminal the client
/// asked for or, for the control, in `terminal`.
struct Shows {
    facts: Arc<Mutex<Option<Facts>>>,
    terminal: Option<String>,
}

impl ssh::Handler for Shows {
    type Session = Prompt;
    fn authenticate(
        &self,
        _: &ssh::Context<'_>,
        attempt: &ssh::AuthAttempt<'_>,
    ) -> ssh::AuthDecision {
        match &attempt.request.method {
            auth::Method::PublicKey { signature, .. }
                if signature.is_none() || attempt.signature_verified =>
            {
                ssh::AuthDecision::Accept
            }
            _ => ssh::AuthDecision::Reject {
                methods: vec![ssh::AuthMethod::PublicKey],
                partial_success: false,
                delay: Duration::ZERO,
            },
        }
    }
    fn open(
        &self,
        _: &ssh::Context<'_>,
        request: &ssh::SessionRequest,
        output: &mut ssh::Output,
    ) -> Option<Prompt> {
        let facts = self.facts.lock().unwrap().clone()?;
        let terminal = match &self.terminal {
            Some(terminal) => Some(terminal.clone()),
            None => request.pty.as_ref().map(|pty| pty.terminal.clone()),
        };
        let login = Login {
            image: image(),
            user: std::str::from_utf8(&request.user).ok()?,
            account: facts.account,
            hostname: &facts.hostname,
            terminal: terminal.as_deref(),
            first_session: false,
            last_login: facts.last_login,
            system: &facts.system,
            news: facts.news.as_deref(),
        };
        output.write(&login.text()).ok()?;
        let bash = login.bash();
        if let Some(bash) = &bash {
            output.write(&bash.prompt()).ok()?;
        }
        let mut terminal = Terminal::new(8192);
        terminal.set_echo(bash.is_some());
        Some(Prompt { terminal, bash })
    }
}

/// A shell at its prompt: an empty line or Control-C brings the prompt
/// back, and Control-D logs out.
struct Prompt {
    terminal: Terminal,
    bash: Option<Bash>,
}

impl ssh::Session for Prompt {
    fn input(&mut self, _: &ssh::Context<'_>, bytes: &[u8], output: &mut ssh::Output) {
        let Some(bash) = &self.bash else {
            return;
        };
        let mut echo = Vec::new();
        for &byte in bytes {
            match self.terminal.push(byte, &mut echo) {
                Ok(Some(Event::Line(_))) => {
                    echo.extend_from_slice(bash.entered());
                    echo.extend_from_slice(&bash.prompt());
                }
                Ok(Some(Event::Interrupt)) => {
                    echo.extend_from_slice(bash.interrupted());
                    echo.extend_from_slice(&bash.prompt());
                }
                Ok(Some(Event::End)) => {
                    echo.extend_from_slice(bash.logout());
                    let _ = output.write(&echo);
                    output.exit(0);
                    return;
                }
                Ok(None) | Err(_) => {}
            }
        }
        let _ = output.write(&echo);
    }
}

/// A world showing logins, reached from a local port.
struct Logins {
    port: u16,
    facts: Arc<Mutex<Option<Facts>>>,
    stop: Option<fictionet::End>,
    thread: Option<std::thread::JoinHandle<fictionet::Result>>,
}

impl Logins {
    /// Shows each login in the terminal the client asks for, or in
    /// `terminal` when one is given.
    fn start(terminal: Option<&str>) -> Logins {
        let facts = Arc::new(Mutex::new(None));
        let server = ssh::Server {
            config: Arc::new(ubuntu()),
            handler: Arc::new(Shows {
                facts: facts.clone(),
                terminal: terminal.map(str::to_owned),
            }),
            limits: Default::default(),
            budget: None,
            backlog: None,
        };
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let (stop, stopped) = fictionet::pair();
        let thread = std::thread::spawn(move || serve(server, listener, stopped));
        Logins {
            port,
            facts,
            stop: Some(stop),
            thread: Some(thread),
        }
    }

    fn address(&self) -> String {
        format!("127.0.0.1:{}", self.port)
    }
}

impl Drop for Logins {
    fn drop(&mut self) {
        drop(self.stop.take());
        if let Some(thread) = self.thread.take() {
            let result = thread.join().unwrap();
            if !std::thread::panicking() {
                result.unwrap();
            }
        }
    }
}

/// A client logging in with a terminal: the bytes the server sent until it
/// went quiet, then those it sent back to each step.
enum Client {
    OpenSsh,
    Paramiko(Vec<Vec<u8>>),
    Go(PathBuf),
}

impl Client {
    fn name(&self) -> &'static str {
        match self {
            Client::OpenSsh => "OpenSSH",
            Client::Paramiko(_) => "paramiko",
            Client::Go(_) => "Go",
        }
    }

    fn login(&self, address: &str, user: &str, terminal: &str) -> Vec<Vec<u8>> {
        let key = noble_key();
        match self {
            Client::OpenSsh => vec![openssh_login(address, user, &key, terminal)],
            Client::Paramiko(steps) => {
                let out = checked(
                    Command::new(python())
                        .arg("-I")
                        .arg(fixtures().join("paramiko/login.py"))
                        .args([address, user])
                        .arg(&key)
                        .arg(terminal)
                        .args(steps.iter().map(|step| hex(step))),
                );
                String::from_utf8(out.stdout)
                    .unwrap()
                    .lines()
                    .map(unhex)
                    .collect()
            }
            Client::Go(binary) => vec![
                checked(
                    Command::new(binary)
                        .args(["login", address, user])
                        .arg(&key)
                        .arg(terminal),
                )
                .stdout,
            ],
        }
    }
}

/// `ssh -tt` with `TERM` set, its input held open, until the server has
/// been quiet for two seconds.
fn openssh_login(address: &str, user: &str, key: &Path, terminal: &str) -> Vec<u8> {
    let (host, port) = address.rsplit_once(':').unwrap();
    let mut child = Command::new("ssh")
        .args(["-F", "/dev/null", "-tt", "-p", port])
        .args(["-o", "StrictHostKeyChecking=no"])
        .args(["-o", "UserKnownHostsFile=/dev/null"])
        .args(["-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes"])
        .args(["-o", "LogLevel=error"])
        .arg("-i")
        .arg(key)
        .arg(format!("{user}@{host}"))
        .env("TERM", terminal)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let mut stdout = child.stdout.take().unwrap();
    let (send, chunks) = mpsc::channel();
    std::thread::spawn(move || {
        let mut chunk = [0; 65536];
        while let Ok(n @ 1..) = stdout.read(&mut chunk) {
            if send.send(chunk[..n].to_vec()).is_err() {
                return;
            }
        }
    });
    let mut received = Vec::new();
    while let Ok(chunk) = chunks.recv_timeout(Duration::from_secs(2)) {
        received.extend(chunk);
    }
    let _ = child.kill();
    let _ = child.wait();
    received
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
        .collect()
}

/// Runs `command` on the Noble server as `user`, with the key.
fn noble_command(user: &str, command: &str) -> String {
    let noble = noble();
    let (host, port) = noble.rsplit_once(':').unwrap();
    let out = checked(
        Command::new("ssh")
            .args(["-F", "/dev/null", "-T", "-p", port])
            .args(["-o", "StrictHostKeyChecking=no"])
            .args(["-o", "UserKnownHostsFile=/dev/null"])
            .args(["-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes"])
            .args(["-o", "LogLevel=error"])
            .arg("-i")
            .arg(noble_key())
            .arg(format!("{user}@{host}"))
            .arg(command)
            .stdin(std::process::Stdio::null()),
    );
    String::from_utf8(out.stdout).unwrap()
}

/// Seconds since the Unix epoch of a UTC date and time.
fn unix_secs(month: &str, day: &str, clock: &str, year: &str) -> u64 {
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let m = MONTHS.iter().position(|&name| name == month).unwrap() as i64 + 1;
    let (d, y): (i64, i64) = (day.parse().unwrap(), year.parse().unwrap());
    // Howard Hinnant's days_from_civil.
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146_097 + doe - 719_468;
    let seconds: Vec<i64> = clock.split(':').map(|n| n.parse().unwrap()).collect();
    (days * 86_400 + seconds[0] * 3600 + seconds[1] * 60 + seconds[2]) as u64
}

/// What commands read on the Noble server. As root: the system figures
/// `landscape-sysinfo` caches for a minute, taken afresh, and the size and
/// free blocks of the file system holding `/home` at that moment, so the two
/// agree while a new instance's disk still fills. As `user`: its host name,
/// whether the account has run sudo, and the news `50-motd-news` has cached.
/// That command is a session of the account's, so a login after it is never
/// the account's first, and it comes within the minute the figures are kept.
fn read_host(user: &str) -> String {
    let disk = noble_command(
        "root",
        "rm -f /var/lib/landscape/landscape-sysinfo.cache && /etc/update-motd.d/50-landscape-sysinfo >/dev/null && stat -f -c '%b %f %s' /home",
    );
    let account = noble_command(
        user,
        "hostname; test -e ~/.sudo_as_admin_successful && echo sudo; echo @news; test -e /var/cache/motd-news && echo @cache && cat /var/cache/motd-news; true",
    );
    format!("{disk}{account}")
}

/// The facts the Noble server showed `user` in `login`, with those
/// `read_host` read.
fn facts(account: Account, host: &str, login: &[u8]) -> Facts {
    let (host, news) = host.split_once("@news\n").unwrap();
    // The cache is missing until `50-motd-news` first runs.
    let news = news.strip_prefix("@cache\n").map(str::to_owned);
    let lines: Vec<&str> = host.lines().collect();
    let disk: Vec<u64> = lines[0].split(' ').map(|n| n.parse().unwrap()).collect();
    let account = match account {
        Account::Administrator { .. } => Account::Administrator {
            used_sudo: lines.get(2) == Some(&"sudo"),
        },
        other => other,
    };
    // A terminal turns each newline into CR LF; without one they stay bare.
    let text = String::from_utf8_lossy(login).replace("\r\n", "\n");
    let (_, system) = text
        .split_once(" System information as of ")
        .expect("the system information");
    let (date, system) = system.split_once("\n\n").unwrap();
    let (headers, _) = system.split_once("\n\n").unwrap();
    let date: Vec<&str> = date.split_whitespace().collect();
    let mut figures = SystemInformation {
        at_unix_secs: unix_secs(date[1], date[2], date[3], date[5]),
        load_hundredths: 0,
        disk_total_mib: disk[0] * disk[2] / (1024 * 1024),
        disk_free_mib: disk[1] * disk[2] / (1024 * 1024),
        memory_percent: 0,
        swap_percent: 0,
        temperature_millicelsius: None,
        processes: 0,
        users_logged_in: 0,
        addresses: Vec::new(),
    };
    for line in headers.lines() {
        // A label ends in a colon; padding is two or more spaces, and a
        // value holds single spaces at most.
        let tokens: Vec<&str> = line
            .split("  ")
            .map(str::trim)
            .filter(|t| !t.is_empty())
            .collect();
        let mut tokens = tokens.into_iter();
        while let Some(token) = tokens.next() {
            let (label, value) = match token.split_once(": ") {
                Some((label, value)) => (label, value),
                None => (token.strip_suffix(':').unwrap(), tokens.next().unwrap()),
            };
            match label {
                "System load" => {
                    let (whole, fraction) = value.split_once('.').unwrap();
                    let fraction = format!("{fraction:0<2}");
                    figures.load_hundredths =
                        whole.parse::<u32>().unwrap() * 100 + fraction.parse::<u32>().unwrap();
                }
                "Usage of /" => {}
                "Memory usage" => {
                    figures.memory_percent = value.trim_end_matches('%').parse().unwrap()
                }
                "Swap usage" => figures.swap_percent = value.trim_end_matches('%').parse().unwrap(),
                "Temperature" => {
                    let celsius: f64 = value.strip_suffix(" C").unwrap().parse().unwrap();
                    figures.temperature_millicelsius = Some((celsius * 1000.0).round() as i32);
                }
                "Processes" => figures.processes = value.parse().unwrap(),
                "Users logged in" => figures.users_logged_in = value.parse().unwrap(),
                _ => {
                    let interface = label
                        .strip_prefix("IPv4 address for ")
                        .or_else(|| label.strip_prefix("IPv6 address for "))
                        .unwrap_or_else(|| panic!("an unknown header: {label}"));
                    figures.addresses.push(InterfaceAddress {
                        interface: interface.to_owned(),
                        address: value.parse().unwrap(),
                    });
                }
            }
        }
    }
    let last_login = text.split_once("Last login: ").map(|(_, line)| {
        let words: Vec<&str> = line.lines().next().unwrap().split(' ').collect();
        let words: Vec<&str> = words.into_iter().filter(|w| !w.is_empty()).collect();
        LastLogin {
            at_unix_secs: unix_secs(words[1], words[2], words[3], words[4]),
            from: words.get(6).map(|from| from.parse::<IpAddr>().unwrap()),
        }
    });
    Facts {
        account,
        hostname: lines[1].to_owned(),
        news,
        last_login,
        system: figures,
    }
}

/// The two servers' bytes, where they differ, for each client, account and
/// terminal: what came before the prompt, and the answer to each step.
fn login_differences(ours: &Logins) -> Vec<String> {
    let noble = noble();
    let steps = vec![b"\r".to_vec(), b"\x03".to_vec(), b"\x04".to_vec()];
    let cases = [
        (Client::Paramiko(steps.clone()), "vt100"),
        (Client::Paramiko(steps.clone()), "xterm-256color"),
        (Client::Paramiko(steps), "dumb"),
        (Client::Paramiko(Vec::new()), "-"),
        (Client::OpenSsh, "xterm-256color"),
        (Client::Go(go_login()), "xterm"),
    ];
    let accounts = [
        ("root", Account::Root),
        ("ubuntu", Account::Administrator { used_sudo: false }),
    ];
    let mut differences = Vec::new();
    for (client, terminal) in &cases {
        for (user, account) in accounts {
            let host = read_host(user);
            let theirs = client.login(&noble, user, terminal);
            assert!(
                theirs.iter().all(|bytes| !bytes.is_empty()),
                "{} as {user} in {terminal}: the Noble server sent nothing",
                client.name()
            );
            let facts = facts(account, &host, &theirs[0]);
            if let Some(news) = facts.news.as_deref().filter(|news| !news.is_empty())
                && news != image().news()
            {
                differences.push(format!(
                    "the news cached as {user}:\n  Noble: {news:?}\n  ours:  {:?}",
                    image().news()
                ));
            }
            *ours.facts.lock().unwrap() = Some(facts.clone());
            let mine = client.login(&ours.address(), user, terminal);
            if theirs != mine {
                differences.push(format!(
                    "{} as {user} in {terminal}, with {facts:?}:\n  Noble: {:?}\n  ours:  {:?}",
                    client.name(),
                    theirs
                        .iter()
                        .map(|b| String::from_utf8_lossy(b))
                        .collect::<Vec<_>>(),
                    mine.iter()
                        .map(|b| String::from_utf8_lossy(b))
                        .collect::<Vec<_>>(),
                ));
            }
        }
    }
    differences
}

/// The image the Noble server runs, as `SSH_DIFF_NOBLE_IMAGE` names it:
/// `ec2` for Canonical's EC2 AMI, otherwise the generic cloud image.
fn image() -> Image {
    match std::env::var("SSH_DIFF_NOBLE_IMAGE").as_deref() {
        Ok("ec2") => Image::Ec2,
        _ => Image::CloudImage,
    }
}

/// The Go client, built.
fn go_login() -> PathBuf {
    match go().command.into_iter().next() {
        Some(binary) => binary,
        None => unreachable!("the Go client is one binary"),
    }
}

/// Every client, as root and as `ubuntu`, in each terminal type, and
/// paramiko also without a terminal, sees the same bytes from ours as from
/// the Noble server: the message of the day, the last login, the sudo hint,
/// the bracketed-paste switch and the prompt; and, from paramiko, the
/// answers to an empty line, Control-C and Control-D.
#[test]
fn logins_show_what_the_noble_server_shows() {
    let ours = Logins::start(None);
    let differences = login_differences(&ours);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

/// A deliberately wrong part is caught: the same logins shown as if every
/// client asked for a `dumb` terminal, which bash gives no bracketed paste,
/// window title or colors, differ from the Noble server's. paramiko's
/// `vt100` login differs only in bracketed paste.
#[test]
fn a_prompt_without_bracketed_paste_is_told_apart() {
    let ours = Logins::start(Some("dumb"));
    let differences = login_differences(&ours);
    eprintln!("{}", differences.join("\n"));
    for case in ["paramiko as root in vt100", "paramiko as ubuntu in vt100"] {
        assert!(
            differences.iter().any(|d| d.starts_with(case)),
            "{case} was not told apart"
        );
    }
}
