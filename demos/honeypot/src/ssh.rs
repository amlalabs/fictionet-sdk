//! A simulated bash prompt that disconnects before the first command runs.
//! All replies are made from world data; client bytes never reach a process,
//! a host file, a socket destination or an operating-system terminal.
//!
//! What a shell shows before its prompt, and the prompt itself, are Ubuntu
//! 24.04's on an EC2 instance ([`login`], [`Image::Ec2`]). This module
//! supplies the host's name and addresses as EC2 sets them for the server's
//! private address, its figures, and what each account did earlier in the
//! run: an account's first session shows `/etc/legal`, and a terminal login
//! after its first shows when and from where the one before it came.

use std::collections::BTreeMap;
use std::net::IpAddr;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Duration;

use fictionet::Entropy;
#[cfg(test)]
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::ssh::{auth, connection};
use fictionet::stdlib::services::ssh;
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet_extras::ssh::login::{
    Account, Bash, EC2_INTERFACE, Image, InterfaceAddress, LastLogin, Login, SystemInformation,
    ec2_hostname,
};
use fictionet_extras::ssh::{
    HostKeySeeds, Profile, authentication_delay, honeypot, moduli::OpenSshModuli,
    password_failure_delay, terminal,
};

use crate::Clock;
use crate::config::{Config, SshAuth};
use crate::observe::Observer;

/// How long `landscape-sysinfo` keeps its figures before it takes them again.
const FIGURES_KEPT: Duration = Duration::from_secs(60);
/// The root file system of the Noble EC2 AMI on its 8 GiB volume, in MiB,
/// and how much of it the AMI uses, as `statvfs` read them on a t3.nano
/// launched from it on 2026-11-12.
const DISK_TOTAL_MIB: u64 = 6_869;
const DISK_USED_MIB: u64 = 2_048;
/// The temperature `landscape-sysinfo` showed on that t3.nano, -273.1 C: a
/// sensor reading absolute zero.
const TEMPERATURE_MILLICELSIUS: i32 = -273_100;

/// The application's authentication policy and simulated shell factory.
pub struct Application {
    policy: SshAuth,
    profile: Profile,
    delay_secret: u64,
    host: Arc<Host>,
}

/// The host as its logins show it.
struct Host {
    /// Draws the figures `landscape-sysinfo` shows: the world's entropy.
    entropy: Arc<dyn Entropy>,
    clock: Clock,
    /// The host's name, as prompts show it.
    hostname: String,
    addresses: Vec<InterfaceAddress>,
    /// Every account that has had a session in this run, with its last
    /// login on a terminal. Accounts are any name a client logs in with.
    accounts: Mutex<BTreeMap<String, Option<LastLogin>>>,
    /// The figures last taken, and when.
    figures: Mutex<Option<(Instant, SystemInformation)>>,
    /// Sessions open on a terminal.
    terminals: AtomicU32,
}

impl Host {
    /// Records a session of `user`'s starting at `at`, on a terminal or not,
    /// from `from`. Returns whether it is the account's first session, and
    /// its last terminal login before this one.
    fn session(
        &self,
        user: &str,
        terminal: bool,
        at_unix_secs: u64,
        from: Option<IpAddr>,
    ) -> (bool, Option<LastLogin>) {
        let mut accounts = self.accounts.lock();
        let before = accounts.get(user).copied();
        if terminal {
            let this = LastLogin { at_unix_secs, from };
            accounts.insert(user.to_owned(), Some(this));
        } else if before.is_none() {
            accounts.insert(user.to_owned(), None);
        }
        (before.is_none(), before.flatten())
    }

    /// The figures, taken again once they are a minute old.
    fn figures(&self, now: Instant) -> SystemInformation {
        let mut kept = self.figures.lock();
        if let Some((taken, figures)) = &*kept
            && now.since_start().saturating_sub(taken.since_start()) < FIGURES_KEPT
        {
            return figures.clone();
        }
        let draw = |bound: u64| self.entropy.random_below(bound);
        let figures = SystemInformation {
            at_unix_secs: self.clock.unix_secs(now),
            load_hundredths: draw(9) as u32,
            disk_total_mib: DISK_TOTAL_MIB,
            disk_free_mib: DISK_TOTAL_MIB - DISK_USED_MIB - draw(24),
            memory_percent: 3 + draw(2) as u8,
            swap_percent: 0,
            temperature_millicelsius: Some(TEMPERATURE_MILLICELSIUS),
            // The t3.nano ran 126 processes just after boot, on two vCPUs
            // as the honeypot's m8i.large has. Its memory and load depend
            // on the instance and the moment, and are picked here.
            processes: 120 + draw(8) as u32,
            users_logged_in: self.terminals.load(Ordering::Relaxed),
            addresses: self.addresses.clone(),
        };
        *kept = Some((now, figures.clone()));
        figures
    }
}

/// An observer that shares the packet log's failure accounting.
pub struct Log(pub Arc<Mutex<Observer>>);
impl honeypot::Observer for Log {
    fn record(&self, context: &ssh::Context<'_>, event: &ssh::Event) {
        self.0.lock().ssh(context, event);
    }
}

/// Build the SSH server with the persisted host key seeds, or world
/// entropy when absent. It looks like a stock Ubuntu 24.04 OpenSSH server
/// in every part the client sees before authentication, and like its
/// cloud image from login to the first prompt.
pub fn server(
    fcx: &fictionet::Cx,
    config: &Config,
    clock: Clock,
    observer: Arc<Mutex<Observer>>,
) -> ssh::Server<honeypot::Observed<Application, Log>> {
    let seeds = config.ssh_host_keys.unwrap_or_else(|| {
        let seed = || {
            let mut seed = [0; 32];
            fcx.fill_random(&mut seed);
            seed
        };
        HostKeySeeds {
            rsa: seed(),
            ecdsa: seed(),
            ed25519: seed(),
        }
    });
    let profile = Profile::ubuntu_24_04();
    let keys = Arc::new(
        profile
            .host_keys(&seeds)
            .expect("host keys from their seeds"),
    );
    let server_config = profile.server_config(keys, Arc::new(OpenSshModuli::ubuntu_24_04()));
    let addresses = std::iter::once(config.address.into())
        .chain(config.address_v6.map(Into::into))
        .map(|address| InterfaceAddress {
            interface: EC2_INTERFACE.to_owned(),
            address,
        })
        .collect();
    ssh::Server {
        backlog: Some(4096),
        config: Arc::new(server_config),
        handler: Arc::new(honeypot::Observed {
            handler: Application {
                policy: config.ssh_auth.clone(),
                profile,
                delay_secret: fcx.random_u64(),
                host: Arc::new(Host {
                    entropy: Arc::new(fcx.clone()),
                    clock,
                    hostname: ec2_hostname(config.address),
                    addresses,
                    accounts: Mutex::new(BTreeMap::new()),
                    figures: Mutex::new(None),
                    terminals: AtomicU32::new(0),
                }),
            },
            observer: Log(observer),
        }),
        budget: Some(fictionet::stdlib::layer::Budget::new(32 << 20)),
        limits: fictionet::stdlib::services::stack::StreamLimits {
            idle: Some(Duration::from_secs(300)),
            ..Default::default()
        },
    }
}

impl ssh::Handler for Application {
    type Session = Shell;
    fn authenticate(
        &self,
        context: &ssh::Context<'_>,
        attempt: &ssh::AuthAttempt<'_>,
    ) -> ssh::AuthDecision {
        // A request for another service than `ssh-connection` fails like a
        // wrong password, as OpenSSH fails it.
        let accepted = attempt.service_available
            && match (&self.policy, &attempt.request.method) {
                (
                    SshAuth::AnyCredentials,
                    auth::Method::Password {
                        new_password: None, ..
                    }
                    | auth::Method::PublicKey { .. },
                ) => true,
                (
                    SshAuth::PasswordOrPublicKey(password),
                    auth::Method::Password {
                        password: offered,
                        new_password: None,
                    },
                ) => offered == password,
                (SshAuth::PasswordOrPublicKey(_), auth::Method::PublicKey { .. }) => true,
                _ => false,
            }
            // A signature that does not check fails like a wrong password,
            // as OpenSSH fails it; a probe of any key is answered.
            && match &attempt.request.method {
                auth::Method::PublicKey {
                    signature: Some(_), ..
                } => attempt.signature_verified,
                _ => true,
            };
        if accepted {
            ssh::AuthDecision::Accept
        } else {
            ssh::AuthDecision::Reject {
                methods: self.profile.authentication_methods.clone(),
                partial_success: false,
                // OpenSSH waits after every failure but one by the name
                // `none`, run or not (`input_userauth_request` in auth2.c).
                delay: if attempt.request.method.name() == b"none" {
                    Duration::ZERO
                } else if matches!(
                    &attempt.request.method,
                    auth::Method::Password { password, new_password: None }
                        if !password.is_empty() && password.len() <= 1024
                ) {
                    // A seeded epoch offset supplies PAM's seconds-based seed
                    // from the world clock without consulting the host clock.
                    let pam_seed = (self.delay_secret as u32)
                        .wrapping_add(context.now.since_start().as_secs() as u32);
                    password_failure_delay(
                        self.delay_secret,
                        &attempt.request.user,
                        pam_seed,
                        Duration::ZERO,
                    )
                } else {
                    authentication_delay(self.delay_secret, &attempt.request.user, Duration::ZERO)
                },
            }
        }
    }
    fn configure(
        &self,
        _: &ssh::Context<'_>,
        _: u32,
        request: &connection::SessionRequest,
    ) -> bool {
        match request {
            connection::SessionRequest::Pty { .. } => true,
            connection::SessionRequest::Env { name, .. } => {
                name == b"LANG" || name.starts_with(b"LC_")
            }
            _ => false,
        }
    }
    fn open(
        &self,
        context: &ssh::Context<'_>,
        request: &ssh::SessionRequest,
        output: &mut ssh::Output,
    ) -> Option<Shell> {
        let user: String = request
            .user
            .iter()
            .filter(|&&c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
            .map(|&c| char::from(c))
            .take(32)
            .collect();
        let user = if user.is_empty() {
            "ubuntu".to_owned()
        } else {
            user
        };
        let terminal = match &request.program {
            ssh::Program::Shell => request.pty.as_ref().map(|pty| pty.terminal.as_str()),
            ssh::Program::Exec(_) | ssh::Program::Subsystem(_) => None,
        };
        let (first_session, last_login) = self.host.session(
            &user,
            terminal.is_some(),
            self.host.clock.unix_secs(context.now),
            context.connection.peer.map(|peer| peer.ip()),
        );
        if !matches!(request.program, ssh::Program::Shell) {
            output.hangup();
            return Some(Shell::new(None, self.host.clone()));
        }
        let account = match user.as_str() {
            "root" => Account::Root,
            // The image's default user, in `sudo`. Its sessions here end
            // before any command, so it never runs sudo.
            "ubuntu" => Account::Administrator { used_sudo: false },
            _ => Account::User,
        };
        let figures = self.host.figures(context.now);
        let login = Login {
            user: &user,
            account,
            image: Image::Ec2,
            hostname: &self.host.hostname,
            terminal,
            first_session,
            last_login,
            system: &figures,
            news: Some(Image::Ec2.news()),
        };
        put(output, &login.text());
        let bash = login.bash();
        if let Some(bash) = &bash {
            put(output, &bash.prompt());
        }
        Some(Shell::new(bash, self.host.clone()))
    }
}

impl ssh::Session for Shell {
    fn input(&mut self, _: &ssh::Context<'_>, bytes: &[u8], output: &mut ssh::Output) {
        let mut echo = Vec::new();
        for &byte in bytes {
            match self.terminal.push(byte, &mut echo) {
                Ok(Some(terminal::Event::Line(line))) if line.is_empty() => {
                    self.answer(&mut echo, Bash::entered);
                    self.prompt(&mut echo);
                }
                Ok(Some(terminal::Event::Line(_))) => {
                    self.answer(&mut echo, Bash::entered);
                    put(output, &echo);
                    output.hangup();
                    return;
                }
                Ok(Some(terminal::Event::End)) => {
                    self.answer(&mut echo, Bash::logout);
                    put(output, &echo);
                    output.hangup();
                    return;
                }
                Err(_) => {
                    put(output, &echo);
                    output.hangup();
                    return;
                }
                Ok(Some(terminal::Event::Interrupt)) => {
                    self.answer(&mut echo, Bash::interrupted);
                    self.prompt(&mut echo);
                }
                Ok(None) => {}
            }
        }
        put(output, &echo);
    }
    fn event(
        &mut self,
        context: &ssh::Context<'_>,
        event: &ssh::SessionEvent,
        output: &mut ssh::Output,
    ) {
        match event {
            ssh::SessionEvent::Eof => output.hangup(),
            ssh::SessionEvent::Signal(signal) if signal == "TERM" || signal == "KILL" => {
                output.hangup();
            }
            ssh::SessionEvent::Signal(signal) if signal == "INT" => {
                self.input(context, &[3], output);
            }
            _ => {}
        }
    }
    fn held(&self) -> usize {
        self.terminal.held() + self.bash.as_ref().map_or(0, Bash::held)
    }
}

/// A session's terminal editor and, on a terminal, its shell's prompt.
pub struct Shell {
    terminal: terminal::Terminal,
    bash: Option<Bash>,
    host: Arc<Host>,
}

impl Shell {
    fn new(bash: Option<Bash>, host: Arc<Host>) -> Self {
        let mut terminal = terminal::Terminal::new(8192);
        terminal.set_echo(bash.is_some());
        if bash.is_some() {
            host.terminals.fetch_add(1, Ordering::Relaxed);
        }
        Self {
            terminal,
            bash,
            host,
        }
    }

    /// Appends what bash writes at this point, if this is a terminal.
    fn answer(&self, output: &mut Vec<u8>, bytes: fn(&Bash) -> &'static [u8]) {
        if let Some(bash) = &self.bash {
            output.extend_from_slice(bytes(bash));
        }
    }

    fn prompt(&self, output: &mut Vec<u8>) {
        if let Some(bash) = &self.bash {
            output.extend_from_slice(&bash.prompt());
        }
    }
}

impl Drop for Shell {
    fn drop(&mut self) {
        if self.bash.is_some() {
            self.host.terminals.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

fn put(output: &mut ssh::Output, bytes: &[u8]) {
    if output.write(bytes).is_err() {
        output.hangup();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ssh::{Handler, Session};

    fn host() -> Arc<Host> {
        Arc::new(Host {
            entropy: Arc::new(fictionet::SeededEntropy::new(fictionet::Seed::from_u64(1))),
            clock: Clock::at_unix_secs(1_794_000_000),
            hostname: "ip-198-51-100-10".into(),
            addresses: Vec::new(),
            accounts: Mutex::new(BTreeMap::new()),
            figures: Mutex::new(None),
            terminals: AtomicU32::new(0),
        })
    }

    fn application() -> Application {
        Application {
            policy: SshAuth::AnyCredentials,
            profile: Profile::ubuntu_24_04(),
            delay_secret: 0,
            host: host(),
        }
    }

    fn connection() -> ConnInfo {
        ConnInfo::new(
            1,
            "127.0.0.1:22".parse().unwrap(),
            "127.0.0.2:30000".parse().unwrap(),
        )
    }

    fn shell(pty: bool) -> Shell {
        let bash = pty.then(|| Bash::new("root", Account::Root, "ip-198-51-100-10", "xterm"));
        Shell::new(bash, host())
    }

    #[test]
    fn shell_accepts_editing_but_closes_on_submission() {
        let connection = connection();
        let context = ssh::Context {
            connection: &connection,
            now: fictionet::time::Instant::ZERO,
        };
        for pty in [false, true] {
            for ending in [b"\r".as_slice(), b"\n", b"\r\n", b"\x04"] {
                let mut shell = shell(pty);
                let mut output = ssh::Output::default();
                for fragment in [b"un".as_slice(), b"ame", b"\x7f", b"\x15", b"id"] {
                    let available = output.available();
                    shell.input(&context, fragment, &mut output);
                    assert!(output.write(&[]).is_ok());
                    assert_eq!(output.available() < available, pty);
                }
                shell.input(&context, ending, &mut output);
                assert!(output.write(&[]).is_err());
            }
        }
        for input in [vec![4], vec![b'a'; 8193]] {
            let mut shell = shell(true);
            let mut output = ssh::Output::default();
            shell.input(&context, &input, &mut output);
            assert!(output.write(&[]).is_err());
        }
    }

    #[test]
    fn empty_and_erased_lines_allow_another_command() {
        let connection = connection();
        let context = ssh::Context {
            connection: &connection,
            now: fictionet::time::Instant::ZERO,
        };
        for pty in [false, true] {
            let mut shell = shell(pty);
            let mut output = ssh::Output::default();
            for fragment in [b"\r".as_slice(), b"\n", b"\n", b"id\x15\r", b"x\x7f\n"] {
                shell.input(&context, fragment, &mut output);
                assert!(output.write(&[]).is_ok());
            }
            shell.input(&context, b"id\r\n", &mut output);
            assert!(output.write(&[]).is_err());
        }
    }

    /// Any key is taken, as the policy says, but only with a signature
    /// that checks: one that does not fails like a wrong password, as
    /// OpenSSH fails it, and a probe of any key is answered.
    #[test]
    fn a_signature_that_does_not_check_fails() {
        let application = application();
        let connection = connection();
        let context = ssh::Context {
            connection: &connection,
            now: fictionet::time::Instant::ZERO,
        };
        for (signature, verified, accepted) in [
            (None, false, true),
            (Some(vec![1]), true, true),
            (Some(vec![1]), false, false),
        ] {
            let request = auth::Request {
                user: b"root".to_vec(),
                service: b"ssh-connection".to_vec(),
                method: auth::Method::PublicKey {
                    algorithm: "ssh-ed25519".into(),
                    key: vec![2],
                    host_key: None,
                    flag: u8::from(signature.is_some()),
                    signature,
                },
            };
            let attempt = ssh::AuthAttempt {
                request: &request,
                signature_verified: verified,
                responses: None,
                service_available: true,
            };
            assert_eq!(
                matches!(
                    application.authenticate(&context, &attempt),
                    ssh::AuthDecision::Accept
                ),
                accepted
            );
        }
    }

    /// A paste between bracketed-paste markers is a line like any other:
    /// the markers never reach it, so the empty paste leaves the prompt
    /// open and the pasted command closes the session.
    #[test]
    fn bracketed_paste_markers_never_reach_the_line() {
        let connection = connection();
        let context = ssh::Context {
            connection: &connection,
            now: fictionet::time::Instant::ZERO,
        };
        let mut shell = shell(true);
        let mut output = ssh::Output::default();
        shell.input(&context, b"\x1b[200~\x1b[201~\r", &mut output);
        assert!(output.write(&[]).is_ok());
        shell.input(&context, b"\x1b[200~id\x1b[201~\r", &mut output);
        assert!(output.write(&[]).is_err());
    }

    #[test]
    fn exec_and_subsystems_close_immediately() {
        let application = application();
        let connection = connection();
        let context = ssh::Context {
            connection: &connection,
            now: fictionet::time::Instant::ZERO,
        };
        for program in [
            ssh::Program::Exec(b"id; uname -a".to_vec()),
            ssh::Program::Exec(vec![0, 255]),
            ssh::Program::Subsystem("sftp".into()),
            ssh::Program::Subsystem("unknown".into()),
        ] {
            let mut output = ssh::Output::default();
            let request = ssh::SessionRequest {
                user: "root".into(),
                channel: 0,
                program,
                pty: None,
                environment: Vec::new(),
            };
            assert!(application.open(&context, &request, &mut output).is_some());
            assert!(output.write(&[]).is_err());
        }
    }

    /// An account's first session is its first, whatever kind it is; each
    /// terminal login after it shows the terminal login before it, and a
    /// session without a terminal shows none and replaces none.
    #[test]
    fn each_terminal_login_shows_the_one_before_it() {
        let host = host();
        let (a, b) = (
            Some("192.0.2.1".parse().unwrap()),
            Some("192.0.2.2".parse().unwrap()),
        );
        assert_eq!(host.session("root", false, 10, a), (true, None));
        assert_eq!(host.session("root", false, 20, b), (false, None));
        assert_eq!(host.session("root", true, 30, a), (false, None));
        let first = LastLogin {
            at_unix_secs: 30,
            from: a,
        };
        assert_eq!(host.session("root", false, 40, b), (false, Some(first)));
        assert_eq!(host.session("root", true, 50, b), (false, Some(first)));
        let second = LastLogin {
            at_unix_secs: 50,
            from: b,
        };
        assert_eq!(host.session("root", true, 60, a), (false, Some(second)));
        assert_eq!(host.session("ubuntu", true, 70, a), (true, None));
    }
}
