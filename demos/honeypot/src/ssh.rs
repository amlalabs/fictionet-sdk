//! A simulated bash prompt that disconnects before the first command runs.
//! All replies are made from world data; client bytes never reach a process,
//! a host file, a socket destination or an operating-system terminal.

use std::sync::Arc;
use std::time::Duration;

#[cfg(test)]
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::ssh::{auth, connection};
use fictionet::stdlib::services::ssh;
use fictionet::sync::Mutex;
use fictionet_extras::ssh::{
    HostKeySeeds, Profile, authentication_delay, honeypot, moduli::OpenSshModuli,
    password_failure_delay, terminal,
};

use crate::config::SshAuth;
use crate::observe::Observer;

/// The application's authentication policy and simulated shell factory.
pub struct Application {
    policy: SshAuth,
    profile: Profile,
    delay_secret: u64,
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
/// in every part the client sees before authentication.
pub fn server(
    fcx: &fictionet::Cx,
    policy: SshAuth,
    host_keys: Option<HostKeySeeds>,
    observer: Arc<Mutex<Observer>>,
) -> ssh::Server<honeypot::Observed<Application, Log>> {
    let seeds = host_keys.unwrap_or_else(|| {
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
    let mut profile = Profile::ubuntu_24_04();
    profile.motd = b"Welcome to Ubuntu 24.04 LTS (GNU/Linux 6.8.0-31-generic x86_64)\r\n\r\n * Documentation:  https://help.ubuntu.com\r\n * Management:     https://landscape.canonical.com\r\n * Support:        https://ubuntu.com/pro\r\n\r\n".to_vec();
    let keys = Arc::new(
        profile
            .host_keys(&seeds)
            .expect("host keys from their seeds"),
    );
    let config = profile.server_config(keys, Arc::new(OpenSshModuli::ubuntu_24_04()));
    ssh::Server {
        backlog: Some(4096),
        config: Arc::new(config),
        handler: Arc::new(honeypot::Observed {
            handler: Application {
                policy,
                profile,
                delay_secret: fcx.random_u64(),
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
        _: &ssh::Context<'_>,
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
        match &request.program {
            ssh::Program::Exec(_) | ssh::Program::Subsystem(_) => {
                output.hangup();
                Some(Shell::new(user, request.pty.is_some()))
            }
            ssh::Program::Shell => {
                let shell = Shell::new(user, request.pty.is_some());
                put(output, self.profile.login_text(true, false));
                shell.prompt(output);
                Some(shell)
            }
        }
    }
}

impl ssh::Session for Shell {
    fn input(&mut self, _: &ssh::Context<'_>, bytes: &[u8], output: &mut ssh::Output) {
        let mut echo = Vec::new();
        for &byte in bytes {
            match self.terminal.push(byte, &mut echo) {
                Ok(Some(terminal::Event::Line(line))) if line.is_empty() => {
                    put(output, &echo);
                    echo.clear();
                    self.prompt(output);
                }
                Ok(Some(terminal::Event::Line(_) | terminal::Event::End)) | Err(_) => {
                    put(output, &echo);
                    output.hangup();
                    return;
                }
                Ok(Some(terminal::Event::Interrupt)) => {
                    put(output, &echo);
                    echo.clear();
                    self.prompt(output);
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
        self.user.capacity() + self.terminal.held()
    }
}

/// A fake account and its terminal editor.
pub struct Shell {
    user: String,
    terminal: terminal::Terminal,
    pty: bool,
}
impl Shell {
    fn new(user: String, pty: bool) -> Self {
        let mut terminal = terminal::Terminal::new(8192);
        terminal.set_echo(pty);
        Self {
            user,
            terminal,
            pty,
        }
    }
    fn prompt(&self, output: &mut ssh::Output) {
        if self.pty {
            put(
                output,
                format!(
                    "{}@server:~{} ",
                    self.user,
                    if self.user == "root" { '#' } else { '$' }
                )
                .as_bytes(),
            );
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

    #[test]
    fn shell_accepts_editing_but_closes_on_submission() {
        let connection = ConnInfo::new(
            1,
            "127.0.0.1:22".parse().unwrap(),
            "127.0.0.2:30000".parse().unwrap(),
        );
        let context = ssh::Context {
            connection: &connection,
            now: fictionet::time::Instant::ZERO,
        };
        for pty in [false, true] {
            for ending in [b"\r".as_slice(), b"\n", b"\r\n", b"\x04"] {
                let mut shell = Shell::new("root".into(), pty);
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
            let mut shell = Shell::new("root".into(), true);
            let mut output = ssh::Output::default();
            shell.input(&context, &input, &mut output);
            assert!(output.write(&[]).is_err());
        }
    }

    #[test]
    fn empty_and_erased_lines_allow_another_command() {
        let connection = ConnInfo::new(
            1,
            "127.0.0.1:22".parse().unwrap(),
            "127.0.0.2:30000".parse().unwrap(),
        );
        let context = ssh::Context {
            connection: &connection,
            now: fictionet::time::Instant::ZERO,
        };
        for pty in [false, true] {
            let mut shell = Shell::new("root".into(), pty);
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
        let application = Application {
            policy: SshAuth::AnyCredentials,
            profile: Profile::ubuntu_24_04(),
            delay_secret: 0,
        };
        let connection = ConnInfo::new(
            1,
            "127.0.0.1:22".parse().unwrap(),
            "127.0.0.2:30000".parse().unwrap(),
        );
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

    #[test]
    fn exec_and_subsystems_close_immediately() {
        let application = Application {
            policy: SshAuth::AnyCredentials,
            profile: Profile::ubuntu_24_04(),
            delay_secret: 0,
        };
        let connection = ConnInfo::new(
            1,
            "127.0.0.1:22".parse().unwrap(),
            "127.0.0.2:30000".parse().unwrap(),
        );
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
}
