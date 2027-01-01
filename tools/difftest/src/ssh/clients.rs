//! The real clients, and how each is told to do what a case asks.

use std::io;
use std::path::PathBuf;
use std::process::Command;

use super::cases::{Case, Login, Use};
use super::cipher;
use super::folder::{Folder, done};
use super::keys::KEXES;

pub enum Client {
    /// The folder that OpenSSH was built in.
    OpenSsh(PathBuf),
    /// The folder that Dropbear was built in.
    Dropbear(PathBuf),
    /// The program built from `tools/difftest/ssh-client`.
    Go(PathBuf),
}

impl Client {
    pub const fn name(&self) -> &'static str {
        match self {
            Self::OpenSsh(_) => "openssh",
            Self::Dropbear(_) => "dropbear",
            Self::Go(_) => "go",
        }
    }

    /// The client's own status when a signal ended the program.
    pub const fn killed(&self) -> i32 {
        match self {
            Self::OpenSsh(_) | Self::Go(_) => 255,
            Self::Dropbear(_) => 0,
        }
    }

    /// The client's own statuses when it does not get in.
    pub const fn refused(&self) -> &'static [i32] {
        match self {
            Self::OpenSsh(_) | Self::Go(_) => &[255],
            Self::Dropbear(_) => &[0, 1],
        }
    }

    /// `stderr` without the lines that Dropbear's client puts there itself:
    /// empty ones, and ones that begin with its path.
    pub fn without_own(&self, stderr: &str) -> String {
        let own = |line: &&str| match self {
            Self::Dropbear(path) => *line == "\n" || line.starts_with(&*path.to_string_lossy()),
            Self::OpenSsh(_) | Self::Go(_) => false,
        };
        let lines = stderr.split_inclusive('\n');
        lines.filter(|line| !own(line)).collect()
    }

    /// Writes the key `name` as the client reads it, when it reads another
    /// form than OpenSSH's.
    pub fn convert(&self, folder: &Folder, name: &str) -> io::Result<()> {
        let Self::Dropbear(path) = self else {
            return Ok(());
        };
        let from = folder.file(name);
        let mut command = Command::new(path.join("dropbearconvert"));
        command.args(["openssh", "dropbear"]).arg(&from);
        done(command.arg(from.with_extension("dropbear")))
    }

    /// The command for `case`; `None` when the client cannot do it. The
    /// options `first` go to OpenSSH's client.
    pub fn command(
        &self,
        case: &Case,
        folder: &Folder,
        first: &[&str],
    ) -> io::Result<Option<Command>> {
        let relay = format!(
            "{} --ssh-relay {}",
            std::env::current_exe()?.display(),
            folder.socket().display()
        );
        let mut command = match self {
            Self::OpenSsh(path) => {
                let mut command = crate::client(path.join("ssh"))?;
                command.args(first);
                openssh(&mut command, case, folder, &relay);
                command
            }
            Self::Dropbear(path) => {
                let named = case.kex == KEXES[0]
                    && [cipher::CHACHA, cipher::CTR].contains(&case.cipher)
                    && case.mac == cipher::SHA256;
                if !named || case.client_rekeys.is_some() || case.many > 1 || case.unread > 0 {
                    return Ok(None);
                }
                let mut command = crate::client(path.join("dbclient"))?;
                dropbear(&mut command, case, folder, &relay);
                command
            }
            Self::Go(path) => {
                let mut command = crate::client(path)?;
                go(&mut command, case, folder);
                command
            }
        };
        // Neither the account's own files nor its agent are looked at.
        command.env("HOME", folder.path());
        command.env_remove("SSH_AUTH_SOCK");
        Ok(Some(command))
    }
}

fn openssh(command: &mut Command, case: &Case, folder: &Folder, relay: &str) {
    let mut option = |text: String| {
        command.arg("-o").arg(text);
    };
    option(format!("ProxyCommand={relay}"));
    option(format!("KexAlgorithms={}", case.kex));
    option(format!("Ciphers={}", case.cipher));
    option(format!("MACs={}", case.mac));
    for fixed in [
        "StrictHostKeyChecking=no",
        "UserKnownHostsFile=/dev/null",
        "GlobalKnownHostsFile=/dev/null",
        "IdentityAgent=none",
        "IdentitiesOnly=yes",
        "NumberOfPasswordPrompts=1",
        "LogLevel=ERROR",
    ] {
        option(fixed.to_owned());
    }
    if let Some(octets) = case.client_rekeys {
        option(format!("RekeyLimit={octets}"));
    }
    if case.alive {
        option("ServerAliveInterval=1".to_owned());
    }
    if case.many > 1 || case.unread > 0 {
        option(format!("ControlPath={}", folder.file("control").display()));
    }
    command.args(["-F", "none", "-T"]);
    match case.login {
        Login::Keys(names) => {
            for name in names {
                command.arg("-i").arg(folder.file(name));
            }
            command.args(["-o", "PreferredAuthentications=publickey"]);
        }
        Login::Password(word) => {
            command.args(["-o", "PreferredAuthentications=password"]);
            command.env("SSH_ASKPASS", folder.file("askpass"));
            command.env("SSH_ASKPASS_REQUIRE", "force");
            command.env("WORD", word);
        }
    }
    if matches!(case.wants, Use::Subsystem(_)) {
        command.arg("-s");
    }
    command.arg(format!("{}@fictionet", case.user));
    command.args(case.wants.words());
}

fn dropbear(command: &mut Command, case: &Case, folder: &Folder, relay: &str) {
    command.args(["-y", "-y", "-T", "-q", "-J", relay]);
    command.args(["-c", case.cipher, "-m", case.mac]);
    // The seconds between keep-alives. This client looks whether it is done
    // only when something wakes it.
    command.args(["-K", if case.alive { "1" } else { "10" }]);
    match case.login {
        Login::Keys(names) => {
            for name in names {
                let key = folder.file(name).with_extension("dropbear");
                command.arg("-i").arg(key);
            }
        }
        Login::Password(word) => {
            command.env("DROPBEAR_PASSWORD", word);
        }
    }
    if matches!(case.wants, Use::Subsystem(_)) {
        command.arg("-s");
    }
    command.arg(format!("{}@fictionet", case.user));
    command.args(case.wants.words());
}

fn go(command: &mut Command, case: &Case, folder: &Folder) {
    command.arg("-socket").arg(folder.socket());
    command.args(["-user", &case.user, "-kex", case.kex]);
    command.args(["-cipher", case.cipher, "-mac", case.mac]);
    command.args(["-many", &case.many.to_string()]);
    command.args(["-unread", &case.unread.to_string()]);
    if let Some(octets) = case.client_rekeys {
        command.args(["-rekey", &octets.to_string()]);
    }
    if case.alive {
        command.arg("-alive");
    }
    match case.login {
        Login::Keys(names) => {
            for name in names {
                command.arg("-key").arg(folder.file(name));
            }
        }
        Login::Password(word) => {
            command.args(["-password", word]);
        }
    }
    if matches!(case.wants, Use::Subsystem(_)) {
        command.arg("-subsystem");
    }
    command.args(case.wants.words());
}
