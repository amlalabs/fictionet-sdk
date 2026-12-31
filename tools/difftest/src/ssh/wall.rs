//! A wall around another server. Behind it are only the server's program and
//! the files made for the run: no home, no other program's sockets, processes
//! or environment, and no network but a loopback of its own.

use std::io::{self, BufRead, BufReader, Read};
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};

/// Where a program finds the run's files, and itself.
pub const FILES: &str = "/mnt/files";
pub const PROGRAM: &str = "/mnt/program";

/// Runs as root of new namespaces, with the two folders and the account's
/// numbers. The program gets the account back and no right over the
/// namespaces, and all of its processes end with this shell.
const BUILD: &str = r#"
set -e
cd /
ip link set lo up
mount -t tmpfs -o mode=755 tmpfs /mnt
mkdir /mnt/files /mnt/program
mount -o bind,ro "$1" /mnt/files
mount -o bind,ro "$2" /mnt/program
for place in /home /root /tmp /var/tmp /dev/shm /sys /run; do
    mount -t tmpfs -o mode=755 tmpfs "$place"
done
mkdir -p "$HOME"
user=$3 group=$4
shift 4
unshare --user --map-user="$user" --map-group="$group" -- \
    sh -c 'echo ready >&2; exec "$@" 2>/dev/null' sh "$@"
exit
"#;

/// The account that the run has, which is the only one that a server without
/// rights can log in.
pub struct Account {
    pub name: String,
    user: String,
    group: String,
    home: String,
}

impl Account {
    pub fn new() -> io::Result<Self> {
        let user = Command::new("id").arg("-u").output()?.stdout;
        let user = String::from_utf8_lossy(user.trim_ascii_end()).into_owned();
        let line = Command::new("getent").args(["passwd", &user]).output()?;
        let line = String::from_utf8_lossy(&line.stdout).into_owned();
        let fields: Vec<&str> = line.trim_end().split(':').collect();
        let [name, _, user, group, _, home, _] = fields[..] else {
            return Err(io::Error::other("the run's account is not known"));
        };
        let [name, user, group, home] = [name, user, group, home].map(str::to_owned);
        Ok(Self {
            name,
            user,
            group,
            home,
        })
    }
}

pub struct Wall {
    account: Account,
    files: PathBuf,
}

impl Wall {
    /// A wall with the folder `files` behind it. Fails unless it holds.
    pub fn new(account: Account, files: PathBuf) -> io::Result<Self> {
        let wall = Self { account, files };
        let seen = wall.look()?;
        if seen == "lo\n" {
            return Ok(wall);
        }
        Err(io::Error::other(format!("the wall lets through: {seen}")))
    }

    /// What a program behind the wall sees of the machine: files, networks
    /// and the environment.
    fn look(&self) -> io::Result<String> {
        const LOOK: &str = r#"
            for place in ~ /root /tmp /var/tmp /dev/shm /sys /run; do ls -A "$place"; done
            sed -n 's/^ *\([^ ]*\):.*/\1/p' /proc/net/dev
            env | grep -v '^\(HOME\|OLDPWD\|PATH\|PWD\|SHLVL\|_\)='
        "#;
        let (mut stream, theirs) = UnixStream::pair()?;
        let command = ["sh", "-c", LOOK].map(str::to_owned);
        let mut child = self.start(&self.files, &command, theirs)?;
        let mut seen = String::new();
        stream.read_to_string(&mut seen)?;
        child.wait()?;
        Ok(seen)
    }

    /// Starts `command` with the folder `program` behind the wall too, and
    /// `stream` as its input and output. Killing the child ends all that the
    /// command has started.
    pub fn start(
        &self,
        program: &Path,
        command: &[String],
        stream: UnixStream,
    ) -> io::Result<Child> {
        let Account {
            user, group, home, ..
        } = &self.account;
        let mut child = Command::new("unshare")
            .args(["--user", "--map-root-user", "--mount", "--net", "--ipc"])
            .args(["--pid", "--fork", "--mount-proc", "--kill-child"])
            .args(["sh", "-c", BUILD, "sh"])
            .args([&self.files, program])
            .args([user, group])
            .args(command)
            .env_clear()
            .env("PATH", "/usr/sbin:/usr/bin:/sbin:/bin")
            .env("HOME", home)
            .stdin(OwnedFd::from(stream.try_clone()?))
            .stdout(OwnedFd::from(stream))
            .stderr(Stdio::piped())
            .spawn()?;
        let mut errors = BufReader::new(child.stderr.take().expect("it is piped"));
        let mut said = String::new();
        errors.read_line(&mut said)?;
        if said == "ready\n" {
            return Ok(child);
        }
        errors.read_to_string(&mut said)?;
        child.wait()?;
        Err(io::Error::other(format!("no wall, so no run: {said}")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "needs a system that lets every user make namespaces"]
    fn a_server_sees_no_home_and_no_network() -> io::Result<()> {
        let outside = Account::new()?.home;
        assert!(std::fs::read_dir(outside)?.next().is_some());
        let files = std::env::temp_dir().join(format!("fictionet-wall-{}", std::process::id()));
        std::fs::create_dir(&files)?;
        let wall = Wall::new(Account::new()?, files.clone());
        std::fs::remove_dir(files)?;
        wall.map(|_| ())
    }
}
