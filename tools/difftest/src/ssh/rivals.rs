//! The servers that Fictionet's is compared with. Each lets in the run's own
//! account, by the one key that the scripts have.

use std::fs;
use std::io;
use std::os::unix::net::UnixStream;
use std::path::PathBuf;
use std::process::{Child, Command};

use rustix::net::{SocketAddrUnix, bind};

use super::cipher::{CIPHERS, CTR, MACS, SHA256_ETM};
use super::folder::{Folder, done};
use super::keys::KEXES;
use super::peer::Remote;
use super::rules::ATTEMPTS;
use super::wall::{FILES, PROGRAM, Wall};
use super::wire::Suite;

pub struct Rival {
    pub name: &'static str,
    /// The folder that the program was built in.
    program: PathBuf,
    /// The words that start it behind the wall.
    command: Vec<String>,
    /// Whether it has the MACs that authenticate the encrypted packet.
    etm: bool,
}

impl Rival {
    /// OpenSSH's, built in `program`. `files` is the folder behind the wall.
    pub fn openssh(program: PathBuf, folder: &Folder, files: &str) -> io::Result<Self> {
        folder.key(&program.join("ssh-keygen"), &format!("{files}/host"))?;
        let text = format!(
            "HostKey {FILES}/host\n\
             AuthorizedKeysFile {FILES}/authorized_keys\n\
             SshdSessionPath {PROGRAM}/sshd-session\n\
             SshdAuthPath {PROGRAM}/sshd-auth\n\
             Subsystem sftp /bin/cat\n\
             KexAlgorithms {}\n\
             Ciphers {}\n\
             MACs {}\n\
             Compression no\n\
             KbdInteractiveAuthentication no\n\
             StrictModes no\n\
             UsePAM no\n\
             MaxAuthTries {ATTEMPTS}\n\
             PermitTTY no\n\
             PermitUserRC no\n\
             PrintLastLog no\n\
             PrintMotd no\n\
             PidFile none\n\
             LogLevel QUIET\n",
            KEXES.join(","),
            CIPHERS.join(","),
            MACS.join(","),
        );
        fs::write(folder.file(files).join("sshd_config"), text)?;
        let server = format!("{PROGRAM}/sshd");
        let config = format!("{FILES}/sshd_config");
        Ok(Self {
            name: "openssh",
            program,
            command: vec![server, "-i".to_owned(), "-f".to_owned(), config],
            etm: true,
        })
    }

    /// Dropbear's, built in `program` with the options that README.md gives.
    pub fn dropbear(program: PathBuf, folder: &Folder, files: &str) -> io::Result<Self> {
        let key = folder.file(files).join("dropbear");
        let mut keygen = Command::new(program.join("dropbearkey"));
        done(keygen.args(["-t", "ed25519", "-f"]).arg(key))?;
        // `-T` is how many failed logins it gives another try.
        let command = format!(
            "{PROGRAM}/dropbear -i -r {FILES}/dropbear -D {FILES} -T {} -W 65536",
            ATTEMPTS - 1
        );
        Ok(Self {
            name: "dropbear",
            program,
            command: command.split(' ').map(str::to_owned).collect(),
            etm: false,
        })
    }

    /// Whether it has the algorithms of `suite`.
    pub fn has(&self, suite: Suite) -> bool {
        self.etm || suite.cipher != CTR || suite.mac != SHA256_ETM
    }

    /// The server for one connection, which is its standard input and output.
    pub fn start(&self, wall: &Wall) -> io::Result<Remote> {
        let (stream, theirs) = UnixStream::pair()?;
        // A server asks for the addresses of its connection, so both ends get
        // one, which the system picks.
        for end in [&stream, &theirs] {
            bind(end, &SocketAddrUnix::new_unnamed())?;
        }
        Remote::new(self.serve(wall, theirs)?, stream)
    }

    /// The server for the connection `stream`.
    pub fn serve(&self, wall: &Wall, stream: UnixStream) -> io::Result<Child> {
        wall.start(&self.program, &self.command, stream)
    }
}
