//! A folder of the run's own, for what other programs read from files: keys
//! made for this run, and sockets. It goes away with the run.

use std::fs::{self, DirBuilder, OpenOptions};
use std::io::{self, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use base64::Engine as _;
use base64::prelude::BASE64_STANDARD;

pub struct Folder(PathBuf);

impl Folder {
    pub fn new() -> io::Result<Self> {
        let name = format!("fictionet-ssh-{}", std::process::id());
        let path = std::env::temp_dir().join(name);
        DirBuilder::new().mode(0o700).create(&path)?;
        Ok(Self(path))
    }

    pub fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    /// Where the server listens.
    pub fn socket(&self) -> PathBuf {
        self.file("socket")
    }

    /// Writes a program that prints the word in its environment, as a client
    /// asks for a password.
    pub fn askpass(&self) -> io::Result<()> {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o700)
            .open(self.file("askpass"))?;
        file.write_all(b"#!/bin/sh\necho \"$WORD\"\n")
    }

    /// Makes an Ed25519 key in the files `name` and `name.pub`.
    pub fn key(&self, keygen: &Path, name: &str) -> io::Result<()> {
        let mut command = Command::new(keygen);
        command.args(["-q", "-t", "ed25519", "-N", "", "-f"]);
        done(command.arg(self.file(name)))
    }

    /// Lets the owner of the public key `blob` log in to OpenSSH's server.
    pub fn authorize(&self, blob: &[u8]) -> io::Result<()> {
        let line = format!("ssh-ed25519 {}\n", BASE64_STANDARD.encode(blob));
        fs::write(self.file("authorized_keys"), line)
    }

    /// The key `name.pub` as SSH writes it.
    pub fn public_key(&self, name: &str) -> io::Result<Vec<u8>> {
        let line = fs::read_to_string(self.file(name).with_extension("pub"))?;
        let blob = line.split(' ').nth(1).unwrap_or_default();
        BASE64_STANDARD.decode(blob).map_err(io::Error::other)
    }
}

/// The name of the account that the run has, which is the only one that a
/// server without rights can log in.
pub fn account() -> io::Result<String> {
    let name = Command::new("id").arg("-un").output()?.stdout;
    Ok(String::from_utf8_lossy(name.trim_ascii_end()).into_owned())
}

/// Runs a program that must succeed.
pub fn done(command: &mut Command) -> io::Result<()> {
    if command.stderr(Stdio::null()).status()?.success() {
        return Ok(());
    }
    Err(io::Error::other(format!("{command:?} failed")))
}

impl Drop for Folder {
    fn drop(&mut self) {
        if let Err(error) = fs::remove_dir_all(&self.0) {
            eprintln!("difftest: {} stays: {error}", self.0.display());
        }
    }
}
