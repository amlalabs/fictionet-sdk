//! Protected persistent sensor state.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::Path;

use fictionet_extras::ssh::HostKeySeeds;

fn effective_uid() -> libc::uid_t {
    // SAFETY: geteuid takes no pointers and cannot invalidate Rust storage.
    unsafe { libc::geteuid() }
}

pub struct State {
    _lock: File,
    pub sensor_id: String,
    /// The SSH host keys' seeds. The Ed25519 one is the file the sensor
    /// has always kept; the RSA and ECDSA ones came with them later.
    pub host_keys: HostKeySeeds,
}

impl State {
    pub fn open(path: &Path) -> io::Result<Self> {
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(path)?;
        let metadata = fs::symlink_metadata(path)?;
        if !metadata.is_dir()
            || metadata.uid() != effective_uid()
            || metadata.permissions().mode() & 0o077 != 0
        {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "state directory must be owned by this user and have mode 0700",
            ));
        }
        let lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW)
            .open(path.join("lock"))?;
        lock.try_lock().map_err(io::Error::other)?;
        let identity = secret(&path.join("sensor-id"), 16)?;
        let sensor_id = identity.iter().map(|b| format!("{b:02x}")).collect();
        let seed = |name: &str| -> io::Result<[u8; 32]> {
            Ok(secret(&path.join(name), 32)?.try_into().unwrap())
        };
        let host_keys = HostKeySeeds {
            ed25519: seed("ssh-host-key")?,
            ecdsa: seed("ssh-host-ecdsa-key")?,
            rsa: seed("ssh-host-rsa-key")?,
        };
        Ok(Self {
            _lock: lock,
            sensor_id,
            host_keys,
        })
    }
}

fn secret(path: &Path, size: usize) -> io::Result<Vec<u8>> {
    match OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW)
        .open(path)
    {
        Ok(file) => {
            let metadata = file.metadata()?;
            if !metadata.is_file()
                || metadata.len() != size as u64
                || metadata.uid() != effective_uid()
                || metadata.permissions().mode() & 0o077 != 0
            {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "sensor identity and key must be intact private files owned by this user",
                ));
            }
            let mut bytes = Vec::with_capacity(size);
            file.take(size as u64).read_to_end(&mut bytes)?;
            Ok(bytes)
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            let mut bytes = vec![0; size];
            File::open("/dev/urandom")?.read_exact(&mut bytes)?;
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(path)?;
            file.write_all(&bytes)?;
            file.sync_all()?;
            File::open(path.parent().unwrap())?.sync_all()?;
            Ok(bytes)
        }
        Err(error) => Err(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn state_persists_identity_key_and_prevents_concurrent_use() {
        let directory = std::env::temp_dir().join(format!(
            "honeypot-state-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let first = State::open(&directory).unwrap();
        let keys = first.host_keys;
        let identity = first.sensor_id.clone();
        assert!(State::open(&directory).is_err());
        drop(first);
        let second = State::open(&directory).unwrap();
        assert_eq!(second.host_keys, keys);
        assert_eq!(second.sensor_id, identity);
        drop(second);
        fs::set_permissions(
            directory.join("ssh-host-key"),
            fs::Permissions::from_mode(0o644),
        )
        .unwrap();
        assert!(State::open(&directory).is_err());
        fs::remove_dir_all(directory).unwrap();
    }
}
