//! Preserve the operating system error number across the startup report.
//! Errors created by the application keep their diagnostic text.

use std::io;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

#[derive(Serialize, Deserialize)]
struct Error {
    errno: Option<i32>,
    message: String,
}

pub fn serialize<S: Serializer>(error: &io::Error, serializer: S) -> Result<S::Ok, S::Error> {
    Error {
        errno: error.raw_os_error(),
        message: error.to_string(),
    }
    .serialize(serializer)
}

pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<io::Error, D::Error> {
    let error = Error::deserialize(deserializer)?;
    Ok(match error.errno {
        Some(errno) => io::Error::from_raw_os_error(errno),
        None => io::Error::other(error.message),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::xdp::interface::{Connection, Path, Route};
    use crate::xdp::{OpenError, Refusal, Rejected, Stage};

    fn round_trip(error: OpenError) -> OpenError {
        serde_json::from_slice(&serde_json::to_vec(&error).unwrap()).unwrap()
    }

    #[test]
    fn startup_failures_keep_their_variants_and_facts() {
        let route = Route {
            interface: "eth0".into(),
            destination: "0.0.0.0".parse().unwrap(),
            prefix: 0,
        };
        let refusals = vec![
            Refusal::Address("10.0.0.1".parse().unwrap()),
            Refusal::DefaultRoute(route.clone()),
            Refusal::Connection(
                Connection {
                    local: "10.0.0.1:22".parse().unwrap(),
                    peer: "10.0.0.2:42100".parse().unwrap(),
                },
                Path::Route(route),
            ),
        ];
        let OpenError::Refused(actual) = round_trip(OpenError::Refused(refusals.clone())) else {
            panic!("lost refusal")
        };
        assert_eq!(actual, refusals);
        assert!(matches!(
            round_trip(OpenError::Occupied),
            OpenError::Occupied
        ));
        let OpenError::Io { stage, source } = round_trip(OpenError::Io {
            stage: Stage::ReadInterface,
            source: io::Error::from_raw_os_error(libc::ENODEV),
        }) else {
            panic!("lost I/O failure")
        };
        assert_eq!(stage, Stage::ReadInterface);
        assert_eq!(source.raw_os_error(), Some(libc::ENODEV));
        let OpenError::Rejected(rejected) = round_trip(OpenError::Rejected(Rejected {
            error: io::Error::from_raw_os_error(libc::EACCES),
            log: "invalid instruction".into(),
        })) else {
            panic!("lost verifier rejection")
        };
        assert_eq!(rejected.error.raw_os_error(), Some(libc::EACCES));
        assert!(!rejected.log.is_empty());
        let OpenError::Unrestored { error, restore } = round_trip(OpenError::Unrestored {
            error: Box::new(OpenError::Occupied),
            restore: io::Error::from_raw_os_error(libc::EIO),
        }) else {
            panic!("lost restoration failure")
        };
        assert!(matches!(*error, OpenError::Occupied));
        assert_eq!(restore.raw_os_error(), Some(libc::EIO));
    }
}
