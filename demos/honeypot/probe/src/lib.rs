//! Reports and packet checks shared by the EC2 client and the evidence checker.

pub mod frames;

use serde::{Deserialize, Serialize};
use std::net::{Ipv4Addr, SocketAddr};

pub type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Report {
    pub address: Ipv4Addr,
    pub raw_address: Ipv4Addr,
    pub peer_mac: Option<frames::Mac>,
    pub mptcp: Outcome<Mptcp>,
    pub ssh: Outcome<Ssh>,
    pub private_hosts: Outcome<PrivateHosts>,
    pub gates: Outcome<Gates>,
    pub fleet: Outcome<Fleet>,
    pub port_zero: PortZero,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PortZero {
    pub sent: Vec<Vec<u8>>,
    pub outcome: Outcome<()>,
}

impl PortZero {
    pub fn value(&self) -> Result<&Vec<Vec<u8>>> {
        self.outcome.value()?;
        Ok(&self.sent)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Outcome<T> {
    Passed(T),
    Failed(String),
}
impl<T> Outcome<T> {
    pub fn from_result(result: Result<T>) -> Self {
        match result {
            Ok(value) => Self::Passed(value),
            Err(error) => Self::Failed(error.to_string()),
        }
    }
    pub fn value(&self) -> Result<&T> {
        match self {
            Self::Passed(value) => Ok(value),
            Self::Failed(error) => Err(error.clone().into()),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Mptcp {
    pub source: SocketAddr,
    pub destination: SocketAddr,
    pub flags: u32,
    pub local_token: u32,
    pub request: Vec<u8>,
    pub response: Vec<u8>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Ssh {
    pub exit_code: i32,
    pub input: Vec<u8>,
    pub output: Vec<u8>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrivateHosts {
    pub http_status: u16,
    pub tls_status: u16,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Gates {
    pub mcp_completions: u32,
    pub a2a_sections: u32,
    pub short_refused: u32,
    pub repeated_refused: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Fleet {
    pub credential_shapes: usize,
    pub masked_refused: bool,
    pub probes: Vec<Timing>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Timing {
    pub path: String,
    pub elapsed_ms: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Clients,
    Silent,
    Alive,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Options {
    pub address: Ipv4Addr,
    pub raw_address: Ipv4Addr,
    pub interface: String,
    pub mode: Mode,
    pub peer_mac: Option<frames::Mac>,
}

impl Options {
    pub fn parse(args: impl IntoIterator<Item = String>) -> Result<Self> {
        let mut args = args.into_iter();
        let mut address = None;
        let mut raw_address = None;
        let mut interface = None;
        let mut mode = None;
        let mut peer_mac = None;
        while let Some(flag) = args.next() {
            let value = args.next().ok_or("option needs a value")?;
            match flag.as_str() {
                "--address" if address.is_none() => address = Some(value.parse()?),
                "--raw-address" if raw_address.is_none() => raw_address = Some(value.parse()?),
                "--interface" if interface.is_none() => {
                    if value.is_empty()
                        || value.len() > 15
                        || value == "."
                        || value == ".."
                        || value
                            .bytes()
                            .any(|b| b == b'/' || b == b':' || b.is_ascii_whitespace() || b == 0)
                    {
                        return Err("invalid interface name".into());
                    }
                    interface = Some(value);
                }
                "--peer-mac" if peer_mac.is_none() => {
                    let bytes: Vec<u8> = value
                        .split(':')
                        .map(|p| u8::from_str_radix(p, 16))
                        .collect::<std::result::Result<_, _>>()?;
                    peer_mac = Some(bytes.try_into().map_err(|_| "MAC needs six octets")?);
                }
                "--mode" if mode.is_none() => {
                    mode = Some(match value.as_str() {
                        "clients" => Mode::Clients,
                        "silent" => Mode::Silent,
                        "alive" => Mode::Alive,
                        _ => return Err("unknown probe mode".into()),
                    })
                }
                _ => return Err(format!("unknown or repeated option {flag}").into()),
            }
        }
        Ok(Self {
            address: address.ok_or("missing data address")?,
            raw_address: raw_address.ok_or("missing raw interface address")?,
            interface: interface.ok_or("missing raw interface name")?,
            mode: mode.unwrap_or(Mode::Clients),
            peer_mac,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn command_line_requires_addresses_and_an_interface() {
        let args = [
            "--address",
            "10.0.0.2",
            "--raw-address",
            "10.0.0.4",
            "--interface",
            "ens6",
        ]
        .map(str::to_owned);
        let options = Options::parse(args.clone()).unwrap();
        assert_eq!(options.address, Ipv4Addr::new(10, 0, 0, 2));
        assert_eq!(options.raw_address, Ipv4Addr::new(10, 0, 0, 4));
        assert_eq!(options.mode, Mode::Clients);
        assert!(Options::parse(args[..4].iter().cloned()).is_err());
        for bad in ["../ens6", "", "two names"] {
            let mut invalid = args.clone();
            invalid[5] = bad.into();
            assert!(Options::parse(invalid).is_err());
        }
        let mut repeated = args.to_vec();
        repeated.extend(["--address".into(), "10.0.0.5".into()]);
        assert!(Options::parse(repeated).is_err());
    }
}
