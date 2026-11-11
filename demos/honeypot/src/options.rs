//! The executable's command line: `honeypot run` and `honeypot replay`.
//! In the library so the deployment tooling builds its command lines
//! against the same parser.

use std::collections::BTreeMap;
use std::net::Ipv4Addr;
use std::path::PathBuf;

use fictionet_host::xdp::InterfaceName;

use crate::Args;
use crate::config::{Flag, SshAuth};
use crate::record::{
    CompanyHost, Configuration, Listener, ObservationKind, Persona, SshAuthPolicy,
};

pub const HELP: &str = "honeypot run --interface NAME [OPTIONS]\n\
  --interface NAME        The data ENA the honeypot takes over with native XDP\n\
  --state-dir PATH        Protected persistent identity, key, and run evidence\n\
  --enrollment PATH       Model templates for live attribution (shibboleth-infer fit)\n\
  --address IPV4 [--address-v6 IPV6]   The server's addresses on the link\n\
  --gateway IPV4 [--gateway-v6 IPV6]   The link's gateways\n\
  --public-address IPV4   The public address mapped to --address, recorded only\n\
  --ssh PORT [--http PORT] [--http-profile caddy|nginx]\n\
  --mcp PORT --a2a PORT --fleet PORT   Northbank simulated company services\n\
  --ssh-auth accept|reject|password:VALUE\n\
  --queue-bytes N --max-record-bytes N --rotate-bytes N --retain-files N\n\
  --restricted-evidence  Retain exact decrypted SSH bytes in protected files\n\
  --version              Build version\n\
run refuses an interface that has an address or a route, carries a connection,\n\
is not an ENA, or does not read back MTU 1500 and one queue after it sets them.\n\
The dashboard is at http://127.0.0.1:8700/ while it runs.\n\
\n\
honeypot replay LOG [--enrollment PATH] [--dashboard]\n\
  Rebuilds the verdicts of a stored log (a state directory or one events file)\n\
  and prints each visitor's last one. --dashboard then serves the dashboard\n\
  from it at http://127.0.0.1:8700/ until stopped.\n";

/// `honeypot replay`'s options.
pub struct Replay {
    pub log: PathBuf,
    pub enrollment: Option<PathBuf>,
    pub dashboard: bool,
}

impl Replay {
    /// Parses the arguments after `replay`.
    pub fn parse(arguments: impl IntoIterator<Item = String>) -> fictionet::Result<Self> {
        let mut log = None;
        let mut enrollment = None;
        let mut dashboard = false;
        let mut it = arguments.into_iter();
        while let Some(argument) = it.next() {
            match argument.as_str() {
                "--dashboard" if !dashboard => dashboard = true,
                "--enrollment" if enrollment.is_none() => {
                    enrollment = Some(
                        it.next()
                            .ok_or_else(|| fictionet::Error::msg("--enrollment needs a path"))?
                            .into(),
                    );
                }
                flag if flag.starts_with("--") => {
                    return Err(fictionet::Error::msg(format!(
                        "unknown or repeated option {flag}"
                    )));
                }
                _ if log.is_none() => log = Some(argument.into()),
                _ => return Err(fictionet::Error::msg("replay reads one log")),
            }
        }
        Ok(Self {
            log: log.ok_or_else(|| fictionet::Error::msg("replay needs a log"))?,
            enrollment,
            dashboard,
        })
    }
}

pub struct Options {
    pub args: Args,
    pub interface: InterfaceName,
    pub public_address: Option<Ipv4Addr>,
    pub state_dir: PathBuf,
    pub enrollment: Option<PathBuf>,
    pub restricted_evidence: bool,
    pub queue_bytes: usize,
    pub max_record_bytes: usize,
    pub rotate_bytes: u64,
    pub retain_files: usize,
}

impl Options {
    pub fn parse(arguments: impl IntoIterator<Item = String>) -> fictionet::Result<Self> {
        let mut args: Vec<_> = arguments.into_iter().collect();
        if args.first().is_some_and(|v| v == "run") {
            args.remove(0);
        }
        let mut values: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut it = args.into_iter();
        while let Some(flag) = it.next() {
            let key = flag.strip_prefix("--").ok_or_else(|| {
                fictionet::Error::msg(format!("expected an option, got {flag:?}"))
            })?;
            let value = if key == "restricted-evidence" {
                "true".into()
            } else {
                it.next()
                    .filter(|v| !v.starts_with("--"))
                    .ok_or_else(|| fictionet::Error::msg(format!("{flag} needs a value")))?
            };
            let entries = values.entry(key.to_owned()).or_default();
            if !entries.is_empty() && !Flag::parse(&flag)?.is_some_and(|flag| flag.repeats()) {
                return Err(fictionet::Error::msg(format!("duplicate option {flag}")));
            }
            entries.push(value);
        }
        Self::resolve(values)
    }

    fn resolve(mut values: BTreeMap<String, Vec<String>>) -> fictionet::Result<Self> {
        let interface: InterfaceName = take(&mut values, "interface")
            .ok_or_else(|| fictionet::Error::msg("run needs --interface NAME"))?
            .parse()?;
        let public_address: Option<Ipv4Addr> = take(&mut values, "public-address")
            .map(|v| v.parse())
            .transpose()?;
        let state_dir = take(&mut values, "state-dir")
            .unwrap_or_else(|| "honeypot-state".into())
            .into();
        let enrollment = take(&mut values, "enrollment").map(PathBuf::from);
        let restricted_evidence = boolean(&mut values, "restricted-evidence")?;
        let queue_bytes = number(&mut values, "queue-bytes", 8 * 1024 * 1024)?;
        let max_record_bytes = number(&mut values, "max-record-bytes", 1024 * 1024)?;
        let rotate_bytes = number(&mut values, "rotate-bytes", 64 * 1024 * 1024)?;
        let retain_files = number(&mut values, "retain-files", 32)?;
        if max_record_bytes > queue_bytes
            || queue_bytes > 1024 * 1024 * 1024
            || rotate_bytes < max_record_bytes
            || retain_files < 3
        {
            return Err(fictionet::Error::msg(
                "require record <= queue <= 1 GiB, rotation >= record and retention >= 3 files",
            ));
        }
        let mut persona = Vec::new();
        for (key, entries) in values {
            let flag = format!("--{key}");
            if Flag::parse(&flag)?.is_none() {
                return Err(fictionet::Error::msg(format!("unknown option {flag}")));
            }
            for value in entries {
                persona.extend([flag.clone(), value]);
            }
        }
        let args = Args::parse(persona)?;
        let mut ports = std::collections::HashSet::new();
        for port in &args.config.ports {
            if port.number == 0 || !ports.insert(port.number) {
                return Err(fictionet::Error::msg(
                    "listener ports must be distinct and nonzero; port zero remains closed",
                ));
            }
        }
        let company: Vec<_> = args
            .config
            .ports
            .iter()
            .filter_map(|p| Some(p.service.trap()?.host()))
            .collect();
        if !company.is_empty()
            && (ports.contains(&53)
                || company
                    .iter()
                    .any(|host| host.address == args.config.address))
        {
            return Err(fictionet::Error::msg(
                "Company services reserve DNS port 53 and separate private host addresses",
            ));
        }
        Ok(Self {
            args,
            interface,
            public_address,
            state_dir,
            enrollment,
            restricted_evidence,
            queue_bytes,
            max_record_bytes,
            rotate_bytes: rotate_bytes as u64,
            retain_files,
        })
    }

    /// This run's configuration, as the log records it, without the SSH password.
    pub fn configuration(&self) -> Configuration {
        let config = &self.args.config;
        Configuration {
            build: env!("CARGO_PKG_VERSION").into(),
            interface: self.interface.clone(),
            public_address: self.public_address,
            address: config.address,
            address_v6: config.address_v6,
            persona: Persona::of(config),
            listeners: config
                .ports
                .iter()
                .map(|port| Listener {
                    port: port.number,
                    service: port.service.clone(),
                })
                .collect(),
            company_hosts: config
                .ports
                .iter()
                .filter_map(|port| Some(port.service.trap()?.host()))
                .map(|host| CompanyHost {
                    name: host.name.clone(),
                    address: host.address,
                    http: 80,
                    https: 443,
                })
                .collect(),
            ssh_auth: match config.ssh_auth {
                SshAuth::Reject => SshAuthPolicy::Reject,
                SshAuth::AnyCredentials => SshAuthPolicy::Accept,
                SshAuth::PasswordOrPublicKey(_) => {
                    SshAuthPolicy::ConfiguredPasswordOrSignedPublicKey
                }
            },
            internet_ipv4: config.internet.ipv4,
            internet_ipv6: config.internet.ipv6,
            burst_window_ms: config.burst.window.as_millis() as u64,
            burst_syns: config.burst.syns,
            gateway: config.gateway,
            gateway_v6: config.gateway_v6.into(),
            observations: ObservationKind::ALL.to_vec(),
            state_dir: self.state_dir.clone(),
            restricted_evidence: self.restricted_evidence,
            queue_bytes: self.queue_bytes,
            max_record_bytes: self.max_record_bytes,
            rotate_bytes: self.rotate_bytes,
            retain_files_per_stream: self.retain_files,
            observation_state_limit_per_map: crate::observe::STATE_LIMIT,
            connection_limit: crate::CONNECTION_LIMIT,
        }
    }
}

fn take(values: &mut BTreeMap<String, Vec<String>>, key: &str) -> Option<String> {
    values.remove(key).map(|mut v| v.remove(0))
}
fn boolean(values: &mut BTreeMap<String, Vec<String>>, key: &str) -> fictionet::Result<bool> {
    take(values, key)
        .map(|v| v.parse::<bool>().map_err(fictionet::Error::from))
        .unwrap_or(Ok(false))
}
fn number(
    values: &mut BTreeMap<String, Vec<String>>,
    key: &str,
    default: usize,
) -> fictionet::Result<usize> {
    let value = take(values, key)
        .map(|v| v.parse::<usize>())
        .transpose()?
        .unwrap_or(default);
    if value == 0 {
        return Err(fictionet::Error::msg(format!("{key} must be positive")));
    }
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn options(line: &str) -> fictionet::Result<Options> {
        Options::parse(line.split_whitespace().map(String::from))
    }

    #[test]
    fn rejects_conflicting_and_unknown_options() {
        let parsed = options("run --interface ens6 --ssh 22 --gateway 192.0.2.1").unwrap();
        assert_eq!(parsed.interface.as_str(), "ens6");
        assert_eq!(parsed.public_address, None);
        for line in [
            "--ssh 22",
            "--interface ens6/x",
            "--interface ens6 --interface ens7",
            "--interface ens6 --public-address 2001:db8::1",
            "--interface ens6 --ssh 0",
            "--interface ens6 --ssh 22 --http 22",
            "--interface ens6 --queue-bytes 1",
            "--interface ens6 --state-dir a --state-dir b",
            "--interface ens6 --ssh 53 --mcp 8081",
            "--interface ens6 --address 10.44.0.11 --mcp 8081",
            "--interface ens6 --unknown 1",
        ] {
            assert!(options(line).is_err(), "{line}");
        }
    }

    #[test]
    fn the_public_address_is_recorded_and_not_used_as_the_server_address() {
        let parsed =
            options("run --interface ens6 --address 10.0.2.20 --public-address 203.0.113.9")
                .unwrap();
        let configuration = parsed.configuration();
        assert_eq!(configuration.address, Ipv4Addr::new(10, 0, 2, 20));
        assert_eq!(
            configuration.public_address,
            Some(Ipv4Addr::new(203, 0, 113, 9))
        );
        assert_eq!(configuration.interface, parsed.interface);
    }

    #[test]
    fn every_company_service_records_its_declared_host() {
        let services = crate::traps::services().unwrap();
        let mut arguments = vec!["--interface".into(), "ens6".into()];
        for (index, service) in services.iter().enumerate() {
            arguments.extend([format!("--{}", service.name()), (8081 + index).to_string()]);
        }
        let configuration = Options::parse(arguments).unwrap().configuration();
        assert_eq!(configuration.company_hosts.len(), services.len());
        for service in services {
            let host = service.host();
            assert!(!host.name.is_empty());
            let recorded = configuration
                .company_hosts
                .iter()
                .find(|recorded| recorded.name == host.name)
                .unwrap();
            assert_eq!(recorded.address, host.address);
        }
    }

    #[test]
    fn configuration_leaves_out_the_ssh_password_and_parsing_writes_nothing() {
        let state = std::env::temp_dir().join(format!(
            "honeypot-options-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let options = Options::parse([
            "run".into(),
            "--interface".into(),
            "ens6".into(),
            "--state-dir".into(),
            state.to_str().unwrap().into(),
            "--ssh-auth".into(),
            "password:private-value".into(),
        ])
        .unwrap();
        let configuration = serde_json::to_string(&options.configuration()).unwrap();
        assert!(!configuration.contains("private-value"));
        assert!(!state.exists());
    }
}
