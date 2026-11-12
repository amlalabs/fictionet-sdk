mod clients;
mod raw;

use honeypot_probe::{Mode, Options, Outcome, PortZero, Report, Result};

fn main() -> Result {
    let options = Options::parse(std::env::args().skip(1))?;
    let raw = raw::Raw::open(
        &options.interface,
        options.raw_address,
        options.address,
        options.peer_mac,
    );
    if options.mode != Mode::Clients {
        return raw?.traffic(options.mode == Mode::Silent);
    }
    let directory = std::env::current_dir()?;
    let client = clients::Client {
        address: options.address,
        directory,
    };
    let mut sent = Vec::new();
    let report = Report {
        address: options.address,
        raw_address: options.raw_address,
        peer_mac: raw.as_ref().ok().map(|r| r.path.peer),
        mptcp: Outcome::from_result(client.mptcp()),
        ssh: Outcome::from_result(client.ssh()),
        private_hosts: Outcome::from_result(client.private_hosts()),
        gates: Outcome::from_result(client.trap_reviews()),
        fleet: Outcome::from_result(client.fleet()),
        port_zero: PortZero {
            outcome: Outcome::from_result(raw.and_then(|r| r.port_zero(&mut sent))),
            sent,
        },
    };
    println!("{}", serde_json::to_string(&report)?);
    Ok(())
}
