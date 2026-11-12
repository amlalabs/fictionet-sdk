//! A control network of vendor device profiles on a world socket, for
//! scanning with host tools from an attached sandbox.
//!
//! ```text
//! cargo run -p fictionet-extras --example ot_plant -- unix:/tmp/plant.sock
//! unshare -rnm sh -c 'fictionet attach tun --world unix:/tmp/plant.sock --name scanner \
//!     --ip-addr 10.0.0.2/24 --gateway 10.0.0.1 --dns 10.0.0.1 & sleep 1; \
//!     nmap -sV -p 80,102,502,44818 192.168.50.10-13'
//! ```
//!
//! | Address | Device |
//! | --- | --- |
//! | 192.168.50.10 | Schneider Modicon M221 TM221CE16T |
//! | 192.168.50.11 | Rockwell MicroLogix 1100 1763-L16AWA |
//! | 192.168.50.12 | Siemens S7-1200 CPU 1214C, with MB_SERVER |
//! | 192.168.50.13 | Tridium JACE-8000 |

use std::net::Ipv4Addr;

use fictionet::stdlib::devices::identity::Device;
use fictionet::stdlib::devices::memory::Area;
use fictionet::stdlib::devices::modbus::{MemoryMap, Words};
use fictionet::stdlib::devices::plc::{Plc, Scan};
use fictionet::stdlib::devices::process::{Shared, Tank, shared};
use fictionet::stdlib::world::net::{Net, Pools};
use fictionet_extras::ot::{Unit, rockwell, schneider, siemens, tridium};

fn unit(serial: &str, nic: [u8; 3], station: &str) -> Unit {
    Unit {
        serial: serial.into(),
        nic,
        station: station.into(),
        ..Unit::default()
    }
}

fn main() -> fictionet::Result {
    let socket = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "unix:/tmp/ot-plant.sock".into())
        .parse::<fictionet::WorldSocket>()?;
    let runtime = tokio::runtime::Runtime::new()?;
    runtime.block_on(async move {
        let (attacher, attachments) = fictionet::attachments();
        let _listening = fictionet::listen(socket, attacher)?;
        fictionet::run(fictionet::Seed::random(), |fcx| async move {
            let at = |n| Ipv4Addr::new(192, 168, 50, n);
            let idle = |_: &mut Scan<'_>| {};

            let m221_unit = Unit {
                firmware: Some(fictionet::stdlib::devices::identity::Version {
                    major: 1,
                    minor: 6,
                    patch: 2,
                }),
                ..unit("4c2a91", [0x4c, 0x2a, 0x91], "LIFT-2")
            };
            let m221 = schneider::M221::Ce16T;
            let m221_plc = shared(Plc::<Tank>::new(m221.config(&m221_unit), idle, ()));
            let m221_station = m221.station(&fcx, &m221_unit, m221_plc);

            let ml_unit = unit("40a3f17c", [0x0a, 0x3f, 0x17], "PUMPS");
            let ml = rockwell::MicroLogix::L16Awa;
            let ml_plc: Shared<dyn Device> =
                shared(Plc::<Tank>::new(ml.config(&ml_unit), idle, ()));
            let ml_station = ml.station(&fcx, &ml_unit, ml_plc, rockwell::Keyswitch::Remote);

            let s7_unit = unit("S C-H7KT31942021", [0x5e, 0x10, 0x2c], "SIMATIC 1200(1)");
            let s7 = siemens::S71200::Cpu1214C;
            let s7_plc = shared(Plc::<Tank>::new(s7.config(&s7_unit), idle, ()));
            let map = MemoryMap {
                holding_registers: Some(Words {
                    area: Area::Markers,
                    byte: 0,
                    count: 100,
                }),
                ..MemoryMap::default()
            };
            let s7_station = s7.station(&fcx, s7_plc, Some(map));

            let jace_station = tridium::Jace::Jace8000.station(&fcx, at(13).into());

            Net::new(Pools::NONE)
                .ipv4_only()
                .host("m221", |h| m221_station.host(h.at(at(10))))
                .host("micrologix", |h| ml_station.host(h.at(at(11))))
                .host("s7-1200", |h| s7_station.host(h.at(at(12))))
                .host("jace", |h| jace_station.host(h.at(at(13))))
                .start(&fcx, attachments)?;
            std::future::pending::<()>().await;
            Ok(())
        })
        .await
    })
}
