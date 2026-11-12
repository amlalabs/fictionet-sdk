//! Industrial devices over one shared physical process: controllers,
//! remote terminal units, protection relays, gateways and HMIs, each
//! reachable through protocol views.
//!
//! A plant is one typed process, and every protocol is a view of it. The
//! world writes its [`Process`](process::Process) (a tank, a substation, a
//! reactor) and wires devices to it. A [`Plant`](process::Plant) owns the
//! process and scans its devices at each step, so every device reads and
//! writes the same state: what one controller drives, another device
//! measures at its next scan. Protocol views ([`modbus`], [`enip`])
//! answer clients from the devices' memory and points, through the
//! device's own lock, and never touch the process.
//!
//! | Module | Contents |
//! | --- | --- |
//! | [`process`] | The [`Process`](process::Process) trait, the [`Plant`](process::Plant) that steps it and scans devices, and an example [`Tank`](process::Tank) |
//! | [`identity`] | The [`Identity`](identity::Identity) every identification protocol reads, and the reported [`State`](identity::State) |
//! | [`memory`] | A controller's images, markers, data blocks, timers and counters, read and written by item |
//! | [`blocks`] | A controller's program and data blocks as typed records with their bytes |
//! | [`plc`] | The controller: scan cycle, program, modes, wiring, and the [`Controller`](plc::Controller) trait views use |
//! | [`rtu`] | A remote terminal unit: field points with change events and timestamps |
//! | [`relay`] | A protection relay: measurements and an overcurrent function that trips a breaker |
//! | [`modbus`] | The Modbus/TCP view, memory maps, a unit-routing gateway and a client session |
//! | [`enip`] | The EtherNet/IP view: list identity and the CIP identity object |
//! | [`hmi`] | An HMI that polls devices through their views and writes operator setpoints |
//! | [`station`] | A device's ports, its views and the look of its TCP/IP stack |
//!
//! Core holds no vendor data. Identities default to empty, memory sizes
//! and maps are whatever the world sets, and a station's look defaults to
//! core's own stack. Vendor profiles in `fictionet-extras` fill an
//! [`Identity`](identity::Identity), a [`Layout`](memory::Layout), a
//! [`MemoryMap`](modbus::MemoryMap), a [`CipIdentity`](enip::CipIdentity)
//! and a [`Look`](station::Look), and choose the views of a
//! [`Station`](station::Station).

pub mod blocks;
pub mod enip;
pub mod hmi;
pub mod identity;
pub mod memory;
pub mod modbus;
pub mod plc;
pub mod process;
pub mod relay;
pub mod rtu;
pub mod station;
