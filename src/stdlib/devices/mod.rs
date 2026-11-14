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
//! # A small plant
//!
//! One [`Tank`](process::Tank), filled through a valve and emptied by a
//! pump. `plc1` holds the level between two setpoints with the valve;
//! `plc2` runs the pump. An RTU samples the level, and a relay protects
//! the pump's feeder. Both sit behind a Modbus/TCP gateway as serial units
//! 1 and 2. The HMI polls all of them over the control network and raises
//! `plc1`'s low setpoint, which `plc1`'s program then acts on.
//!
//! ```
//! use std::net::{Ipv4Addr, SocketAddr};
//! use std::sync::Arc;
//! use std::time::Duration;
//! use fictionet::stdlib::devices::{
//!     enip::{CipIdentity, EnipView},
//!     hmi::{self, Hmi, Point, Tag, Value},
//!     memory::{AccessError, Area, Image, Layout},
//!     modbus::{Encoding, Gateway, Mapped, MemoryMap, ModbusView, Words},
//!     plc::{self, Controller, Io, Plc, Scan},
//!     process::{Clock, Plant, Tank, shared},
//!     relay::{self, Curve, Feeder, Measurements, Overcurrent, Relay},
//!     rtu::{self, Analog, Field, Rtu},
//!     station::Station,
//! };
//! use fictionet::stdlib::world::net::{Host, Net, Pools};
//! use fictionet::time::ms;
//!
//! // plc1 reads the level in millimetres into IW0 and drives the valve
//! // from Q0.0. plc2 reads the same level and drives the pump from Q0.0.
//! struct Valve;
//! impl Io<Tank> for Valve {
//!     fn read(&mut self, tank: &Tank, i: &mut Image) -> Result<(), AccessError> {
//!         i.set_word(0, (tank.level * 1000.0) as u16)
//!     }
//!     fn write(&mut self, q: &Image, tank: &mut Tank) -> Result<(), AccessError> {
//!         tank.valve = if q.bit(0, 0)? { 1.0 } else { 0.0 };
//!         Ok(())
//!     }
//! }
//! struct Pump;
//! impl Io<Tank> for Pump {
//!     fn read(&mut self, tank: &Tank, i: &mut Image) -> Result<(), AccessError> {
//!         i.set_word(0, (tank.level * 1000.0) as u16)
//!     }
//!     fn write(&mut self, q: &Image, tank: &mut Tank) -> Result<(), AccessError> {
//!         tank.pump = q.bit(0, 0)?;
//!         Ok(())
//!     }
//! }
//! // Open the valve below MW0, shut it above MW2 (millimetres).
//! fn fill(scan: &mut Scan<'_>) {
//!     let level = scan.word(Area::Inputs, 0);
//!     if level < scan.word(Area::Markers, 0) {
//!         scan.set_bit(Area::Outputs, 0, 0, true);
//!     } else if level > scan.word(Area::Markers, 2) {
//!         scan.set_bit(Area::Outputs, 0, 0, false);
//!     }
//! }
//! // Run the pump while there is water above 200 mm.
//! fn drain(scan: &mut Scan<'_>) {
//!     let level = scan.word(Area::Inputs, 0);
//!     scan.set_bit(Area::Outputs, 0, 0, level > 200);
//! }
//! struct Level;
//! impl Field<Tank> for Level {
//!     fn sample(&mut self, tank: &Tank, inputs: &mut rtu::Inputs) {
//!         inputs.analog[0] = tank.level;
//!         inputs.binary[0] = tank.running();
//!     }
//!     fn drive(&mut self, _: &rtu::Outputs, _: &mut Tank) {}
//! }
//! struct PumpFeeder;
//! impl Feeder<Tank> for PumpFeeder {
//!     fn measure(&mut self, tank: &Tank) -> Measurements {
//!         let i = tank.motor_current();
//!         Measurements { currents: [i; 3], voltage: 400.0, frequency: 50.0 }
//!     }
//!     fn closed(&mut self, tank: &Tank) -> bool { tank.breaker }
//!     fn operate(&mut self, close: bool, tank: &mut Tank) { tank.breaker = close; }
//! }
//!
//! # fictionet::block_on(fictionet::lab(fictionet::Seed::from_u64(1), |fcx| async move {
//! let layout = Layout { inputs: 2, outputs: 1, markers: 4, ..Layout::default() };
//! let config = plc::Config { layout: layout.clone(), cycle: ms(20), ..plc::Config::default() };
//! let plc1 = shared(Plc::new(config.clone(), fill, Valve));
//! let plc2 = shared(Plc::new(config, drain, Pump));
//! let level = shared(Rtu::new(
//!     rtu::Config {
//!         binary_inputs: 1,
//!         analog_inputs: vec![Analog { deadband: 0.01, encoding: Encoding::Unsigned { scale: 1000.0 } }],
//!         ..rtu::Config::default()
//!     },
//!     Level,
//! ));
//! let protection = shared(Relay::new(
//!     relay::Config {
//!         identity: Default::default(),
//!         overcurrent: Overcurrent { pickup: 15.0, curve: Curve::VeryInverse { multiplier: 0.1 }, instantaneous: None },
//!         period: ms(10),
//!         registers: relay::Registers::default(),
//!     },
//!     PumpFeeder,
//! ));
//! let plant = shared(
//!     Plant::new(Tank::default(), ms(10))
//!         .device(plc1.clone())
//!         .device(plc2.clone())
//!         .device(level.clone())
//!         .device(protection.clone()),
//! );
//! // The plant's clock runs in a task until the lab is cancelled.
//! let clock = Clock::new(plant.clone(), ms(10));
//! fcx.spawn(move |fcx| async move {
//!     let _ = fcx.race(None, fcx.run(clock)).await;
//!     Ok(())
//! });
//!
//! // Modbus holding registers 0 and 1 are MW0 and MW2; input register 0 is IW0.
//! let map = MemoryMap {
//!     holding_registers: Some(Words { area: Area::Markers, byte: 0, count: 2 }),
//!     input_registers: Some(Words { area: Area::Inputs, byte: 0, count: 1 }),
//!     ..MemoryMap::default()
//! };
//! let gateway = Gateway::new().unit(1, level.clone()).unit(2, protection.clone());
//! let at = |n| Ipv4Addr::new(192, 168, 10, n);
//! let modbus = |n| SocketAddr::new(at(n).into(), 502);
//! let mut console = Hmi::new(ms(200), ms(500));
//! let shown_level = console.tag(Tag {
//!     label: "Tank level".into(),
//!     device: modbus(30),
//!     unit: 1,
//!     point: Point::InputRegister { address: 0, encoding: Encoding::Unsigned { scale: 1000.0 } },
//! });
//! let low = console.tag(Tag {
//!     label: "Fill below".into(),
//!     device: modbus(11),
//!     unit: 1,
//!     point: Point::HoldingRegister { address: 0, encoding: Encoding::Unsigned { scale: 1000.0 } },
//! });
//! let pump_current = console.tag(Tag {
//!     label: "Pump current".into(),
//!     device: modbus(30),
//!     unit: 2,
//!     point: Point::InputRegister { address: 0, encoding: Encoding::Unsigned { scale: 10.0 } },
//! });
//! let console = shared(console);
//!
//! let (_attacher, attachments) = fictionet::attachments();
//! Net::new(Pools::NONE)
//!     .ipv4_only()
//!     .host("plc1", |h| {
//!         Station::new()
//!             .view(ModbusView::new(Arc::new(Mapped::new(plc1.clone(), map))))
//!             .view(EnipView::new(plc1.clone(), CipIdentity::default()))
//!             .host(h.at(at(11)))
//!     })
//!     .host("plc2", |h| {
//!         Station::new()
//!             .view(ModbusView::new(Arc::new(Mapped::new(plc2.clone(), map))))
//!             .host(h.at(at(12)))
//!     })
//!     .host("gw1", |h| Station::new().view(ModbusView::new(Arc::new(gateway))).host(h.at(at(30))))
//!     .host("hmi1", |h| h.at(at(50)).program(hmi::program(console.clone())))
//!     .start(&fcx, attachments)?;
//!
//! fcx.sleep(Duration::from_secs(2)).await?;
//! // The operator raises the fill setpoint to 1.5 m.
//! console.lock().write(low, Value::Number(1.5)).unwrap();
//! fcx.sleep(Duration::from_secs(60)).await?;
//!
//! let console = console.lock();
//! assert_eq!(console.reading(low).unwrap().value, Value::Number(1.5));
//! assert_eq!(plc1.lock().memory().area(Area::Markers).unwrap().word(0), Ok(1500));
//! // The HMI shows the level the RTU sampled and the current the relay measured.
//! let Value::Number(shown) = console.reading(shown_level).unwrap().value else { unreachable!() };
//! assert!((shown - plant.lock().process().level).abs() < 0.05);
//! let Value::Number(current) = console.reading(pump_current).unwrap().value else { unreachable!() };
//! assert!((current - protection.lock().measurements().currents[0]).abs() < 0.1);
//! # fcx.cancel();
//! # Ok(()) }))?;
//! # Ok::<(), fictionet::Error>(())
//! ```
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
