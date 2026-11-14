//! Industrial devices over one process: the scan cycle, modes, shared
//! process state, protection, RTU events, the Modbus tables and gateway,
//! and the Modbus/TCP, EtherNet/IP and HMI paths through a running world.

use std::future::Future;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::Arc;
use std::time::Duration;

use fictionet::Cx;
use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::devices::blocks::{Block, BlockHeader, BlockId, BlockKind, Language};
use fictionet::stdlib::devices::enip::{CipIdentity, EnipView};
use fictionet::stdlib::devices::hmi::{self, Hmi, Point, Tag, Value as HmiValue};
use fictionet::stdlib::devices::identity::{Device, Identity, State, Version};
use fictionet::stdlib::devices::memory::{AccessError, Area, Image, Item, Layout, Size, TimerKind};
use fictionet::stdlib::devices::modbus::{
    self as views, Answer, Bits, Encoding, Gateway, Mapped, MemoryMap, ModbusView, Words,
};
use fictionet::stdlib::devices::plc::{
    self, Config, Controller, Event, Io, Mode, Origin, Plc, Scan,
};
use fictionet::stdlib::devices::process::{Clock, Plant, Process, Shared, Tank, shared};
use fictionet::stdlib::devices::relay::{
    self, Command, Curve, Feeder, Measurements, Overcurrent, Relay,
};
use fictionet::stdlib::devices::rtu::{self, Analog, Field, PointId, PointKind, Rtu};
use fictionet::stdlib::devices::station::Station;
use fictionet::stdlib::network::tcp::TcpConnection;
use fictionet::stdlib::network::{ConnectionExt, route::Prefix};
use fictionet::stdlib::protocols::enip::{
    self, Command as EnipCommand, Cpf, CpfItem, MessageRequest, MessageResponse, Packet,
    RegisterSession, SendData, item,
};
use fictionet::stdlib::protocols::modbus::{
    Category, Exception, Frame, Identification, ObjectId, ReadDeviceId, Request, Response,
};
use fictionet::stdlib::world::net::{Endpoints, Host, Net, Pools};
use fictionet::time::{Instant, ms};
use fictionet_test_support::timeout;
use fictionet_test_support::world::world;
use tokio::sync::mpsc;

fn at(millis: u64) -> Instant {
    Instant::from_since_start(ms(millis))
}

// ---------------------------------------------------------------------------
// A bench process for the scan cycle

/// One input switch and one output lamp, with every value the lamp was
/// driven to.
#[derive(Default)]
struct Bench {
    switch: bool,
    lamp: bool,
    driven: Vec<bool>,
}

impl Process for Bench {
    fn step(&mut self, _: Duration) {}
}

/// The switch on I0.0; Q0.0 drives the lamp. Each read and write is
/// logged with the program's own entries.
struct BenchIo {
    log: Shared<Vec<&'static str>>,
}

impl Io<Bench> for BenchIo {
    fn read(&mut self, process: &Bench, inputs: &mut Image) -> Result<(), AccessError> {
        self.log.lock().push("read");
        inputs.set_bit(0, 0, process.switch)
    }

    fn write(&mut self, outputs: &Image, process: &mut Bench) -> Result<(), AccessError> {
        self.log.lock().push("write");
        process.lamp = outputs.bit(0, 0)?;
        process.driven.push(process.lamp);
        Ok(())
    }
}

fn bench_layout() -> Layout {
    Layout {
        inputs: 4,
        outputs: 4,
        markers: 16,
        timers: 2,
        counters: 2,
        data_blocks: vec![(1, 8)],
    }
}

/// A controller whose program counts its scans in MW0, copies the switch
/// to M2.0 and drives the lamp from the switch, after first switching the
/// lamp on and off again in the same scan.
fn bench_plc(log: Shared<Vec<&'static str>>) -> Shared<Plc<Bench>> {
    let program_log = log.clone();
    let program = move |scan: &mut Scan<'_>| {
        program_log.lock().push("cycle");
        let scans = scan.word(Area::Markers, 0);
        scan.set_word(Area::Markers, 0, scans.wrapping_add(1));
        let switch = scan.bit(Area::Inputs, 0, 0);
        scan.set_bit(Area::Markers, 2, 0, switch);
        scan.set_bit(Area::Outputs, 0, 0, true);
        scan.set_bit(Area::Outputs, 0, 0, false);
        scan.set_bit(Area::Outputs, 0, 0, switch);
    };
    let config = Config {
        layout: bench_layout(),
        cycle: ms(10),
        ..Config::default()
    };
    shared(Plc::new(config, program, BenchIo { log }))
}

#[test]
fn an_input_change_reaches_the_program_only_at_the_next_scan() {
    let log = shared(Vec::new());
    let plc = bench_plc(log.clone());
    let mut plant = Plant::new(Bench::default(), ms(10)).device(plc.clone());
    // The startup scan, then one cycle with the switch off.
    plant.advance(at(20));
    assert_eq!(plc.lock().mode(), Mode::Run);
    plant.process_mut().switch = true;
    // Between scans the program has not seen the change.
    assert!(
        !plc.lock()
            .memory()
            .area(Area::Markers)
            .unwrap()
            .bit(2, 0)
            .unwrap()
    );
    assert!(!plant.process().lamp);
    plant.advance(at(30));
    assert!(
        plc.lock()
            .memory()
            .area(Area::Markers)
            .unwrap()
            .bit(2, 0)
            .unwrap()
    );
    assert!(plant.process().lamp);
}

#[test]
fn outputs_reach_the_process_only_at_the_end_of_the_scan() {
    let log = shared(Vec::new());
    let plc = bench_plc(log.clone());
    let mut plant = Plant::new(Bench::default(), ms(10)).device(plc.clone());
    plant.advance(at(10));
    log.lock().clear();
    plant.advance(at(60));
    // Each scan reads, runs the program, then writes, in that order.
    let log = log.lock().clone();
    assert_eq!(log.len() % 3, 0);
    for scan in log.chunks(3) {
        assert_eq!(scan, ["read", "cycle", "write"]);
    }
    // The program switches the lamp on and off inside every scan, and the
    // process never sees it on.
    assert!(!plant.process().driven.is_empty());
    assert!(plant.process().driven.iter().all(|&on| !on));
}

#[test]
fn stop_mode_freezes_outputs_and_the_program() {
    let plc = bench_plc(shared(Vec::new()));
    let mut plant = Plant::new(Bench::default(), ms(10)).device(plc.clone());
    plant.process_mut().switch = true;
    plant.advance(at(30));
    assert!(plant.process().lamp);
    plc.lock().set_mode(Mode::Stop, Origin::World);
    assert_eq!(plc.lock().state(), State::Stopped);
    let scans = plc
        .lock()
        .memory()
        .area(Area::Markers)
        .unwrap()
        .word(0)
        .unwrap();
    let driven = plant.process().driven.len();
    plant.process_mut().switch = false;
    plant.advance(at(100));
    // The lamp holds, nothing is driven and the program does not run.
    assert!(plant.process().lamp);
    assert_eq!(plant.process().driven.len(), driven);
    assert_eq!(
        plc.lock()
            .memory()
            .area(Area::Markers)
            .unwrap()
            .word(0)
            .unwrap(),
        scans
    );
    // Running again passes through startup, then follows the switch.
    plc.lock().set_mode(Mode::Run, Origin::Protocol);
    assert_eq!(plc.lock().mode(), Mode::Startup);
    plant.advance(at(120));
    assert_eq!(plc.lock().mode(), Mode::Run);
    assert!(!plant.process().lamp);
    let events = plc.lock().take_events();
    assert!(events.contains(&Event::Mode {
        from: Mode::Run,
        to: Mode::Stop,
        origin: Origin::World
    }));
    assert!(events.contains(&Event::Mode {
        from: Mode::Stop,
        to: Mode::Startup,
        origin: Origin::Protocol
    }));
}

#[test]
fn a_program_that_addresses_missing_memory_faults_and_stops() {
    let program = |scan: &mut Scan<'_>| {
        scan.set_bit(Area::Outputs, 0, 0, true);
        // Past the end of the markers.
        scan.word(Area::Markers, 1000);
    };
    let config = Config {
        layout: bench_layout(),
        ..Config::default()
    };
    let log = shared(Vec::new());
    let plc = shared(Plc::new(config, program, BenchIo { log }));
    let mut plant = Plant::new(Bench::default(), ms(10)).device(plc.clone());
    plant.advance(at(50));
    assert_eq!(plc.lock().mode(), Mode::Stop);
    assert_eq!(plc.lock().state(), State::Faulted);
    assert!(
        plc.lock()
            .take_events()
            .contains(&Event::Fault(AccessError::OutOfRange))
    );
    // The faulting scan wrote nothing.
    assert!(plant.process().driven.is_empty());
}

#[test]
fn the_program_stops_the_controller_after_writing_its_outputs() {
    let program = |scan: &mut Scan<'_>| {
        scan.set_bit(Area::Outputs, 0, 0, true);
        scan.stop();
    };
    let config = Config {
        layout: bench_layout(),
        ..Config::default()
    };
    let log = shared(Vec::new());
    let plc = shared(Plc::new(config, program, BenchIo { log }));
    let mut plant = Plant::new(Bench::default(), ms(10)).device(plc.clone());
    plant.advance(at(50));
    assert_eq!(plc.lock().mode(), Mode::Stop);
    assert_eq!(plant.process().driven, [true]);
}

#[test]
fn timers_follow_iec_61131_behavior() {
    let mut timer = plc_timer();
    let preset = ms(100);
    // On delay: off until the input has been on for the preset.
    assert!(!timer.update(TimerKind::OnDelay, true, preset, at(0)));
    assert!(!timer.update(TimerKind::OnDelay, true, preset, at(99)));
    assert!(timer.update(TimerKind::OnDelay, true, preset, at(100)));
    assert!(!timer.update(TimerKind::OnDelay, false, preset, at(110)));
    // Off delay: on with the input, off once it has been off the preset.
    let mut timer = plc_timer();
    assert!(timer.update(TimerKind::OffDelay, true, preset, at(0)));
    assert!(timer.update(TimerKind::OffDelay, false, preset, at(10)));
    assert!(timer.update(TimerKind::OffDelay, false, preset, at(109)));
    assert!(!timer.update(TimerKind::OffDelay, false, preset, at(110)));
    // Pulse: a rising input starts a pulse of the preset, whatever the
    // input does meanwhile.
    let mut timer = plc_timer();
    assert!(timer.update(TimerKind::Pulse, true, preset, at(0)));
    assert!(timer.update(TimerKind::Pulse, false, preset, at(50)));
    assert!(!timer.update(TimerKind::Pulse, false, preset, at(100)));
    assert!(timer.update(TimerKind::Pulse, true, preset, at(120)));
}

fn plc_timer() -> fictionet::stdlib::devices::memory::Timer {
    fictionet::stdlib::devices::memory::Timer::default()
}

#[test]
fn memory_items_read_and_write_bits_bytes_and_words() {
    let plc = bench_plc(shared(Vec::new()));
    let mut plc = plc.lock();
    let memory = plc.memory_mut();
    let word = Item {
        area: Area::DataBlock(1),
        byte: 2,
        bit: 0,
        size: Size::Word,
        count: 2,
    };
    memory.write(&word, &[1, 2, 3, 4]).unwrap();
    assert_eq!(memory.read(&word).unwrap(), [1, 2, 3, 4]);
    // Bits span bytes, one byte per bit.
    let bits = Item {
        area: Area::Markers,
        byte: 0,
        bit: 6,
        size: Size::Bit,
        count: 4,
    };
    memory.write(&bits, &[1, 0, 1, 1]).unwrap();
    assert_eq!(memory.read(&bits).unwrap(), [1, 0, 1, 1]);
    let image = memory.area(Area::Markers).unwrap();
    assert!(image.bit(0, 6).unwrap() && !image.bit(0, 7).unwrap());
    assert!(image.bit(1, 0).unwrap() && image.bit(1, 1).unwrap());
    // Each item fails on its own terms.
    let past = Item { byte: 7, ..word };
    assert_eq!(memory.read(&past), Err(AccessError::OutOfRange));
    let missing = Item {
        area: Area::DataBlock(9),
        ..word
    };
    assert_eq!(memory.read(&missing), Err(AccessError::NoArea));
    assert_eq!(memory.write(&word, &[1]), Err(AccessError::DataLength));
    let bad_bit = Item { bit: 8, ..bits };
    assert_eq!(memory.read(&bad_bit), Err(AccessError::InvalidBit));
}

#[test]
fn blocks_list_upload_download_and_delete() {
    let code = Block {
        id: BlockId {
            kind: BlockKind::Organization,
            number: 1,
        },
        header: BlockHeader {
            language: Language::Ladder,
            name: "MAIN".into(),
            ..BlockHeader::default()
        },
        body: vec![0x70, 0x0b, 0x00, 0x02],
    };
    let config = Config {
        layout: bench_layout(),
        blocks: vec![code.clone()],
        ..Config::default()
    };
    let plc: Shared<Plc<Bench>> = shared(Plc::new(config, |_: &mut Scan<'_>| {}, ()));
    let mut plc = plc.lock();
    let ids: Vec<BlockId> = plc.blocks().iter().map(|b| b.id).collect();
    let db1 = BlockId {
        kind: BlockKind::Data,
        number: 1,
    };
    assert!(ids.contains(&code.id) && ids.contains(&db1));
    assert_eq!(plc.upload(code.id).unwrap(), code);
    // A data block uploads its live values.
    plc.memory_mut()
        .area_mut(Area::DataBlock(1))
        .unwrap()
        .set_word(0, 0xbeef)
        .unwrap();
    let uploaded = plc.upload(db1).unwrap();
    assert_eq!(&uploaded.body[..2], 0xbeefu16.to_be_bytes());
    assert_eq!(plc.block_info(db1).unwrap().len, uploaded.body.len());
    // Downloading a data block replaces its memory, with its new size.
    let new_db = Block {
        id: BlockId {
            kind: BlockKind::Data,
            number: 5,
        },
        header: BlockHeader::default(),
        body: vec![9; 32],
    };
    plc.download(new_db.clone(), Origin::Protocol);
    assert_eq!(
        plc.memory().area(Area::DataBlock(5)).unwrap().bytes(),
        new_db.body
    );
    assert!(plc.delete(new_db.id, Origin::Protocol));
    assert!(plc.memory().area(Area::DataBlock(5)).is_none());
    assert!(plc.upload(new_db.id).is_none());
    let events = plc.take_events();
    assert!(events.contains(&Event::Downloaded {
        id: new_db.id,
        origin: Origin::Protocol
    }));
    assert!(events.contains(&Event::Deleted {
        id: new_db.id,
        origin: Origin::Protocol
    }));
}

// ---------------------------------------------------------------------------
// The tank, shared by a controller, an RTU and a relay

/// I0.0 high switch, IW2 level in millimetres; Q0.0 opens the inflow
/// valve, Q0.1 runs the pump.
struct TankIo;

impl Io<Tank> for TankIo {
    fn read(&mut self, tank: &Tank, inputs: &mut Image) -> Result<(), AccessError> {
        inputs.set_bit(0, 0, tank.high())?;
        inputs.set_word(2, (tank.level * 1000.0).round() as u16)
    }

    fn write(&mut self, outputs: &Image, tank: &mut Tank) -> Result<(), AccessError> {
        tank.valve = if outputs.bit(0, 0)? { 1.0 } else { 0.0 };
        tank.pump = outputs.bit(0, 1)?;
        Ok(())
    }
}

/// Runs the pump, keeps the level between the setpoints in MW10 and MW12
/// (millimetres) with the inflow valve, and copies the level to MW14.
fn level_control(scan: &mut Scan<'_>) {
    scan.set_bit(Area::Outputs, 0, 1, true);
    let level = scan.word(Area::Inputs, 2);
    let (low, high) = (scan.word(Area::Markers, 10), scan.word(Area::Markers, 12));
    let open = scan.bit(Area::Outputs, 0, 0);
    if level < low {
        scan.set_bit(Area::Outputs, 0, 0, true);
    } else if level > high || !open {
        scan.set_bit(Area::Outputs, 0, 0, false);
    }
    scan.set_word(Area::Markers, 14, level);
}

fn tank_layout() -> Layout {
    Layout {
        inputs: 8,
        outputs: 8,
        markers: 32,
        ..Layout::default()
    }
}

fn tank_plc(low_mm: u16, high_mm: u16) -> Shared<Plc<Tank>> {
    struct Startup {
        low: u16,
        high: u16,
    }
    impl plc::Program for Startup {
        fn startup(&mut self, scan: &mut Scan<'_>) {
            scan.set_word(Area::Markers, 10, self.low);
            scan.set_word(Area::Markers, 12, self.high);
        }
        fn cycle(&mut self, scan: &mut Scan<'_>) {
            level_control(scan);
        }
    }
    let config = Config {
        identity: Identity {
            vendor: "Example Controls".into(),
            product: "EC-100 Tank Controller".into(),
            order_number: "EC-100-1".into(),
            firmware: Version {
                major: 2,
                minor: 4,
                patch: 0,
            },
            modbus: Some(
                Identification::new("Example Controls", "EC-100-1", "V2.04")
                    .and_then(|id| id.product_name("EC-100 Tank Controller"))
                    .unwrap(),
            ),
            ..Identity::default()
        },
        layout: tank_layout(),
        cycle: ms(50),
        ..Config::default()
    };
    shared(Plc::new(
        config,
        Startup {
            low: low_mm,
            high: high_mm,
        },
        TankIo,
    ))
}

/// The tank's map: coils on the outputs, discrete inputs on the inputs,
/// input registers on the input words, holding registers on the markers.
fn tank_map() -> MemoryMap {
    MemoryMap {
        coils: Some(Bits {
            area: Area::Outputs,
            byte: 0,
            bit: 0,
            count: 16,
        }),
        discrete_inputs: Some(Bits {
            area: Area::Inputs,
            byte: 0,
            bit: 0,
            count: 16,
        }),
        input_registers: Some(Words {
            area: Area::Inputs,
            byte: 0,
            count: 4,
        }),
        holding_registers: Some(Words {
            area: Area::Markers,
            byte: 0,
            count: 16,
        }),
    }
}

/// Binary 0: valve open; binary 1: pump running; analog 0: level in metres.
struct TankField;

impl Field<Tank> for TankField {
    fn sample(&mut self, tank: &Tank, inputs: &mut rtu::Inputs) {
        inputs.binary[0] = tank.valve > 0.0;
        inputs.binary[1] = tank.running();
        inputs.analog[0] = tank.level;
    }

    fn drive(&mut self, outputs: &rtu::Outputs, tank: &mut Tank) {
        if outputs.binary[0] {
            tank.pump = true;
        }
    }
}

fn tank_rtu(period: Duration, deadband: f64, events: usize) -> Shared<Rtu<Tank>> {
    let config = rtu::Config {
        binary_inputs: 2,
        analog_inputs: vec![Analog {
            deadband,
            encoding: Encoding::Unsigned { scale: 1000.0 },
        }],
        binary_outputs: 1,
        period,
        events,
        ..rtu::Config::default()
    };
    shared(Rtu::new(config, TankField))
}

const LEVEL: PointId = PointId {
    kind: PointKind::AnalogInput,
    index: 0,
};
const VALVE: PointId = PointId {
    kind: PointKind::BinaryInput,
    index: 0,
};

fn analog(rtu: &Rtu<Tank>, id: PointId) -> f64 {
    match rtu.point(id).unwrap().value {
        rtu::Value::Analog(v) => v,
        other => panic!("not analog: {other:?}"),
    }
}

#[test]
fn two_devices_on_one_process_see_the_same_state() {
    let plc = tank_plc(800, 1200);
    let rtu = tank_rtu(ms(50), 0.0, 1000);
    let mut plant = Plant::new(Tank::default(), ms(50))
        .device(plc.clone())
        .device(rtu.clone());
    let mut valve_changes = 0;
    let mut valve = false;
    for step in 1..=2000u64 {
        // What both devices will sample at this step.
        let level = plant.process().level;
        plant.advance(at(50 * step));
        let plc_level = plc.lock().memory().inputs().word(2).unwrap();
        let rtu = rtu.lock();
        assert_eq!(plc_level, (level * 1000.0).round() as u16);
        assert_eq!(analog(&rtu, LEVEL), level);
        // The RTU, scanned after the controller in the same step, sees the
        // valve as the controller just drove it.
        let driven = plant.process().valve > 0.0;
        assert_eq!(rtu.point(VALVE).unwrap().value, rtu::Value::Binary(driven));
        if driven != valve {
            valve_changes += 1;
            valve = driven;
        }
    }
    assert!(valve_changes > 0);
    // The controller keeps the level in its band once it has reached it.
    let level = plant.process().level;
    assert!((0.75..=1.25).contains(&level), "level {level}");
}

#[test]
fn an_rtu_records_changes_past_the_deadband_with_the_sample_time() {
    let rtu = tank_rtu(ms(100), 0.05, 1000);
    let mut plant = Plant::new(Tank::default(), ms(100)).device(rtu.clone());
    plant.advance(at(100));
    // The first sample makes every point good and records it.
    let first: Vec<_> = rtu.lock().changes_after(0).copied().collect();
    assert_eq!(first.len(), 3);
    assert!(first.iter().all(|c| c.at == at(0)));
    let last = first.last().unwrap().sequence;
    // A move inside the deadband records nothing.
    plant.process_mut().level += 0.04;
    plant.advance(at(200));
    assert_eq!(rtu.lock().changes_after(last).count(), 0);
    // A move past it records one change, stamped with the sample's time.
    plant.process_mut().level += 0.04;
    plant.process_mut().valve = 1.0;
    plant.advance(at(300));
    let rtu = rtu.lock();
    let changes: Vec<_> = rtu.changes_after(last).copied().collect();
    assert_eq!(changes.len(), 2);
    assert!(changes.iter().all(|c| c.at == at(200)));
    assert!(changes.iter().any(|c| c.point == LEVEL));
    assert!(
        changes
            .iter()
            .any(|c| c.point == VALVE && c.value == rtu::Value::Binary(true))
    );
    assert_eq!(rtu.point(LEVEL).unwrap().changed, Some(at(200)));
    let epoch = std::time::SystemTime::UNIX_EPOCH;
    assert_eq!(rtu.time_of(at(200)), epoch + ms(200));
}

#[test]
fn a_full_event_buffer_drops_the_oldest_change() {
    let rtu = tank_rtu(ms(10), 0.0, 4);
    let mut plant = Plant::new(Tank::default(), ms(10)).device(rtu.clone());
    for step in 1..=10u64 {
        plant.process_mut().level = step as f64 / 10.0;
        plant.advance(at(10 * step));
    }
    let rtu = rtu.lock();
    assert!(rtu.overflowed());
    let kept: Vec<u64> = rtu.changes_after(0).map(|c| c.sequence).collect();
    assert_eq!(kept.len(), 4);
    assert!(kept.windows(2).all(|w| w[1] == w[0] + 1));
    // The newest change is the last level.
    let newest = rtu.changes_after(0).last().unwrap();
    assert_eq!(newest.value, rtu::Value::Analog(1.0));
}

/// Three phases of the pump motor's current, a 400 V bus at 50 Hz, and the
/// tank's breaker.
struct PumpFeeder;

impl Feeder<Tank> for PumpFeeder {
    fn measure(&mut self, tank: &Tank) -> Measurements {
        let i = tank.motor_current();
        Measurements {
            currents: [i, i, i],
            voltage: 400.0,
            frequency: 50.0,
        }
    }

    fn closed(&mut self, tank: &Tank) -> bool {
        tank.breaker
    }

    fn operate(&mut self, close: bool, tank: &mut Tank) {
        tank.breaker = close;
    }
}

fn pump_relay(curve: Curve) -> Shared<Relay<Tank>> {
    let config = relay::Config {
        identity: Identity::default(),
        overcurrent: Overcurrent {
            pickup: 20.0,
            curve,
            instantaneous: None,
        },
        period: ms(10),
        registers: relay::Registers::default(),
    };
    shared(Relay::new(config, PumpFeeder))
}

#[test]
fn a_jammed_pump_trips_its_breaker_after_the_definite_time() {
    let relay = pump_relay(Curve::DefiniteTime(ms(500)));
    let tank = Tank {
        pump: true,
        ..Tank::default()
    };
    let mut plant = Plant::new(tank, ms(10)).device(relay.clone());
    // Running current stays below pickup.
    plant.advance(at(2000));
    assert!(plant.process().breaker && !relay.lock().tripped());
    plant.process_mut().jammed = true;
    let jammed_at = plant.now();
    let mut tripped_at = None;
    for step in 1..=200u64 {
        plant.advance(jammed_at + ms(10 * step));
        if !plant.process().breaker {
            tripped_at = Some(plant.now());
            break;
        }
        assert!(relay.lock().picked_up());
    }
    let tripped_at = tripped_at.expect("the relay tripped");
    let took = tripped_at.since_start() - jammed_at.since_start();
    assert!(took >= ms(500) && took <= ms(500) + ms(20), "took {took:?}");
    let mut relay = relay.lock();
    assert!(relay.tripped());
    assert_eq!(relay.trips(), 1);
    // Locked out: no close until a reset.
    assert_eq!(relay.command(Command::Close), Err(relay::Refused::Lockout));
    relay.command(Command::Reset).unwrap();
    relay.command(Command::Close).unwrap();
    drop(relay);
    plant.process_mut().jammed = false;
    plant.advance(plant.now() + ms(20));
    assert!(plant.process().breaker);
}

#[test]
fn inverse_curves_trip_sooner_at_higher_currents() {
    for curve in [
        Curve::StandardInverse { multiplier: 0.1 },
        Curve::VeryInverse { multiplier: 0.1 },
        Curve::ExtremelyInverse { multiplier: 0.1 },
    ] {
        let times: Vec<f64> = [1.5, 2.0, 5.0, 10.0, 20.0]
            .into_iter()
            .map(|m| curve.operate_time(m))
            .collect();
        assert!(times.iter().all(|&t| t > 0.0));
        assert!(
            times.windows(2).all(|w| w[1] < w[0]),
            "{curve:?}: {times:?}"
        );
    }
}

#[test]
fn an_instantaneous_element_trips_in_one_cycle() {
    let config = relay::Config {
        identity: Identity::default(),
        overcurrent: Overcurrent {
            pickup: 20.0,
            curve: Curve::DefiniteTime(Duration::from_secs(10)),
            instantaneous: Some(50.0),
        },
        period: ms(10),
        registers: relay::Registers::default(),
    };
    let relay = shared(Relay::new(config, PumpFeeder));
    let tank = Tank {
        pump: true,
        jammed: true,
        ..Tank::default()
    };
    let mut plant = Plant::new(tank, ms(10)).device(relay.clone());
    plant.advance(at(10));
    assert!(!plant.process().breaker);
    assert!(relay.lock().tripped());
}

// ---------------------------------------------------------------------------
// The Modbus tables, without a network

fn call(answer: &dyn Answer, unit: u8, request: Request) -> Response {
    let pdu = request.to_pdu().unwrap();
    let reply = answer.answer(unit, &pdu);
    let (function, response) = Response::parse(&reply).unwrap();
    assert_eq!(function & 0x7f, request.function());
    response
}

#[test]
fn modbus_tables_are_windows_onto_controller_memory() {
    let plc = tank_plc(800, 1200);
    let mapped = Mapped::new(plc.clone(), tank_map());
    let write = Request::WriteMultipleRegisters {
        address: 5,
        values: vec![0x1234, 0x5678],
    };
    assert!(matches!(
        call(&mapped, 1, write),
        Response::WriteMultiple { .. }
    ));
    let markers = plc.lock().memory().area(Area::Markers).unwrap().clone();
    assert_eq!(markers.word(10).unwrap(), 0x1234);
    assert_eq!(markers.word(12).unwrap(), 0x5678);
    // A read sees what the memory holds, whoever wrote it.
    plc.lock()
        .memory_mut()
        .area_mut(Area::Inputs)
        .unwrap()
        .set_word(2, 4321)
        .unwrap();
    let read = Request::ReadInputRegisters {
        address: 1,
        quantity: 1,
    };
    assert_eq!(call(&mapped, 1, read), Response::Registers(vec![4321]));
    let coil = Request::WriteSingleCoil {
        address: 9,
        value: true,
    };
    call(&mapped, 1, coil);
    assert!(plc.lock().memory().outputs().bit(1, 1).unwrap());
    // Past the window, and a table with no window.
    let past = Request::ReadHoldingRegisters {
        address: 15,
        quantity: 2,
    };
    assert_eq!(
        call(&mapped, 1, past),
        Response::Exception(Exception::IllegalDataAddress)
    );
    let unmapped = Mapped::new(plc.clone(), MemoryMap::default());
    let read = Request::ReadCoils {
        address: 0,
        quantity: 1,
    };
    assert_eq!(
        call(&unmapped, 1, read),
        Response::Exception(Exception::IllegalDataAddress)
    );
}

#[test]
fn device_identification_reads_the_identity() {
    let plc = tank_plc(800, 1200);
    let mapped = Mapped::new(plc.clone(), tank_map());
    let identification = plc.lock().identity().modbus.clone().unwrap();
    for code in [ReadDeviceId::Basic, ReadDeviceId::Regular] {
        let request = Request::ReadDeviceIdentification {
            code,
            object: ObjectId::VENDOR_NAME,
        };
        let Response::DeviceIdentification(answer) = call(&mapped, 1, request) else {
            panic!("not an identification reply");
        };
        let expected: Vec<_> = identification
            .objects()
            .iter()
            .filter(|o| code == ReadDeviceId::Regular || o.id.category() == Category::Basic)
            .cloned()
            .collect();
        assert_eq!(answer.objects, expected);
        assert_eq!(answer.next, None);
    }
    // A device whose identity gives Modbus no objects has no
    // identification.
    let rtu = tank_rtu(ms(100), 0.0, 10);
    let request = Request::ReadDeviceIdentification {
        code: ReadDeviceId::Basic,
        object: ObjectId::VENDOR_NAME,
    };
    assert_eq!(
        call(&*rtu, 1, request),
        Response::Exception(Exception::IllegalFunction)
    );
}

#[test]
fn the_gateway_routes_each_unit_to_its_device() {
    let first = tank_rtu(ms(100), 0.0, 10);
    let second = tank_rtu(ms(100), 0.0, 10);
    let gateway = Gateway::new()
        .unit(1, first.clone())
        .unit(2, second.clone());
    let coil = Request::WriteSingleCoil {
        address: 0,
        value: true,
    };
    call(&gateway, 2, coil);
    assert!(second.lock().outputs().binary[0]);
    assert!(!first.lock().outputs().binary[0]);
    let read = Request::ReadCoils {
        address: 0,
        quantity: 1,
    };
    let Response::Bits(bits) = call(&gateway, 1, read.clone()) else {
        panic!("not bits");
    };
    assert!(!bits[0]);
    assert_eq!(
        call(&gateway, 7, read),
        Response::Exception(Exception::GatewayPathUnavailable)
    );
}

#[test]
fn register_encodings_round_trip() {
    for (encoding, value) in [
        (Encoding::Unsigned { scale: 10.0 }, 123.4),
        (Encoding::Signed { scale: 100.0 }, -12.34),
        (Encoding::Float, 1.5e3),
    ] {
        let registers = encoding.encode(value);
        assert_eq!(registers.len(), encoding.registers());
        let back = encoding.decode(&registers).unwrap();
        assert!(
            (back - value).abs() < 1e-3,
            "{encoding:?}: {value} read back as {back}"
        );
    }
    // Out of range values hold at the ends.
    let unsigned = Encoding::Unsigned { scale: 1.0 };
    assert_eq!(unsigned.encode(-5.0), [0]);
    assert_eq!(unsigned.encode(1e9), [u16::MAX]);
}

#[test]
fn an_rtu_reads_and_writes_values_on_their_register_boundaries() {
    let config = rtu::Config {
        analog_inputs: vec![
            Analog {
                deadband: 0.0,
                encoding: Encoding::Float,
            },
            Analog {
                deadband: 0.0,
                encoding: Encoding::Unsigned { scale: 1.0 },
            },
        ],
        counters: 1,
        analog_outputs: vec![Encoding::Float, Encoding::Signed { scale: 10.0 }],
        ..rtu::Config::default()
    };
    struct Fixed;
    impl Field<()> for Fixed {
        fn sample(&mut self, _: &(), inputs: &mut rtu::Inputs) {
            inputs.analog = vec![2.5, 7.0];
            inputs.counters = vec![70_000];
        }
        fn drive(&mut self, _: &rtu::Outputs, _: &mut ()) {}
    }
    let mut rtu = Rtu::new(config, Fixed);
    fictionet::stdlib::devices::process::Wired::scan(&mut rtu, at(0), &mut ());
    let rtu = fictionet::sync::Mutex::new(rtu);
    let read = Request::ReadInputRegisters {
        address: 0,
        quantity: 5,
    };
    let Response::Registers(registers) = call(&rtu, 1, read) else {
        panic!("not registers");
    };
    assert_eq!(Encoding::Float.decode(&registers[0..2]), Some(2.5));
    assert_eq!(registers[2], 7);
    assert_eq!(
        u32::from(registers[3]) << 16 | u32::from(registers[4]),
        70_000
    );
    // A read starting inside a float is refused.
    let inside = Request::ReadInputRegisters {
        address: 1,
        quantity: 1,
    };
    assert_eq!(
        call(&rtu, 1, inside),
        Response::Exception(Exception::IllegalDataAddress)
    );
    let mut values = Encoding::Float.encode(12.0);
    values.extend(Encoding::Signed { scale: 10.0 }.encode(-3.5));
    let write = Request::WriteMultipleRegisters { address: 0, values };
    call(&rtu, 1, write);
    assert_eq!(rtu.lock().outputs().analog, [12.0, -3.5]);
}

// ---------------------------------------------------------------------------
// Through a running world

const PLC_AT: Ipv4Addr = Ipv4Addr::new(192, 168, 50, 10);
const CLIENT_AT: Ipv4Addr = Ipv4Addr::new(192, 168, 50, 100);

fn control_net() -> Net {
    Net::new(Pools::NONE)
        .subnet(Prefix {
            addr: IpAddr::V4(Ipv4Addr::new(10, 60, 0, 0)),
            len: 24,
        })
        .ipv4_only()
}

/// Sends `request` to `unit` over `conn` and reads the reply.
async fn modbus_call(
    fcx: &Cx,
    conn: &mut TcpConnection,
    client: &mut views::Client,
    request: &Request,
) -> Response {
    let frame = client.send(request).unwrap();
    fcx.until_cancelled(conn.write_all(&frame.to_bytes().unwrap()))
        .await
        .unwrap();
    let mut received = Vec::new();
    loop {
        if let Some((frame, used)) = Frame::parse_prefix(&received).unwrap() {
            assert_eq!(used, received.len());
            return client.receive(&frame).unwrap();
        }
        let mut buf = [0u8; 512];
        let n = fcx.until_cancelled(conn.read(&mut buf)).await.unwrap();
        assert!(n > 0, "the server closed the connection");
        received.extend_from_slice(&buf[..n]);
    }
}

/// Runs `client` on a host at `CLIENT_AT` once, and returns what it sends.
fn client_host<T, F, Fut>(tx: mpsc::UnboundedSender<T>, client: F) -> Host
where
    T: Send + 'static,
    F: Fn(Cx, Endpoints) -> Fut + Send + Sync + 'static,
    Fut: Future<Output = T> + Send + 'static,
{
    let client = Arc::new(client);
    Host::new("client")
        .at(CLIENT_AT)
        .program(move |fcx: Cx, machine: Endpoints| {
            let (tx, client) = (tx.clone(), client.clone());
            async move {
                let _ = tx.send(client(fcx, machine).await);
                Ok(())
            }
        })
}

async fn from_client<T>(fcx: &Cx, rx: &mut mpsc::UnboundedReceiver<T>) -> T {
    timeout(fcx, Duration::from_secs(30), rx.recv())
        .await
        .flatten()
        .expect("the client sent nothing")
}

#[test]
fn a_modbus_client_reads_and_writes_controller_memory_over_the_network() {
    world(Duration::from_secs(60), |fcx| async move {
        let plc = tank_plc(800, 1200);
        let plant = shared(Plant::new(Tank::default(), ms(50)).device(plc.clone()));
        let clock = Clock::new(plant.clone(), ms(50));
        fcx.spawn(move |fcx| async move {
            let _ = fcx.race(None, fcx.run(clock)).await;
            Ok(())
        });
        let station = Station::new().view(ModbusView::new(Arc::new(Mapped::new(
            plc.clone(),
            tank_map(),
        ))));
        let (tx, mut rx) = mpsc::unbounded_channel();
        let client = client_host(tx, |fcx: Cx, machine: Endpoints| async move {
            let to = SocketAddr::new(PLC_AT.into(), 502);
            let mut conn = fcx.run(machine.tcp.connect(&fcx, to)).await.unwrap();
            let mut client = views::Client::new(1);
            // The startup routine sets the setpoints; write after it.
            fcx.sleep(ms(200)).await.unwrap();
            // Raise the low setpoint (MW10, holding register 5) above the
            // level, so the program opens the valve.
            let write = Request::WriteSingleRegister {
                address: 5,
                value: 1500,
            };
            let echo = modbus_call(&fcx, &mut conn, &mut client, &write).await;
            fcx.sleep(ms(200)).await.unwrap();
            let level = Request::ReadHoldingRegisters {
                address: 7,
                quantity: 1,
            };
            let level = modbus_call(&fcx, &mut conn, &mut client, &level).await;
            let valve = Request::ReadCoils {
                address: 0,
                quantity: 1,
            };
            let valve = modbus_call(&fcx, &mut conn, &mut client, &valve).await;
            (echo, level, valve)
        });
        let (_attacher, attachments) = fictionet::attachments();
        control_net()
            .add_host(station.host(Host::new("plc").at(PLC_AT)))
            .add_host(client)
            .start(&fcx, attachments)?;
        let (echo, level, valve) = from_client(&fcx, &mut rx).await;
        assert!(matches!(
            echo,
            Response::WriteSingleRegister {
                address: 5,
                value: 1500
            }
        ));
        let memory = plc.lock().memory().clone();
        assert_eq!(memory.area(Area::Markers).unwrap().word(10).unwrap(), 1500);
        // The program copied the level it read to MW14, which the client
        // read back as the level the plant had.
        let Response::Registers(level) = level else {
            panic!("not registers: {level:?}");
        };
        let tank_level = plant.lock().process().level;
        assert!((f64::from(level[0]) / 1000.0 - tank_level).abs() < 0.01);
        let Response::Bits(valve) = valve else {
            panic!("not bits: {valve:?}");
        };
        assert!(valve[0]);
        assert!(plant.lock().process().valve > 0.0);
        Ok(())
    });
}

#[test]
fn list_identity_and_the_identity_object_answer_from_the_device() {
    let cip = CipIdentity {
        vendor_id: 0x1234,
        device_type: 0x0e,
        product_code: 77,
        serial_number: 0x00c0_ffee,
        status: 0x0030,
    };
    world(Duration::from_secs(60), move |fcx| async move {
        let plc = tank_plc(800, 1200);
        let station = Station::new().view(EnipView::new(plc.clone(), cip));
        let (tx, mut rx) = mpsc::unbounded_channel();
        let client = client_host(tx, |fcx: Cx, machine: Endpoints| async move {
            let to = SocketAddr::new(PLC_AT.into(), enip::PORT);
            let mut conn = fcx.run(machine.tcp.connect(&fcx, to)).await.unwrap();
            let list = enip_call(
                &fcx,
                &mut conn,
                &request(EnipCommand::ListIdentity, 0, Vec::new()),
            )
            .await;
            let register = RegisterSession {
                protocol_version: 1,
                options: 0,
            };
            let session = enip_call(
                &fcx,
                &mut conn,
                &request(
                    EnipCommand::RegisterSession,
                    0,
                    register.to_bytes().unwrap(),
                ),
            )
            .await;
            let serial = unconnected(MessageRequest::get_attribute(1, 1, 6));
            let serial = enip_call(
                &fcx,
                &mut conn,
                &request(EnipCommand::SendRRData, session.session_handle, serial),
            )
            .await;
            let stranger = unconnected(MessageRequest::get_attribute(1, 1, 6));
            let stranger = enip_call(
                &fcx,
                &mut conn,
                &request(
                    EnipCommand::SendRRData,
                    session.session_handle ^ 1,
                    stranger,
                ),
            )
            .await;
            (list, session, serial, stranger)
        });
        let (_attacher, attachments) = fictionet::attachments();
        control_net()
            .add_host(station.host(Host::new("plc").at(PLC_AT)))
            .add_host(client)
            .start(&fcx, attachments)?;
        let (list, session, serial, stranger) = from_client(&fcx, &mut rx).await;
        let identity = plc.lock().identity().clone();
        let items = Cpf::parse(&list.data).unwrap().items;
        assert_eq!(items[0].type_id, item::LIST_IDENTITY_RESPONSE);
        let listed = enip::Identity::parse(&items[0].data).unwrap();
        assert_eq!(listed.product_name, identity.product.as_bytes());
        assert_eq!(listed.vendor_id, cip.vendor_id);
        assert_eq!(listed.serial_number, cip.serial_number);
        assert_eq!(
            listed.revision,
            [identity.firmware.major, identity.firmware.minor]
        );
        assert_eq!(listed.socket_address, PLC_AT.octets());
        assert_eq!(session.status, enip::encap_status::SUCCESS);
        assert_ne!(session.session_handle, 0);
        let send = SendData::parse(&serial.data).unwrap();
        let response = MessageResponse::parse(&send.cpf.items[1].data).unwrap();
        assert_eq!(response.status, enip::status::SUCCESS);
        assert_eq!(response.data, cip.serial_number.to_le_bytes());
        assert_eq!(stranger.status, enip::encap_status::INVALID_SESSION_HANDLE);
        Ok(())
    });
}

fn request(command: EnipCommand, session_handle: u32, data: Vec<u8>) -> Packet {
    Packet {
        command,
        session_handle,
        status: 0,
        sender_context: *b"fnettest",
        options: 0,
        data,
    }
}

fn unconnected(message: MessageRequest) -> Vec<u8> {
    SendData {
        interface_handle: 0,
        timeout: 0,
        cpf: Cpf {
            items: vec![
                CpfItem::null_address(),
                CpfItem {
                    type_id: item::UNCONNECTED_DATA,
                    data: message.to_bytes().unwrap(),
                },
            ],
        },
    }
    .to_bytes()
    .unwrap()
}

async fn enip_call(fcx: &Cx, conn: &mut TcpConnection, packet: &Packet) -> Packet {
    fcx.until_cancelled(conn.write_all(&packet.to_bytes().unwrap()))
        .await
        .unwrap();
    let mut received = Vec::new();
    loop {
        if let Some((reply, used)) = Packet::parse_prefix(&received) {
            assert_eq!(used, received.len());
            assert_eq!(reply.command, packet.command);
            assert_eq!(reply.sender_context, packet.sender_context);
            return reply;
        }
        let mut buf = [0u8; 1024];
        let n = fcx.until_cancelled(conn.read(&mut buf)).await.unwrap();
        assert!(n > 0, "the server closed the connection");
        received.extend_from_slice(&buf[..n]);
    }
}

#[test]
fn an_hmi_shows_device_values_and_writes_setpoints_through_a_gateway() {
    world(Duration::from_secs(60), |fcx| async move {
        let plc = tank_plc(800, 1200);
        let rtu = tank_rtu(ms(100), 0.0, 100);
        let plant = shared(
            Plant::new(Tank::default(), ms(50))
                .device(plc.clone())
                .device(rtu.clone()),
        );
        let clock = Clock::new(plant.clone(), ms(50));
        fcx.spawn(move |fcx| async move {
            let _ = fcx.race(None, fcx.run(clock)).await;
            Ok(())
        });
        let gateway = Gateway::new()
            .unit(1, Arc::new(Mapped::new(plc.clone(), tank_map())))
            .unit(2, rtu.clone());
        let station = Station::new().view(ModbusView::new(Arc::new(gateway)));
        let device = SocketAddr::new(PLC_AT.into(), 502);
        let mut console = Hmi::new(ms(100), ms(500));
        let level = console.tag(Tag {
            label: "Tank level".into(),
            device,
            unit: 2,
            point: Point::InputRegister {
                address: 0,
                encoding: Encoding::Unsigned { scale: 1000.0 },
            },
        });
        let low = console.tag(Tag {
            label: "Low setpoint".into(),
            device,
            unit: 1,
            point: Point::HoldingRegister {
                address: 5,
                encoding: Encoding::Unsigned { scale: 1000.0 },
            },
        });
        let console = shared(console);
        let (_attacher, attachments) = fictionet::attachments();
        control_net()
            .add_host(station.host(Host::new("gateway").at(PLC_AT)))
            .add_host(
                Host::new("hmi")
                    .at(CLIENT_AT)
                    .program(hmi::program(console.clone())),
            )
            .start(&fcx, attachments)?;
        fcx.sleep(Duration::from_secs(1)).await?;
        {
            let console = console.lock();
            let HmiValue::Number(shown) = console.reading(level).expect("a level").value else {
                panic!("not a number");
            };
            // The level the HMI shows is the one the RTU sampled.
            assert!((shown - analog(&rtu.lock(), LEVEL)).abs() < 0.01);
            assert_eq!(console.reading(low).unwrap().value, HmiValue::Number(0.8));
        }
        console.lock().write(low, HmiValue::Number(1.5)).unwrap();
        fcx.sleep(Duration::from_secs(1)).await?;
        let results = console.lock().take_results();
        assert_eq!(results, [(low, Ok(()))]);
        assert_eq!(
            plc.lock()
                .memory()
                .area(Area::Markers)
                .unwrap()
                .word(10)
                .unwrap(),
            1500
        );
        assert_eq!(
            console.lock().reading(low).unwrap().value,
            HmiValue::Number(1.5)
        );
        assert_eq!(
            console.lock().write(level, HmiValue::Number(1.0)),
            Err(hmi::Refused::ReadOnly)
        );
        Ok(())
    });
}

#[test]
fn an_hmi_reports_each_write_to_a_device_it_cannot_reach_and_keeps_polling() {
    world(Duration::from_secs(60), |fcx| async move {
        // No host has this address, so no session to it ever opens.
        let device = SocketAddr::new(Ipv4Addr::new(192, 168, 50, 20).into(), 502);
        let mut console = Hmi::new(ms(100), ms(500));
        let setpoint = console.tag(Tag {
            label: "Setpoint".into(),
            device,
            unit: 1,
            point: Point::HoldingRegister {
                address: 5,
                encoding: Encoding::Unsigned { scale: 1000.0 },
            },
        });
        let console = shared(console);
        let (_attacher, attachments) = fictionet::attachments();
        control_net()
            .add_host(
                Host::new("hmi")
                    .at(CLIENT_AT)
                    .program(hmi::program(console.clone())),
            )
            .start(&fcx, attachments)?;
        for _ in 0..2 {
            console
                .lock()
                .write(setpoint, HmiValue::Number(1.0))
                .unwrap();
            fcx.sleep(Duration::from_secs(2)).await?;
            let results = console.lock().take_results();
            assert_eq!(results.len(), 1, "one outcome for the one write");
            assert_eq!(results[0].0, setpoint);
            assert!(
                matches!(results[0].1, Err(hmi::Failure::Connection(_))),
                "a write to a device that cannot be reached fails on its connection: {:?}",
                results[0].1
            );
            assert_eq!(console.lock().reading(setpoint), None);
        }
        Ok(())
    });
}
