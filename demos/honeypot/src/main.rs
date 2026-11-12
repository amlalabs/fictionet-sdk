#![deny(unsafe_code)]

//! The honeypot executable: the world behind a raw Ethernet attachment,
//! with its evidence in a protected state directory, live attribution and
//! a dashboard on the loopback interface. `honeypot replay` rebuilds the
//! verdicts of a stored log, with no network device.

// The protected state directory; this module makes the syscalls for it.
#[allow(unsafe_code)]
mod deploy;
mod systemd;

use std::net::TcpListener;
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use deploy::State;
use fictionet_host::raw::RawAttachment;
use fictionet_host::xdp::{Attached, Pump, Requirements, XdpSocket, XskStatistics};
use honeypot_world::Clock;
use honeypot_world::attribution::{self, Engine, standings};
use honeypot_world::dashboard::{self, Dashboard};
use honeypot_world::evidence::{EventSink, RecordConsumer, Writer, WriterConfig, read_log};
use honeypot_world::inference::Enrollment;
use honeypot_world::options::{self, Options, Replay};
use honeypot_world::record::{
    AfXdp, Backend, BackendStatistics, Lifecycle, Persona, ShutdownError, Stopped, XskCounters,
};
use systemd::{Notification, Notifier};

/// Where the dashboard listens: the loopback interface only, reached over
/// an SSH tunnel.
const DASHBOARD: &str = "127.0.0.1:8700";

/// How often the sensor's health goes into the log.
const HEALTH_PERIOD: Duration = Duration::from_secs(5);

fn main() -> fictionet::Result {
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    if arguments.iter().any(|arg| arg == "--help" || arg == "-h") {
        print!("{}", options::HELP);
        return Ok(());
    }
    if matches!(arguments.as_slice(), [arg] if arg == "--version") {
        println!("honeypot {}", env!("CARGO_PKG_VERSION"));
        return Ok(());
    }
    if arguments.first().is_some_and(|arg| arg == "replay") {
        return replay(Replay::parse(arguments.into_iter().skip(1))?);
    }
    let options = Options::parse(arguments)?;
    let notifier = Notifier::from_env()?.map(Arc::new);
    // The startup checks run here, before the state directory is touched.
    let socket = match XdpSocket::open(&options.interface, &Requirements::ec2_ena()) {
        Ok(socket) => socket,
        Err(error) => {
            eprintln!("{}", serde_json::to_string(&error)?);
            std::process::exit(1);
        }
    };
    let backend = backend(socket.attached());
    let (pump, raw) = Pump::attach(socket)?;
    let result = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()?
        .block_on(run(options, raw, backend, &pump, notifier.clone()));
    if let Some(notifier) = &notifier {
        let _ = notifier.notify(Notification::Stopping);
    }
    let stopped = pump.shutdown();
    result?;
    stopped
}

fn now_us() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_micros() as u64
}

fn enrollment(path: Option<&std::path::Path>) -> fictionet::Result<Option<Enrollment>> {
    path.map(Enrollment::open)
        .transpose()
        .map_err(fictionet::Error::msg)
}

/// `honeypot replay`: the verdicts of a stored log, rebuilt, and the
/// dashboard over it when asked for.
fn replay(options: Replay) -> fictionet::Result {
    let mut engine =
        Engine::new(enrollment(options.enrollment.as_deref())?).map_err(fictionet::Error::msg)?;
    let listener = options
        .dashboard
        .then(|| TcpListener::bind(DASHBOARD))
        .transpose()?;
    let (mut board, view) = Dashboard::new();
    let mut others: Vec<&mut dyn RecordConsumer> = Vec::new();
    if listener.is_some() {
        others.push(&mut board);
    }
    let rebuilt = attribution::replay(&options.log, &mut engine, &mut others, now_us())?;
    for standing in standings(&rebuilt) {
        println!("{}", serde_json::to_string(&standing)?);
    }
    if let Some(listener) = listener {
        eprintln!("Dashboard at http://{DASHBOARD}/ until stopped");
        dashboard::serve(listener, view)?
            .join()
            .map_err(|_| fictionet::Error::msg("the dashboard thread panicked"))?;
    }
    Ok(())
}

/// The attached interface, as the log records it.
fn backend(attached: &Attached) -> Backend {
    Backend::AfXdp(AfXdp {
        interface: attached.interface.clone(),
        ifindex: attached.ifindex,
        mac: attached.mac,
        driver: attached.driver.name.clone(),
        driver_version: attached.driver.version.clone(),
        firmware_version: attached.driver.firmware.clone(),
        bus: attached.driver.bus.clone(),
        mtu: attached.mtu,
        queue: attached.queue,
        combined_channels: attached.channels.combined,
        max_combined_channels: attached.channels.max_combined,
    })
}

/// The socket's loss counters, as the log records them.
fn statistics(stats: XskStatistics) -> BackendStatistics {
    BackendStatistics::AfXdp {
        xsk_statistics: XskCounters {
            rx_dropped: stats.rx_dropped,
            rx_ring_full: stats.rx_ring_full,
            rx_fill_ring_empty: stats.rx_fill_ring_empty,
            rx_invalid: stats.rx_invalid,
            tx_invalid: stats.tx_invalid,
            tx_ring_empty: stats.tx_ring_empty,
        },
    }
}

async fn run(
    mut options: Options,
    raw: RawAttachment,
    backend: Backend,
    pump: &Pump,
    notifier: Option<Arc<Notifier>>,
) -> fictionet::Result {
    let state = State::open(&options.state_dir)?;
    options.args.config.ssh_host_key = Some(state.host_key);
    options.args.config.restricted_evidence = options.restricted_evidence;
    let mut engine =
        Engine::new(enrollment(options.enrollment.as_deref())?).map_err(fictionet::Error::msg)?;
    let (mut board, view) = Dashboard::new();
    // What earlier runs left: open visitors carry on, and the dashboard
    // shows the history.
    read_log(&options.state_dir, |line| {
        engine.restore(&line);
        board.record(&line, &mut Vec::new());
    })?;
    dashboard::serve(TcpListener::bind(DASHBOARD)?, view)?;
    let (writer, events) = Writer::open(
        WriterConfig {
            state_dir: options.state_dir.clone(),
            sensor_id: state.sensor_id.clone(),
            backend: backend.kind(),
            persona: Persona::of(&options.args.config),
            queue_bytes: options.queue_bytes,
            max_record_bytes: options.max_record_bytes,
            rotate_bytes: options.rotate_bytes,
            retain_files: options.retain_files,
            restricted_evidence: options.restricted_evidence,
            ..WriterConfig::default()
        },
        vec![Box::new(engine), Box::new(board)],
    )?;
    writer.lifecycle(Lifecycle::Configuration(Box::new(options.configuration())))?;
    let result = tokio::select! {
        result = serve(&options, &writer, events, raw, backend, notifier) => result,
        () = health(&writer, pump) => Ok(()),
    };
    writer.set_ready(false);
    let _ = writer.lifecycle(Lifecycle::Shutdown {
        status: if result.is_ok() {
            Stopped::Stopped
        } else {
            Stopped::Failed
        },
        error: result.as_ref().err().map(ShutdownError::from),
        backend_statistics: pump.statistics().map(statistics),
    });
    let metrics = writer.metrics_handle();
    let run_id = writer.run_id().clone();
    let drained = writer.shutdown(Duration::from_secs(5));
    let report = honeypot_world::record::Drain {
        run_id,
        metrics: metrics.snapshot(),
        error: drained.as_ref().err().map(|error| ShutdownError {
            kind: honeypot_world::record::ErrorKind::Io,
            message: error.to_string(),
        }),
    };
    eprintln!("{}", serde_json::to_string(&report)?);
    result?;
    drained?;
    Ok(())
}

/// Writes the sensor's health into the log every [`HEALTH_PERIOD`]. A full
/// lifecycle queue drops one sample; the next one follows.
async fn health(writer: &Writer, pump: &Pump) {
    loop {
        tokio::time::sleep(HEALTH_PERIOD).await;
        let _ = writer.lifecycle(Lifecycle::Health {
            writer: writer.metrics(),
            backend_statistics: pump.statistics().map(statistics),
        });
    }
}

async fn serve(
    options: &Options,
    writer: &Writer,
    events: EventSink,
    raw: RawAttachment,
    backend: Backend,
    notifier: Option<Arc<Notifier>>,
) -> fictionet::Result {
    let mut interrupt = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::interrupt())?;
    let mut terminate = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())?;
    let config = options.args.config.clone();
    let clock = Clock::starting_now();
    writer.lifecycle(Lifecycle::BackendAttached { backend })?;
    fictionet::run(fictionet::Seed::random(), move |fcx| {
        let started = honeypot_world::start_raw(&fcx, &config, clock, events, raw);
        if started.is_ok() {
            fcx.spawn(move |fcx| async move {
                fcx.race(None, async {
                    tokio::select! { _ = interrupt.recv() => {}, _ = terminate.recv() => {} }
                })
                .await?;
                fcx.cancel();
                Ok(())
            });
            let ready = Lifecycle::LocalReady {
                run_id: writer.run_id().clone(),
            };
            let line = serde_json::to_string(&ready);
            if let Err(error) = writer.lifecycle(ready) {
                return std::future::ready(Err(error.into()));
            }
            writer.set_ready(true);
            match line {
                Ok(line) => println!("{line}"),
                Err(error) => return std::future::ready(Err(error.into())),
            }
            if let Some(notifier) = notifier {
                if let Err(error) = notifier.notify(Notification::Ready) {
                    return std::future::ready(Err(error.into()));
                }
                if let Some(period) = notifier.watchdog_period() {
                    // A world task, so a stalled world stops the pings.
                    fcx.spawn(move |fcx| async move {
                        loop {
                            notifier.notify(Notification::Watchdog)?;
                            fcx.sleep(period).await?;
                        }
                    });
                }
            }
        }
        std::future::ready(started.map(drop))
    })
    .await
}
