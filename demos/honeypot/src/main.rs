#![deny(unsafe_code)]

//! The honeypot executable: the world behind a raw Ethernet attachment,
//! with its evidence in a protected state directory, live attribution and
//! a dashboard on the loopback interface.

// The protected state directory; this module makes the syscalls for it.
#[allow(unsafe_code)]
mod deploy;
mod systemd;

use std::net::TcpListener;
use std::sync::Arc;
use std::time::Duration;

use deploy::State;
use fictionet_host::raw::RawAttachment;
use fictionet_host::xdp::{Attached, Pump, Requirements, XdpSocket, XskStatistics};
use honeypot_world::Clock;
use honeypot_world::attribution::Engine;
use honeypot_world::dashboard::{self, Dashboard};
use honeypot_world::evidence::{RecordConsumer, Writer, WriterConfig, read_log};
use honeypot_world::inference::Enrollment;
use honeypot_world::options::{self, Options};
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

fn enrollment(path: Option<&std::path::Path>) -> fictionet::Result<Option<Enrollment>> {
    path.map(Enrollment::open)
        .transpose()
        .map_err(fictionet::Error::msg)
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
    options.args.config.ssh_host_keys = Some(state.host_keys);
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
    // The log names the seed, so a recorded visit can be run again.
    let seed = fictionet::Seed::random();
    writer.lifecycle(Lifecycle::Configuration(Box::new(
        options.configuration(seed),
    )))?;
    let config = options.args.config.clone();
    let clock = Clock::starting_now();
    supervise(
        writer,
        || pump.statistics().map(statistics),
        move |writer| async move {
            writer.lifecycle(Lifecycle::BackendAttached { backend })?;
            serve(seed, writer, notifier, move |fcx| {
                honeypot_world::start_raw(&fcx, &config, clock, events, raw).map(drop)
            })
            .await
        },
    )
    .await
}

/// Runs `serve` beside the health lines until it ends, then writes the
/// shutdown record and drains the log. `statistics` reads the backend's
/// loss counters for the health and shutdown records.
async fn supervise<F, Fut>(
    writer: Writer,
    statistics: impl Fn() -> Option<BackendStatistics>,
    serve: F,
) -> fictionet::Result
where
    F: FnOnce(Arc<Writer>) -> Fut,
    Fut: Future<Output = fictionet::Result>,
{
    let writer = Arc::new(writer);
    let result = tokio::select! {
        result = serve(writer.clone()) => result,
        () = health(&writer, &statistics) => Ok(()),
    };
    // The run's thread has ended, and the world's copy went with it.
    let writer = Arc::into_inner(writer).expect("the world kept its writer");
    writer.set_ready(false);
    let _ = writer.lifecycle(Lifecycle::Shutdown {
        status: if result.is_ok() {
            Stopped::Stopped
        } else {
            Stopped::Failed
        },
        error: result.as_ref().err().map(ShutdownError::from),
        backend_statistics: statistics(),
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
async fn health(writer: &Writer, statistics: &impl Fn() -> Option<BackendStatistics>) {
    loop {
        tokio::time::sleep(HEALTH_PERIOD).await;
        let _ = writer.lifecycle(Lifecycle::Health {
            writer: writer.metrics(),
            backend_statistics: statistics(),
        });
    }
}

/// Runs the world from `seed`, the seed the configuration record names,
/// with `start` as its first step. The run has a thread of its own under
/// [`fictionet::block_on`], inside this tokio runtime, and SIGINT or
/// SIGTERM stops it.
async fn serve(
    seed: fictionet::Seed,
    writer: Arc<Writer>,
    notifier: Option<Arc<Notifier>>,
    start: impl FnOnce(fictionet::Cx) -> fictionet::Result + Send + 'static,
) -> fictionet::Result {
    let mut interrupt = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::interrupt())?;
    let mut terminate = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())?;
    let handle = tokio::runtime::Handle::current();
    let (done, finished) = tokio::sync::oneshot::channel();
    let thread = std::thread::spawn(move || {
        let _guard = handle.enter();
        // The world starts inside its first task: a `Cx` works only there.
        let result = fictionet::block_on(fictionet::run(seed, move |fcx| async move {
            start(fcx.clone())?;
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
            writer.lifecycle(ready)?;
            writer.set_ready(true);
            println!("{}", line?);
            if let Some(notifier) = notifier {
                notifier.notify(Notification::Ready)?;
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
            Ok(())
        }));
        let _ = done.send(result);
    });
    let result = finished.await;
    if let Err(panic) = thread.join() {
        std::panic::resume_unwind(panic);
    }
    result?
}

#[cfg(test)]
mod tests {
    use super::*;
    use honeypot_world::evidence::Line;
    use honeypot_world::record::Record;
    use std::net::Ipv4Addr;
    use std::process::Command;

    /// Set in the environment of the test started again as a process of
    /// its own, so that the SIGTERM it sends reaches no other test.
    const CHILD: &str = "HONEYPOT_QUIET_SHUTDOWN_CHILD";

    /// Sends this process SIGTERM once the second health line is written.
    struct TerminateAfterTwoHealthLines {
        seen: usize,
    }

    impl RecordConsumer for TerminateAfterTwoHealthLines {
        fn record(&mut self, line: &Line, _emit: &mut Vec<Record>) {
            if matches!(
                line.event.record,
                Record::Lifecycle(Lifecycle::Health { .. })
            ) {
                self.seen += 1;
                if self.seen == 2 {
                    let sent = Command::new("kill")
                        .args(["-TERM", &std::process::id().to_string()])
                        .status()
                        .expect("kill did not start");
                    assert!(sent.success(), "kill failed: {sent}");
                }
            }
        }
    }

    /// The honeypot's world on an attachment that carries no packets, run
    /// as `main` runs it: the health lines keep coming while the world is
    /// quiet, and a SIGTERM ends the run cleanly with the shutdown record
    /// written.
    #[test]
    fn quiet_world_keeps_health_and_stops_on_sigterm() {
        if std::env::var_os(CHILD).is_none() {
            let output = Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "tests::quiet_world_keeps_health_and_stops_on_sigterm",
                    "--nocapture",
                ])
                .env(CHILD, "1")
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            return;
        }
        let directory = std::env::temp_dir().join(format!("honeypot-quiet-{}", std::process::id()));
        let (writer, events) = Writer::open(
            WriterConfig {
                state_dir: directory.clone(),
                ..WriterConfig::default()
            },
            vec![Box::new(TerminateAfterTwoHealthLines { seen: 0 })],
        )
        .unwrap();
        let config = honeypot_world::Config {
            address: Ipv4Addr::new(192, 0, 2, 10),
            gateway: Ipv4Addr::new(192, 0, 2, 2),
            ..honeypot_world::Config::default()
        };
        // The wire stays open and sends nothing.
        let (raw, _wire) = RawAttachment::in_memory([2, 0, 0, 0, 0, 10]);
        let stopped = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap()
            .block_on(async move {
                let run = supervise(
                    writer,
                    || None,
                    move |writer| {
                        serve(fictionet::Seed::from_u64(1), writer, None, move |fcx| {
                            honeypot_world::start_raw(
                                &fcx,
                                &config,
                                Clock::starting_now(),
                                events,
                                raw,
                            )
                            .map(drop)
                        })
                    },
                );
                tokio::time::timeout(HEALTH_PERIOD * 6, run).await
            })
            .expect("the quiet world did not stop after SIGTERM");
        stopped.unwrap();

        let mut ready = false;
        let mut health = Vec::new();
        let mut shutdown = None;
        read_log(&directory, |line| match line.event.record {
            Record::Lifecycle(Lifecycle::LocalReady { .. }) => ready = true,
            Record::Lifecycle(Lifecycle::Health { writer, .. }) => {
                assert!(ready, "a health line came before the world was ready");
                assert!(writer.backend_ready);
                health.push(line.elapsed_us);
            }
            Record::Lifecycle(Lifecycle::Shutdown { status, error, .. }) => {
                shutdown = Some((status, error, line.elapsed_us));
            }
            _ => {}
        })
        .unwrap();
        std::fs::remove_dir_all(&directory).unwrap();
        assert!(health.len() >= 2, "health lines: {health:?}");
        assert!(health.windows(2).all(|pair| pair[1] > pair[0]));
        let (status, error, at) = shutdown.expect("no shutdown record");
        assert_eq!(status, Stopped::Stopped);
        assert!(error.is_none(), "{error:?}");
        assert!(at > health[1]);
    }
}
