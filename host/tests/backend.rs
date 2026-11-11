//! A packet backend written outside the crate, against the public driver
//! side of a raw attachment.

#![cfg(feature = "raw-ethernet")]

use std::future::poll_fn;
use std::time::SystemTime;

use fictionet::{Error, Seed};
use fictionet_host::raw::{
    Command, DeviceStats, Driver, EthernetFrame, RawAttachment, ReceivedFrame,
};

/// A device that reflects every frame back to the world, has no transmit
/// queue of its own, and stops with an error on an all-zero frame.
async fn loopback(mut driver: Driver, device: DeviceStats) {
    while let Some(command) = poll_fn(|cx| driver.poll_command(cx)).await {
        match command {
            Command::Frame(frame) if frame.0.iter().all(|&byte| byte == 0) => {
                driver.fail(Error::msg("the loopback device stopped"));
                return;
            }
            Command::Frame(frame) => {
                let received = ReceivedFrame {
                    frame,
                    received_at: Some(SystemTime::now()),
                };
                assert!(driver.try_deliver(received).unwrap());
            }
            // Nothing is ever in flight on this device.
            Command::Flush(flush) => flush.complete(),
        }
        device.record_rx_dropped(7);
    }
}

#[test]
fn a_backend_outside_the_crate_drives_an_attachment() {
    let device = DeviceStats::default();
    let (mut raw, driver) = RawAttachment::driven([2, 0, 0, 0, 0, 1], Some(device.clone()));
    fictionet::block_on(fictionet::run(Seed::from_u64(0), move |fcx| async move {
        fcx.spawn(move |_| async move {
            loopback(driver, device).await;
            Ok(())
        });
        let frame = EthernetFrame(vec![0xab; 60]);
        raw.send(&fcx, frame.clone()).await?;
        raw.flush(&fcx).await?;
        let received = raw.recv_with_timestamp(&fcx).await?;
        assert_eq!(received.frame, frame);
        assert!(received.received_at.is_some());
        assert_eq!(raw.device_stats().map(|stats| stats.rx_dropped()), Some(7));

        raw.send(&fcx, EthernetFrame(vec![0; 60])).await?;
        let stopped = raw.recv(&fcx).await.unwrap_err();
        assert_eq!(stopped.to_string(), "the loopback device stopped");
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_backend_refuses_frames_the_attachment_does_not_carry() {
    let (_raw, driver) = RawAttachment::driven([2; 6], None);
    let runt = ReceivedFrame {
        frame: EthernetFrame(vec![0; fictionet_host::raw::MIN_FRAME - 1]),
        received_at: None,
    };
    let giant = ReceivedFrame {
        frame: EthernetFrame(vec![0; fictionet_host::raw::MAX_FRAME + 1]),
        received_at: None,
    };
    assert!(driver.try_deliver(runt).is_err());
    assert!(driver.try_deliver(giant).is_err());
}
