//! A copied IP layer installed under unchanged world applications using only
//! public SDK contracts. It owns validation, fragment reassembly, buffering,
//! its reassembly timer, and the outgoing hop-limit policy. It never
//! constructs `IpLayer`.

use fictionet::Packet;
use fictionet::stdlib::layer::{
    Admit, CommandOf, Env, EventOf, Layer, PacketCommand, PacketEvent, Packets,
};
use fictionet::stdlib::network::ip::{Header, Intake, Reassembly, set_header_checksum};
use fictionet::stdlib::network::packet::{CheckedIpPacket, IpReport, Origin};
use fictionet_buf::Audit;
use std::convert::Infallible;

/// A replacement IP layer that applies its hop limit to transport output and
/// its own ICMP replies while preserving the packet's allocation charge.
#[derive(Audit)]
pub struct HopLimit {
    hops: u8,
    reassembly: Option<Reassembly>,
    up: Option<PacketEvent<CheckedIpPacket>>,
    answer: Option<Packet>,
    down: Option<PacketCommand<Packet>>,
    input_closed: bool,
    output_closed: bool,
}

impl HopLimit {
    /// Constructs a replacement IP layer with the selected nonzero hop limit.
    pub fn new(hops: std::num::NonZeroU8) -> Self {
        Self {
            hops: hops.get(),
            reassembly: None,
            up: None,
            answer: None,
            down: None,
            input_closed: false,
            output_closed: false,
        }
    }

    /// Takes in one raw packet the layer has room for, after the packets
    /// whose time is up have gone, as their timer would take them.
    fn take_in(&mut self, env: &mut Env<'_, IpReport>, raw: Packet) {
        let reassembly = self
            .reassembly
            .get_or_insert_with(|| Reassembly::new(env.budget().clone()));
        reassembly.expire(env.now());
        let bytes = raw.into_chunk();
        let before = Header::parse(&bytes);
        let fragment = before.as_ref().is_some_and(|h| h.fragment.is_some());
        let original = (!fragment
            && before
                .as_ref()
                .is_some_and(|h| h.src.is_ipv6() && h.payload.start != 40))
        .then(|| bytes.clone());
        match reassembly.push(bytes, env.now()) {
            Intake::Whole(whole) => {
                let origin = match (fragment, original) {
                    (true, _) => Origin::Reassembled,
                    (false, Some(original)) if original.len() != whole.len() => {
                        Origin::Normalized { original }
                    }
                    _ => Origin::Arrived,
                };
                match CheckedIpPacket::checked(whole, origin) {
                    Ok(packet) => self.up = Some(PacketEvent::Packet(packet)),
                    Err(_) => env.report(IpReport::Malformed),
                }
            }
            Intake::Waiting => {}
            Intake::Discarded => env.report(IpReport::Malformed),
            Intake::Refused { answer, .. } => {
                let answer = answer.filter(|_| !self.output_closed);
                env.report(IpReport::Refused {
                    answered: answer.is_some(),
                });
                self.answer = answer.map(Packet::from_chunk);
            }
        }
    }

    /// Arms the layer's timer for when the oldest unfinished packet
    /// expires, or disarms it when none waits. Called after the call
    /// expired what was due, so the time armed is later than now.
    fn rearm(&self, env: &mut Env<'_, IpReport>) {
        match self.reassembly.as_ref().and_then(Reassembly::next_expiry) {
            Some(at) => {
                let _ = env.arm((), at);
            }
            None => {
                env.disarm(&());
            }
        }
    }

    /// Disarms the layer's timer once both ends are closed, as the core
    /// IP layer does: fragments still waiting then have nowhere to go.
    fn closed(&self, env: &mut Env<'_, IpReport>) {
        if self.is_terminal() {
            env.disarm(&());
        }
    }
}

impl Layer for HopLimit {
    type Lower = Packets<Packet, Packet>;
    type Upper = Packets<CheckedIpPacket, Packet>;
    type Report = IpReport;
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;

    fn report_bytes(_: &IpReport) -> Option<usize> {
        Some(0)
    }

    fn is_terminal(&self) -> bool {
        self.input_closed && self.output_closed
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, IpReport>,
        event: EventOf<Self::Lower>,
    ) -> Result<Admit<EventOf<Self::Lower>>, Infallible> {
        if self.input_closed {
            return Ok(Admit::Closed(event));
        }
        if self.up.is_some() || self.answer.is_some() {
            return Ok(Admit::Blocked(event));
        }
        match event {
            PacketEvent::Packet(raw) => {
                self.take_in(env, raw);
                self.rearm(env);
            }
            PacketEvent::Ended => {
                self.input_closed = true;
                self.up = Some(PacketEvent::Ended);
                self.closed(env);
            }
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, IpReport>,
        command: CommandOf<Self::Upper>,
    ) -> Result<Admit<CommandOf<Self::Upper>>, Infallible> {
        if self.output_closed {
            return Ok(Admit::Closed(command));
        }
        if self.down.is_some() {
            return Ok(Admit::Blocked(command));
        }
        self.output_closed = matches!(command, PacketCommand::End);
        self.down = Some(command);
        self.closed(env);
        Ok(Admit::Taken)
    }

    fn on_timer(&mut self, env: &mut Env<'_, IpReport>, (): ()) -> Result<(), Infallible> {
        if let Some(reassembly) = &mut self.reassembly {
            reassembly.expire(env.now());
        }
        self.rearm(env);
        Ok(())
    }

    fn take_command(&mut self, env: &mut Env<'_, Self::Report>) -> Option<CommandOf<Self::Lower>> {
        // Drain timed-out first fragments before transport output, as the core
        // IP layer does. Keep an answer here if its hop-limit rewrite must wait.
        while self.answer.is_none() {
            let Some(first) = self.reassembly.as_mut().and_then(Reassembly::take_expired) else {
                break;
            };
            if !self.output_closed {
                self.answer = self
                    .reassembly
                    .as_ref()
                    .and_then(|reassembly| reassembly.expired_answer(&first))
                    .map(Packet::from_chunk);
            }
        }
        let packet = self.answer.as_mut().or(match &mut self.down {
            Some(PacketCommand::Send(packet)) => Some(packet),
            _ => None,
        });
        if let Some(packet) = packet {
            let bytes = packet.make_mut(env.budget())?;
            match bytes.first().map(|version| version >> 4) {
                Some(4) if bytes.len() >= 20 => {
                    let header_len = usize::from(bytes[0] & 15) * 4;
                    if (20..=bytes.len()).contains(&header_len) {
                        bytes[8] = self.hops;
                        set_header_checksum(&mut bytes[..header_len]);
                    }
                }
                Some(6) if bytes.len() >= 40 => bytes[7] = self.hops,
                _ => {}
            }
        }
        self.answer
            .take()
            .map(PacketCommand::Send)
            .or_else(|| self.down.take())
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<EventOf<Self::Upper>> {
        self.up.take()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::layer::{Budget, Driver};
    use fictionet::stdlib::network::ip;
    use fictionet::time::Instant;
    use fictionet::{Seed, SeededEntropy};
    use std::sync::Arc;

    #[test]
    fn expired_first_fragments_leave_room_for_new_datagrams() {
        fn fragment(id: u16, offset: u16, bytes: usize) -> Packet {
            let mut packet = ip::packet(
                "10.0.0.2".parse().unwrap(),
                "10.0.0.1".parse().unwrap(),
                ip::protocol::UDP,
                &vec![0; bytes],
            )
            .to_vec();
            packet[4..6].copy_from_slice(&id.to_be_bytes());
            packet[6..8].copy_from_slice(&offset.to_be_bytes());
            ip::set_header_checksum(&mut packet[..20]);
            Packet::new(packet)
        }
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut driver = Driver::new(
            HopLimit::new(std::num::NonZeroU8::new(32).unwrap()),
            Arc::new(SeededEntropy::new(Seed::from_u64(1))),
            Budget::unlimited(),
            Instant::ZERO,
        );
        let size = 60 * 1024;
        let rounds = (Reassembly::MOST_HELD / size + 2) as u16;
        let mut answers = 0;
        for id in 0..rounds {
            assert!(matches!(
                world.enter(driver.now(), |room| driver
                    .deliver(room, PacketEvent::Packet(fragment(id, 0x2000, size)))),
                Ok(Admit::Taken)
            ));
            driver.set_now(Instant::from_since_start(std::time::Duration::from_secs(
                u64::from(id + 1) * 31,
            )));
            world.enter(driver.now(), |room| driver.run(room)).unwrap();
            while world.enter(driver.now(), |room| {
                driver.send_below(room, |command| {
                    let PacketCommand::Send(packet) = command else {
                        panic!("expected a timeout answer")
                    };
                    let header = Header::parse_whole(&packet).unwrap();
                    assert_eq!(header.protocol, ip::protocol::ICMP);
                    answers += 1;
                    Admit::Taken
                })
            }) {}
        }
        for packet in [
            fragment(rounds, 0x2000, size),
            fragment(rounds, (size / 8) as u16, 8),
        ] {
            assert!(matches!(
                world.enter(driver.now(), |room| driver
                    .deliver(room, PacketEvent::Packet(packet))),
                Ok(Admit::Taken)
            ));
        }
        let mut reassembled = false;
        world.enter(driver.now(), |room| {
            driver.send_above(room, |event| {
                assert!(matches!(event, PacketEvent::Packet(_)));
                reassembled = true;
                Admit::Taken
            })
        });
        assert!(
            reassembled,
            "expired fragments must release the reassembly capacity"
        );
        assert_eq!(answers, usize::from(rounds));
    }

    /// A first fragment waits for the rest, then both ends close. The layer
    /// is terminal and disarms the waiting fragment's timer itself, and a
    /// driver ends the run without a timer fault.
    #[test]
    fn a_closed_layer_keeps_no_timer_for_waiting_fragments() {
        let mut first = ip::packet(
            "10.0.0.2".parse().unwrap(),
            "10.0.0.1".parse().unwrap(),
            ip::protocol::UDP,
            &[0; 64],
        )
        .to_vec();
        first[6..8].copy_from_slice(&0x2000u16.to_be_bytes());
        ip::set_header_checksum(&mut first[..20]);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut driver = Driver::new(
            HopLimit::new(std::num::NonZeroU8::new(32).unwrap()),
            Arc::new(SeededEntropy::new(Seed::from_u64(1))),
            Budget::unlimited(),
            Instant::ZERO,
        );
        assert!(matches!(
            world.enter(driver.now(), |room| driver
                .deliver(room, PacketEvent::Packet(Packet::new(first)))),
            Ok(Admit::Taken)
        ));
        world.enter(driver.now(), |room| driver.run(room)).unwrap();
        assert!(driver.deadline().is_some(), "the fragment waits");
        assert!(matches!(
            world.enter(driver.now(), |room| driver
                .deliver(room, PacketEvent::Ended)),
            Ok(Admit::Taken)
        ));
        assert!(matches!(
            world.enter(driver.now(), |room| driver
                .command(room, PacketCommand::End)),
            Ok(Admit::Taken)
        ));
        assert!(driver.timers().is_empty());
        world
            .enter(driver.now(), |room| driver.run(room))
            .expect("a closed layer has no timer to keep");
        assert!(driver.layer().is_terminal());
        assert_eq!(driver.deadline(), None);
    }

    #[test]
    fn malformed_input_is_reported_without_reaching_transports() {
        let mut fragment = ip::packet(
            "10.0.0.2".parse().unwrap(),
            "10.0.0.1".parse().unwrap(),
            ip::protocol::UDP,
            &[0; 9],
        )
        .to_vec();
        fragment[6..8].copy_from_slice(&0x2000u16.to_be_bytes());
        ip::set_header_checksum(&mut fragment[..20]);
        let mut world = fictionet::stdlib::layer::LayerWorld::new(64 << 20);
        let mut driver = Driver::new(
            HopLimit::new(std::num::NonZeroU8::new(32).unwrap()),
            Arc::new(SeededEntropy::new(Seed::from_u64(1))),
            Budget::unlimited(),
            Instant::ZERO,
        );
        for bytes in [vec![0x45], fragment] {
            assert!(matches!(
                world.enter(driver.now(), |room| driver
                    .deliver(room, PacketEvent::Packet(Packet::new(bytes)))),
                Ok(Admit::Taken)
            ));
            world.enter(driver.now(), |room| {
                driver.send_above(room, |_| panic!("malformed input reached a transport"))
            });
            assert!(matches!(
                driver.observations().drain().collect::<Vec<_>>().as_slice(),
                [IpReport::Malformed]
            ));
        }
    }
}
