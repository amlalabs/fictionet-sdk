//! RFC 9002 Appendix A and B, written out as plainly as the pseudocode
//! is: maps of sent packets, lists of lost ones, wide integers so nothing
//! overflows. It shares no code with the machine.
//!
//! Where the pseudocode does not say:
//!
//! - Times are nanoseconds. A division rounds down.
//! - `InPersistentCongestion` is section 7.6.2 in words: two ack-eliciting
//!   packets among the lost, sent more than the persistent congestion
//!   duration apart, with no acknowledged packet sent between them.
//! - `GetLossTimeAndSpace` takes the earliest loss time that is set. As
//!   printed, a space whose loss time is zero would win over one that is
//!   set.
//! - `ProcessECN` dates the event by the highest packet the frame newly
//!   acknowledges. As printed it reads a packet already removed.
//! - "infinite" and the zero that means "not set" are `None`.
//! - The two `assert(!PeerCompletedAddressValidation())` are left out. A
//!   timer armed for the client's anti-deadlock probe can still be armed
//!   when an ACK frame that acknowledges nothing new completes address
//!   validation, since such a frame does not set the timer again.
//! - `assert(!lost_packets.empty())` is left out too. A loss time set in
//!   one space goes stale when an ACK frame in another space raises the
//!   round-trip time: the timer then fires before the packet is due.

use std::collections::{BTreeMap, BTreeSet};

use crate::schedule::index;
use fictionet_quic::recovery::{Gave, Space};

const K_PACKET_THRESHOLD: u64 = 3;
const K_GRANULARITY: i128 = 1_000_000;
const K_INITIAL_RTT: i128 = 333_000_000;
const K_PERSISTENT_CONGESTION_THRESHOLD: i128 = 3;
const SPACES: [Space; 3] = [Space::Initial, Space::Handshake, Space::Application];
const INITIAL: Space = Space::Initial;
const HANDSHAKE: Space = Space::Handshake;
const APPLICATION_DATA: Space = Space::Application;

#[derive(Clone, Copy)]
struct SentPacket {
    packet_number: u64,
    ack_eliciting: bool,
    in_flight: bool,
    sent_bytes: i128,
    time_sent: i128,
}

pub struct Model {
    server: bool,
    max_datagram_size: i128,

    latest_rtt: i128,
    smoothed_rtt: i128,
    rttvar: i128,
    min_rtt: i128,
    first_rtt_sample: Option<i128>,
    max_ack_delay: i128,
    pub loss_detection_timer: Option<i128>,
    pto_count: u32,
    time_of_last_ack_eliciting_packet: [i128; 3],
    largest_acked_packet: [Option<u64>; 3],
    loss_time: [Option<i128>; 3],
    sent_packets: [BTreeMap<u64, SentPacket>; 3],
    acknowledged: [BTreeSet<u64>; 3],

    ecn_ce_counters: [u64; 3],
    pub bytes_in_flight: i128,
    pub congestion_window: i128,
    congestion_recovery_start_time: Option<i128>,
    ssthresh: Option<i128>,

    has_handshake_keys: bool,
    handshake_confirmed: bool,
    has_received_handshake_ack: bool,
    at_anti_amplification_limit: bool,
    app_or_flow_control_limited: bool,

    /// What became of packets, and probes, since the last `take`.
    told: Vec<Gave>,
    /// The congestion events that reduced the window.
    pub reductions: u64,
    /// The times persistent congestion was found.
    pub persistent: u64,
    /// The times the peer's ECN-CE count rose.
    pub marks: u64,
    /// The packets the timer, not an acknowledgment, showed lost.
    pub late: u64,
}

impl Model {
    pub fn new(server: bool, max_datagram_size: u16) -> Self {
        let max_datagram_size = i128::from(max_datagram_size);
        // kInitialWindow, section 7.2.
        let k_initial_window = (10 * max_datagram_size).min((2 * max_datagram_size).max(14_720));
        Model {
            server,
            max_datagram_size,
            latest_rtt: 0,
            smoothed_rtt: K_INITIAL_RTT,
            rttvar: K_INITIAL_RTT / 2,
            min_rtt: 0,
            first_rtt_sample: None,
            max_ack_delay: 0,
            loss_detection_timer: None,
            pto_count: 0,
            time_of_last_ack_eliciting_packet: [0; 3],
            largest_acked_packet: [None; 3],
            loss_time: [None; 3],
            sent_packets: [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()],
            acknowledged: [BTreeSet::new(), BTreeSet::new(), BTreeSet::new()],
            ecn_ce_counters: [0; 3],
            bytes_in_flight: 0,
            congestion_window: k_initial_window,
            congestion_recovery_start_time: None,
            ssthresh: None,
            has_handshake_keys: false,
            handshake_confirmed: false,
            has_received_handshake_ack: false,
            at_anti_amplification_limit: false,
            app_or_flow_control_limited: false,
            told: Vec::new(),
            reductions: 0,
            persistent: 0,
            marks: 0,
            late: 0,
        }
    }

    pub fn take(&mut self) -> Vec<Gave> {
        std::mem::take(&mut self.told)
    }

    fn k_minimum_window(&self) -> i128 {
        2 * self.max_datagram_size
    }

    // Facts from the connection.

    pub fn set_handshake_keys(&mut self) {
        self.has_handshake_keys = true;
    }

    pub fn set_handshake_confirmed(&mut self, now: u64) {
        self.handshake_confirmed = true;
        self.set_loss_detection_timer(i128::from(now));
    }

    pub fn set_max_ack_delay(&mut self, delay: u64) {
        self.max_ack_delay = i128::from(delay);
    }

    /// A.6 `OnDatagramReceived`, and its opposite.
    pub fn set_at_limit(&mut self, now: u64, limit: bool) {
        self.at_anti_amplification_limit = limit;
        self.set_loss_detection_timer(i128::from(now));
    }

    pub fn set_limited(&mut self, limited: bool) {
        self.app_or_flow_control_limited = limited;
    }

    /// A.5.
    pub fn on_packet_sent(
        &mut self,
        now: u64,
        packet_number: u64,
        pn_space: Space,
        ack_eliciting: bool,
        in_flight: bool,
        sent_bytes: u16,
    ) {
        let now = i128::from(now);
        self.sent_packets[index(pn_space)].insert(
            packet_number,
            SentPacket {
                packet_number,
                ack_eliciting,
                in_flight,
                sent_bytes: i128::from(sent_bytes),
                time_sent: now,
            },
        );
        if in_flight {
            if ack_eliciting {
                self.time_of_last_ack_eliciting_packet[index(pn_space)] = now;
            }
            // B.4 OnPacketSentCC.
            self.bytes_in_flight += i128::from(sent_bytes);
            self.set_loss_detection_timer(now);
        }
    }

    /// A.7.
    pub fn on_ack_received(
        &mut self,
        now: u64,
        pn_space: Space,
        ranges: &[(u64, u64)],
        ack_delay: u64,
        ce_counter: Option<u64>,
    ) {
        let now = i128::from(now);
        let largest_acked = ranges.iter().map(|&(_, last)| last).max().unwrap();
        self.largest_acked_packet[index(pn_space)] =
            Some(match self.largest_acked_packet[index(pn_space)] {
                None => largest_acked,
                Some(largest) => largest.max(largest_acked),
            });
        if pn_space == HANDSHAKE {
            self.has_received_handshake_ack = true;
        }

        // DetectAndRemoveAckedPackets.
        let mut newly_acked_packets = Vec::new();
        for &(first, last) in ranges {
            let numbers: Vec<u64> = self.sent_packets[index(pn_space)]
                .range(first..=last)
                .map(|(&number, _)| number)
                .collect();
            for number in numbers {
                newly_acked_packets
                    .push(self.sent_packets[index(pn_space)].remove(&number).unwrap());
                self.acknowledged[index(pn_space)].insert(number);
            }
        }
        newly_acked_packets.sort_by_key(|packet| packet.packet_number);
        // Nothing to do if there are no newly acked packets.
        let Some(largest_newly_acked) = newly_acked_packets.last().copied() else {
            return;
        };
        for packet in &newly_acked_packets {
            self.told.push(Gave::Acked {
                space: pn_space,
                number: packet.packet_number,
            });
        }

        // Update the RTT if the largest acknowledged is newly acked and
        // at least one ack-eliciting was newly acked.
        if largest_newly_acked.packet_number == largest_acked
            && newly_acked_packets
                .iter()
                .any(|packet| packet.ack_eliciting)
        {
            self.latest_rtt = now - largest_newly_acked.time_sent;
            self.update_rtt(now, i128::from(ack_delay));
        }

        // Process ECN information if present.
        if let Some(ce_counter) = ce_counter {
            // B.7.
            if ce_counter > self.ecn_ce_counters[index(pn_space)] {
                self.ecn_ce_counters[index(pn_space)] = ce_counter;
                self.marks += 1;
                self.on_congestion_event(now, largest_newly_acked.time_sent);
            }
        }

        let lost_packets = self.detect_and_remove_lost_packets(now, pn_space);
        if !lost_packets.is_empty() {
            self.on_packets_lost(now, pn_space, &lost_packets);
        }
        // B.5 OnPacketsAcked.
        for packet in &newly_acked_packets {
            self.on_packet_acked(packet);
        }

        // Reset pto_count unless the client is unsure if the server has
        // validated the client's address.
        if self.peer_completed_address_validation() {
            self.pto_count = 0;
        }
        self.set_loss_detection_timer(now);
    }

    fn update_rtt(&mut self, now: i128, mut ack_delay: i128) {
        if self.first_rtt_sample.is_none() {
            self.min_rtt = self.latest_rtt;
            self.smoothed_rtt = self.latest_rtt;
            self.rttvar = self.latest_rtt / 2;
            self.first_rtt_sample = Some(now);
            return;
        }
        // min_rtt ignores acknowledgment delay.
        self.min_rtt = self.min_rtt.min(self.latest_rtt);
        // Limit ack_delay by max_ack_delay after handshake confirmation.
        if self.handshake_confirmed {
            ack_delay = ack_delay.min(self.max_ack_delay);
        }
        // Adjust for acknowledgment delay if plausible.
        let mut adjusted_rtt = self.latest_rtt;
        if self.latest_rtt >= self.min_rtt + ack_delay {
            adjusted_rtt = self.latest_rtt - ack_delay;
        }
        self.rttvar = (3 * self.rttvar + (self.smoothed_rtt - adjusted_rtt).abs()) / 4;
        self.smoothed_rtt = (7 * self.smoothed_rtt + adjusted_rtt) / 8;
    }

    // A.8.

    fn get_loss_time_and_space(&self) -> (Option<i128>, Space) {
        let mut time = self.loss_time[index(INITIAL)];
        let mut space = INITIAL;
        for pn_space in [HANDSHAKE, APPLICATION_DATA] {
            if let Some(candidate) = self.loss_time[index(pn_space)]
                && time.is_none_or(|time| candidate < time)
            {
                time = Some(candidate);
                space = pn_space;
            }
        }
        (time, space)
    }

    fn ack_eliciting_in_flight(&self, pn_space: Space) -> bool {
        self.sent_packets[index(pn_space)]
            .values()
            .any(|packet| packet.ack_eliciting && packet.in_flight)
    }

    fn get_pto_time_and_space(&self, now: i128) -> (Option<i128>, Space) {
        let backoff = 1i128 << self.pto_count.min(100);
        let mut duration = (self.smoothed_rtt + (4 * self.rttvar).max(K_GRANULARITY)) * backoff;
        // Anti-deadlock PTO starts from the current time.
        if !SPACES
            .iter()
            .any(|&space| self.ack_eliciting_in_flight(space))
        {
            return if self.has_handshake_keys {
                (Some(now + duration), HANDSHAKE)
            } else {
                (Some(now + duration), INITIAL)
            };
        }
        let mut pto_timeout = None;
        let mut pto_space = INITIAL;
        for space in SPACES {
            if !self.ack_eliciting_in_flight(space) {
                continue;
            }
            if space == APPLICATION_DATA {
                // Skip Application Data until handshake confirmed.
                if !self.handshake_confirmed {
                    return (pto_timeout, pto_space);
                }
                // Include max_ack_delay and backoff for Application Data.
                duration += self.max_ack_delay * backoff;
            }
            let t = self.time_of_last_ack_eliciting_packet[index(space)] + duration;
            if pto_timeout.is_none_or(|timeout| t < timeout) {
                pto_timeout = Some(t);
                pto_space = space;
            }
        }
        (pto_timeout, pto_space)
    }

    fn peer_completed_address_validation(&self) -> bool {
        // Assume clients validate the server's address implicitly.
        if self.server {
            return true;
        }
        // Servers complete address validation when a protected packet is
        // received.
        self.has_received_handshake_ack || self.handshake_confirmed
    }

    fn set_loss_detection_timer(&mut self, now: i128) {
        let (earliest_loss_time, _) = self.get_loss_time_and_space();
        if earliest_loss_time.is_some() {
            // Time threshold loss detection.
            self.loss_detection_timer = earliest_loss_time;
            return;
        }
        if self.at_anti_amplification_limit {
            // The server's timer is not set if nothing can be sent.
            self.loss_detection_timer = None;
            return;
        }
        if !SPACES
            .iter()
            .any(|&space| self.ack_eliciting_in_flight(space))
            && self.peer_completed_address_validation()
        {
            // There is nothing to detect lost, so no timer is set.
            self.loss_detection_timer = None;
            return;
        }
        let (timeout, _) = self.get_pto_time_and_space(now);
        self.loss_detection_timer = timeout;
    }

    /// A.9.
    pub fn on_loss_detection_timeout(&mut self, now: u64) {
        let now = i128::from(now);
        let (earliest_loss_time, pn_space) = self.get_loss_time_and_space();
        if earliest_loss_time.is_some() {
            // Time threshold loss detection.
            let lost_packets = self.detect_and_remove_lost_packets(now, pn_space);
            self.late += lost_packets.len() as u64;
            self.on_packets_lost(now, pn_space, &lost_packets);
            self.set_loss_detection_timer(now);
            return;
        }
        if !SPACES
            .iter()
            .any(|&space| self.ack_eliciting_in_flight(space))
        {
            // The client sends an anti-deadlock packet.
            if self.has_handshake_keys {
                self.told.push(Gave::Probe(HANDSHAKE));
            } else {
                self.told.push(Gave::Probe(INITIAL));
            }
        } else {
            // PTO.
            let (_, pn_space) = self.get_pto_time_and_space(now);
            self.told.push(Gave::Probe(pn_space));
        }
        self.pto_count += 1;
        self.set_loss_detection_timer(now);
    }

    /// A.10.
    fn detect_and_remove_lost_packets(&mut self, now: i128, pn_space: Space) -> Vec<SentPacket> {
        let largest_acked = self.largest_acked_packet[index(pn_space)].unwrap();
        self.loss_time[index(pn_space)] = None;
        let mut lost_packets = Vec::new();
        // kTimeThreshold is 9/8.
        let mut loss_delay = 9 * self.latest_rtt.max(self.smoothed_rtt) / 8;
        // Minimum time of kGranularity before packets are deemed lost.
        loss_delay = loss_delay.max(K_GRANULARITY);
        // Packets sent before this time are deemed lost.
        let lost_send_time = now - loss_delay;
        let unacked: Vec<SentPacket> = self.sent_packets[index(pn_space)]
            .values()
            .copied()
            .collect();
        for unacked in unacked {
            if unacked.packet_number > largest_acked {
                continue;
            }
            // Mark packet as lost, or set time when it should be marked.
            if unacked.time_sent <= lost_send_time
                || largest_acked >= unacked.packet_number + K_PACKET_THRESHOLD
            {
                self.sent_packets[index(pn_space)].remove(&unacked.packet_number);
                lost_packets.push(unacked);
            } else {
                let at = unacked.time_sent + loss_delay;
                self.loss_time[index(pn_space)] = Some(match self.loss_time[index(pn_space)] {
                    None => at,
                    Some(time) => time.min(at),
                });
            }
        }
        lost_packets
    }

    /// A.11.
    pub fn on_packet_number_space_discarded(&mut self, now: u64, pn_space: Space) {
        assert!(pn_space != APPLICATION_DATA);
        // B.9 RemoveFromBytesInFlight.
        for packet in self.sent_packets[index(pn_space)].values() {
            if packet.in_flight {
                self.bytes_in_flight -= packet.sent_bytes;
            }
        }
        self.sent_packets[index(pn_space)].clear();
        // Reset the loss detection and PTO timer.
        self.time_of_last_ack_eliciting_packet[index(pn_space)] = 0;
        self.loss_time[index(pn_space)] = None;
        self.pto_count = 0;
        self.set_loss_detection_timer(i128::from(now));
    }

    // Appendix B.

    fn in_congestion_recovery(&self, sent_time: i128) -> bool {
        self.congestion_recovery_start_time
            .is_some_and(|start| sent_time <= start)
    }

    /// B.5.
    fn on_packet_acked(&mut self, acked_packet: &SentPacket) {
        if !acked_packet.in_flight {
            return;
        }
        // Remove from bytes_in_flight.
        self.bytes_in_flight -= acked_packet.sent_bytes;
        // Do not increase congestion_window if application limited or
        // flow control limited.
        if self.app_or_flow_control_limited {
            return;
        }
        // Do not increase congestion window in recovery period.
        if self.in_congestion_recovery(acked_packet.time_sent) {
            return;
        }
        if self
            .ssthresh
            .is_none_or(|ssthresh| self.congestion_window < ssthresh)
        {
            // Slow start.
            self.congestion_window += acked_packet.sent_bytes;
        } else {
            // Congestion avoidance.
            self.congestion_window +=
                self.max_datagram_size * acked_packet.sent_bytes / self.congestion_window;
        }
    }

    /// B.6.
    fn on_congestion_event(&mut self, now: i128, sent_time: i128) {
        // No reaction if already in a recovery period.
        if self.in_congestion_recovery(sent_time) {
            return;
        }
        // Enter recovery period.
        self.congestion_recovery_start_time = Some(now);
        // kLossReductionFactor is 0.5.
        let ssthresh = self.congestion_window / 2;
        self.ssthresh = Some(ssthresh);
        self.congestion_window = ssthresh.max(self.k_minimum_window());
        self.reductions += 1;
    }

    /// B.8.
    fn on_packets_lost(&mut self, now: i128, pn_space: Space, lost_packets: &[SentPacket]) {
        let mut sent_time_of_last_loss = None;
        // Remove lost packets from bytes_in_flight.
        for lost_packet in lost_packets {
            self.told.push(Gave::Lost {
                space: pn_space,
                number: lost_packet.packet_number,
            });
            if lost_packet.in_flight {
                self.bytes_in_flight -= lost_packet.sent_bytes;
                sent_time_of_last_loss = sent_time_of_last_loss.max(Some(lost_packet.time_sent));
            }
        }
        // Congestion event if in-flight packets were lost.
        if let Some(sent_time) = sent_time_of_last_loss {
            self.on_congestion_event(now, sent_time);
        }
        // Reset the congestion window if the loss of these packets
        // indicates persistent congestion. Only consider packets sent
        // after getting an RTT sample.
        let Some(first_rtt_sample) = self.first_rtt_sample else {
            return;
        };
        let pc_lost: Vec<SentPacket> = lost_packets
            .iter()
            .filter(|lost| lost.time_sent > first_rtt_sample)
            .copied()
            .collect();
        if self.in_persistent_congestion(pn_space, &pc_lost) {
            self.congestion_window = self.k_minimum_window();
            self.congestion_recovery_start_time = None;
            self.persistent += 1;
        }
    }

    /// Section 7.6.
    fn in_persistent_congestion(&self, pn_space: Space, lost: &[SentPacket]) -> bool {
        let duration =
            (self.smoothed_rtt + (4 * self.rttvar).max(K_GRANULARITY) + self.max_ack_delay)
                * K_PERSISTENT_CONGESTION_THRESHOLD;
        for first in lost.iter().filter(|packet| packet.ack_eliciting) {
            for second in lost.iter().filter(|packet| packet.ack_eliciting) {
                if second.packet_number <= first.packet_number {
                    continue;
                }
                let acknowledged_between = self.acknowledged[index(pn_space)]
                    .range(first.packet_number..second.packet_number)
                    .next()
                    .is_some();
                if second.time_sent - first.time_sent > duration && !acknowledged_between {
                    return true;
                }
            }
        }
        false
    }
}
