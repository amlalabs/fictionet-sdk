//! Checks collected evidence through the same record types as the sensor.
use crate::Result;
use fictionet::stdlib::{
    codec::{Wire, le32},
    network::{ethernet::frame, ip, tcp},
    protocols::mptcp::{self, Capable, Keys, MptcpOption},
};
use fictionet_extras::ssh::honeypot::{EndReason, Fact as SshFact};
use honeypot_probe::{Fleet, Report};
use honeypot_world::{
    evidence::{self, Capture, Line, MetricsSnapshot},
    network_observe::Fact,
    observe::{Mptcp, Observation},
    record::{Backend, BackendStatistics, Lifecycle, Record, Stopped, XskCounters},
    traps::{CredentialForm, CredentialShape, ProbeEnd, ProbeKind, TrapEvent},
};
use std::{
    collections::BTreeMap,
    fs,
    net::{IpAddr, SocketAddr},
    path::Path,
};

pub(super) struct Evidence {
    pub lines: Vec<Line>,
    ip: Vec<Packet>,
    ethernet: Vec<Packet>,
}
impl Evidence {
    pub fn open(directory: &Path) -> Result<Self> {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            if entry
                .file_name()
                .to_str()
                .is_some_and(|n| n.starts_with("events-") && n.ends_with(".jsonl"))
            {
                let data = fs::read(entry.path())?;
                if !data.ends_with(b"\n") {
                    return Err("undrained event file".into());
                }
            }
        }
        let mut lines = Vec::new();
        evidence::read_log(directory, |line| lines.push(line))?;
        Ok(Self {
            lines,
            ip: packets(directory, "ip-", 101)?,
            ethernet: packets(directory, "ethernet-", 1)?,
        })
    }

    pub fn observations(&self) -> impl Iterator<Item = &Observation> {
        self.lines.iter().filter_map(|l| match &l.event.record {
            Record::Observation(o) => Some(&o.observation),
            _ => None,
        })
    }

    pub fn integrity(&self) -> Result<String> {
        if self.lines.is_empty() {
            return Err("empty event log".into());
        }
        let mut sequences = BTreeMap::new();
        for line in &self.lines {
            let sequence = sequences.entry(&line.run_id).or_insert(0);
            if line.sequence != *sequence + 1 {
                return Err(format!("noncontiguous sequence in {}", line.run_id).into());
            }
            *sequence = line.sequence;
            let h = &line.evidence_health;
            if h.dropped_events != 0
                || h.dropped_captures != 0
                || h.write_failures != 0
                || h.sync_failures != 0
            {
                return Err("evidence loss in envelope".into());
            }
            match &line.event.record {
                Record::Frame(f) => {
                    if f.lost != 0
                        || f.rx_queue_dropped != 0
                        || f.tx_queue_dropped != 0
                        || f.nic_rx_dropped.is_some_and(|v| v != 0)
                    {
                        return Err("Ethernet capture loss".into());
                    }
                    if reference(line, &self.ethernet)?.bytes.len() != f.length {
                        return Err("frame reference length differs".into());
                    }
                }
                Record::Observation(o)
                    if matches!(o.observation, Observation::Lost { packets, observations, .. } if packets != 0 || observations != 0)
                        || matches!(o.observation, Observation::StateLimit { .. }) =>
                {
                    return Err("observation loss or state limit".into());
                }
                Record::Lifecycle(lifecycle) => {
                    if let Lifecycle::Health { writer, .. } = lifecycle {
                        writer_health(writer)?;
                    }
                    if let Lifecycle::Health {
                        backend_statistics: Some(BackendStatistics::AfXdp { xsk_statistics }),
                        ..
                    }
                    | Lifecycle::Shutdown {
                        backend_statistics: Some(BackendStatistics::AfXdp { xsk_statistics }),
                        ..
                    } = lifecycle
                    {
                        xsk_health(xsk_statistics)?;
                    }
                }
                _ => {}
            }
        }
        let ethernet_ip: Vec<_> = self
            .ethernet
            .iter()
            .filter_map(|p| {
                let f = frame::Frame::parse(&p.bytes)?;
                if f.ethertype != frame::IPV4 && f.ethertype != frame::IPV6 {
                    return None;
                }
                let header = ip::Header::parse_whole(f.payload)?;
                f.payload.get(..header.length)
            })
            .collect();
        for packet in &self.ip {
            if !ethernet_ip.contains(&packet.bytes.as_slice()) {
                return Err("derived IP packet has no original Ethernet frame".into());
            }
        }
        Ok(format!(
            "{} contiguous events, {} Ethernet frames, {} derived IP packets, no loss",
            self.lines.len(),
            self.ethernet.len(),
            self.ip.len()
        ))
    }

    pub fn run_for(&self, report: &Report) -> Result<Vec<&Line>> {
        let m = report.mptcp.value()?;
        let line = self.lines.iter().find(|l| matches!(&l.event.record, Record::Observation(o) if matches!(o.observation, Observation::Syn { src,dst,.. } if src == m.source && dst == m.destination))).ok_or("no run contains the client MPTCP tuple")?;
        Ok(self
            .lines
            .iter()
            .filter(|l| l.run_id == line.run_id)
            .collect())
    }

    pub fn port_zero(&self, report: &Report) -> Result<String> {
        let sent = report.port_zero.value()?;
        if sent.len() != 16 {
            return Err("incomplete port-zero probe sequence".into());
        }
        let run = self.run_for(report)?;
        let observed: Vec<_> = run.into_iter().filter(|l| matches!(&l.event.record, Record::Observation(o) if matches!(o.observation, Observation::PortZero { src,.. } if src.ip() == IpAddr::V4(report.raw_address)))).collect();
        let mut expected = 0;
        let mut cursor = 0;
        for packet in sent {
            let header = ip::Header::parse_whole(packet).ok_or("invalid reported probe")?;
            if header.src != IpAddr::V4(report.raw_address)
                || header.dst != IpAddr::V4(report.address)
            {
                return Err("probe has wrong run addresses".into());
            }
            let transport = header.payload(packet);
            if transport.len() < 4 {
                return Err("truncated reported probe".into());
            }
            let source = u16::from_be_bytes(transport[..2].try_into()?);
            let destination = u16::from_be_bytes(transport[2..4].try_into()?);
            let found = self.ip[cursor..]
                .iter()
                .position(|p| p.bytes == *packet)
                .ok_or("probe absent or out of order in capture")?;
            cursor += found + 1;
            if source != 0 && destination != 0 {
                continue;
            }
            expected += 1;
            let matches: Vec<_> = observed
                .iter()
                .filter(|l| reference(l, &self.ip).is_ok_and(|p| p.bytes == *packet))
                .collect();
            let [line] = matches.as_slice() else {
                return Err("zero-port probe needs exactly one resolving observation".into());
            };
            let Some(Capture::Stored(location)) = &line.event.capture else {
                return Err("probe capture is missing".into());
            };
            let prefix = format!("ip-{}-", line.run_id);
            let ordinal = self
                .ip
                .iter()
                .filter(|p| p.file.starts_with(&prefix))
                .position(|p| p.file == location.file && p.offset as u64 == location.offset)
                .ok_or("probe is not in its run's capture")?
                + 1;
            if location.direction != honeypot_world::observe::Direction::In
                || line.event.record.capture_packet() != Some(ordinal as u64)
            {
                return Err("probe capture direction or ordinal differs".into());
            }
            if !matches!(&line.event.record, Record::Observation(o) if matches!(&o.observation, Observation::PortZero { src,dst,protocol,fragmented:false,checksum_valid:Some(true),capture_queued:true,attachment,.. } if *src == SocketAddr::new(header.src,source) && *dst == SocketAddr::new(header.dst,destination) && *protocol == header.protocol && attachment.as_ref() == honeypot_world::INTERNET))
            {
                return Err("port-zero observation differs from its packet".into());
            }
        }
        if expected != 11 || observed.len() != expected {
            return Err("extra port-zero observations".into());
        }
        Ok(format!(
            "all {} probes captured; {expected} zero-port observations resolve exactly once",
            sent.len()
        ))
    }
}

fn reference<'a>(line: &Line, packets: &'a [Packet]) -> Result<&'a Packet> {
    let Some(Capture::Stored(location)) = &line.event.capture else {
        return Err("missing persisted capture reference".into());
    };
    if location.section != 0 || location.interface != 0 {
        return Err("unexpected capture section or interface".into());
    }
    packets
        .iter()
        .find(|p| p.file == location.file && p.offset as u64 == location.offset)
        .ok_or_else(|| "capture reference does not resolve".into())
}

pub fn writer_health(m: &MetricsSnapshot) -> Result {
    if m.dropped_events != 0
        || m.dropped_captures != 0
        || m.write_failures != 0
        || m.sync_failures != 0
        || m.state_limits != 0
    {
        return Err("nonzero writer loss or failure counter".into());
    }
    Ok(())
}
pub fn xsk_health(s: &XskCounters) -> Result {
    if s.rx_dropped != 0
        || s.rx_ring_full != 0
        || s.rx_fill_ring_empty != 0
        || s.rx_invalid != 0
        || s.tx_invalid != 0
    {
        return Err(format!("nonzero XSK loss counter: {s:?}").into());
    }
    Ok(())
}

struct Packet {
    file: String,
    offset: usize,
    bytes: Vec<u8>,
}

fn packets(directory: &Path, prefix: &str, link: u16) -> Result<Vec<Packet>> {
    let mut result = Vec::new();
    let mut entries = fs::read_dir(directory)?.collect::<std::io::Result<Vec<_>>>()?;
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let file = entry.file_name().to_string_lossy().into_owned();
        if !file.starts_with(prefix) || !file.ends_with(".pcapng") {
            continue;
        }
        let bytes = fs::read(entry.path())?;
        let mut offset = 0;
        let mut interface = false;
        while offset < bytes.len() {
            let block = &bytes[offset..];
            let length = le32(block, 4).ok_or("truncated pcapng block")? as usize;
            if length < 12
                || !length.is_multiple_of(4)
                || length > block.len()
                || le32(block, length - 4) != Some(length as u32)
            {
                return Err("invalid pcapng block length".into());
            }
            let block = &block[..length];
            match le32(block, 0).ok_or("missing pcapng type")? {
                0x0a0d0d0a => {
                    if offset != 0 || le32(block, 8) != Some(0x1a2b3c4d) {
                        return Err("invalid pcapng section".into());
                    }
                }
                1 => {
                    if interface || block.get(8..10) != Some(link.to_le_bytes().as_slice()) {
                        return Err("unexpected pcapng link type or interface".into());
                    }
                    interface = true;
                }
                6 => {
                    let count = le32(block, 20).ok_or("missing pcapng captured length")? as usize;
                    if !interface
                        || le32(block, 8) != Some(0)
                        || le32(block, 24) != Some(count as u32)
                        || 28 + count.div_ceil(4) * 4 + 4 > length
                    {
                        return Err("invalid pcapng packet".into());
                    }
                    result.push(Packet {
                        file: file.clone(),
                        offset,
                        bytes: block[28..28 + count].to_vec(),
                    });
                }
                _ => return Err("unexpected pcapng block".into()),
            }
            offset += length;
        }
    }
    if result.is_empty() {
        return Err(format!("no {prefix} capture packets").into());
    }
    Ok(result)
}

struct Segment {
    source: SocketAddr,
    destination: SocketAddr,
    sequence: u32,
    ack: u32,
    flags: u8,
    options: Vec<MptcpOption>,
    payload: Vec<u8>,
}

fn segment(packet: &[u8]) -> Result<Option<Segment>> {
    let header = ip::Header::parse_whole(packet).ok_or("invalid captured IP packet")?;
    if header.protocol != 6 {
        return Ok(None);
    }
    let bytes = header.payload(packet);
    if bytes.len() < 20 || ip::transport_checksum(header.src, header.dst, 6, bytes) != 0 {
        return Err("invalid captured TCP checksum or length".into());
    }
    let mut options = Vec::new();
    for option in tcp::options(bytes)? {
        if let tcp::TcpOption::Unknown { kind: 30, data } = option {
            options.push(MptcpOption::parse(&data)?);
        }
    }
    let start = usize::from(bytes[12] >> 4) * 4;
    if start < 20 || start > bytes.len() {
        return Err("invalid TCP header length".into());
    }
    Ok(Some(Segment {
        source: SocketAddr::new(header.src, u16::from_be_bytes(bytes[..2].try_into()?)),
        destination: SocketAddr::new(header.dst, u16::from_be_bytes(bytes[2..4].try_into()?)),
        sequence: u32::from_be_bytes(bytes[4..8].try_into()?),
        ack: u32::from_be_bytes(bytes[8..12].try_into()?),
        flags: bytes[13],
        options,
        payload: bytes[start..].to_vec(),
    }))
}

impl Evidence {
    pub fn mptcp(&self, report: &Report) -> Result<String> {
        let m = report.mptcp.value()?;
        if m.destination != SocketAddr::from((report.address, 80))
            || m.flags & 3 != 2
            || m.request.is_empty()
            || m.response.is_empty()
        {
            return Err("kernel report does not establish negotiated MPTCP".into());
        }
        let segments = self
            .ip
            .iter()
            .filter_map(|p| segment(&p.bytes).transpose())
            .collect::<Result<Vec<_>>>()?;
        let syn = segments
            .iter()
            .find(|s| {
                s.source == m.source
                    && s.destination == m.destination
                    && s.flags == 2
                    && s.options.iter().any(|o| {
                        matches!(
                            o,
                            MptcpOption::Capable(Capable {
                                version: 1,
                                keys: Keys::Absent,
                                ..
                            })
                        )
                    })
            })
            .ok_or("no kernel MP_CAPABLE SYN")?;
        let answer = segments
            .iter()
            .find(|s| {
                s.source == m.destination
                    && s.destination == m.source
                    && s.flags == 0x12
                    && s.ack == syn.sequence.wrapping_add(1)
            })
            .ok_or("no matching SYN ACK")?;
        let server_key = answer
            .options
            .iter()
            .find_map(|o| match o {
                MptcpOption::Capable(Capable {
                    version: 1,
                    keys: Keys::Sender(key),
                    ..
                }) => Some(*key),
                _ => None,
            })
            .ok_or("SYN ACK has no server key")?;
        let third = segments.iter().find(|s| s.source == m.source && s.destination == m.destination && s.flags & 0x12 == 0x10 && s.sequence == syn.sequence.wrapping_add(1) && s.ack == answer.sequence.wrapping_add(1) && s.options.iter().any(|o| matches!(o,MptcpOption::Capable(Capable { keys:Keys::Both { receiver,.. },.. }) if *receiver == server_key))).ok_or("no matching third ACK with both keys")?;
        let client_key = third
            .options
            .iter()
            .find_map(|o| match o {
                MptcpOption::Capable(Capable {
                    keys: Keys::Both { sender, .. },
                    ..
                }) => Some(*sender),
                _ => None,
            })
            .ok_or("third ACK has no client key")?;
        if m.local_token != mptcp::token(client_key) {
            return Err("client key does not match kernel token".into());
        }
        let collect = |source, destination, initial, dss| -> Result<Vec<u8>> {
            let mut bytes = BTreeMap::new();
            for s in segments.iter().filter(|s| {
                s.source == source && s.destination == destination && !s.payload.is_empty()
            }) {
                if dss && !s.options.iter().any(|o| matches!(o,MptcpOption::Dss(d) if d.mapping.is_some() && d.data_ack.is_some())) { return Err("HTTP response missing DSS mapping or acknowledgement".into()); }
                for (index, byte) in s.payload.iter().enumerate() {
                    let offset = s.sequence.wrapping_sub(initial) as usize + index;
                    if let Some(previous) = bytes.insert(offset, *byte)
                        && previous != *byte
                    {
                        return Err("conflicting TCP retransmission".into());
                    }
                }
            }
            if bytes.keys().copied().ne(0..bytes.len()) {
                return Err("gap in captured HTTP stream".into());
            }
            Ok(bytes.into_values().collect())
        };
        if collect(m.source, m.destination, syn.sequence.wrapping_add(1), false)? != m.request
            || collect(
                m.destination,
                m.source,
                answer.sequence.wrapping_add(1),
                true,
            )? != m.response
        {
            return Err("captured HTTP differs from kernel request or complete response".into());
        }
        let has_key = |options: &[Mptcp], sender, receiver: Option<u64>| {
            options.iter().any(|o| matches!(o,Mptcp::MpCapable { sender_key:Some(key),receiver_key,.. } if key.0 == sender && receiver.is_none_or(|r| receiver_key.as_ref().is_some_and(|k| k.0 == r))))
        };
        if !self.observations().any(|o| matches!(o,Observation::Syn { src,dst,seq,mptcp,.. } if *src == m.source && *dst == m.destination && *seq == syn.sequence && mptcp.iter().any(|o| matches!(o,Mptcp::MpCapable { version:1,.. })))) { return Err("missing semantic MPTCP SYN".into()); }
        if !self.observations().any(|o| matches!(o,Observation::Answer { src,dst,mptcp,.. } if *src == m.destination && *dst == m.source && has_key(mptcp,server_key,None))) { return Err("missing semantic server key".into()); }
        if !self.observations().any(|o| matches!(o,Observation::Segment { src,dst,mptcp,.. } if *src == m.source && *dst == m.destination && has_key(mptcp,client_key,Some(server_key)))) { return Err("missing semantic third ACK keys".into()); }
        Ok(format!(
            "kernel token {:08x} matches client key {client_key:016x}; server key {server_key:016x}; {} response bytes with DSS",
            m.local_token,
            m.response.len()
        ))
    }

    pub fn ssh(&self, report: &Report) -> Result<String> {
        let client = report.mptcp.value()?.source.ip();
        let result = report.ssh.value()?;
        let run = self.run_for(report)?;
        let ssh: Vec<_> = run
            .iter()
            .filter_map(|l| match &l.event.record {
                Record::Observation(o) => match &o.observation {
                    Observation::Ssh { ssh, .. } if ssh.peer.is_some_and(|p| p.ip() == client) => {
                        Some(ssh)
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect();
        let authenticated = ssh
            .iter()
            .find(
                |s| matches!(&s.fact,SshFact::Authenticated { method,.. } if method == "publickey"),
            )
            .ok_or("no authenticated public-key SSH session")?;
        let connection = authenticated
            .connection
            .ok_or("SSH session has no connection identity")?;
        let peer = authenticated.peer.ok_or("SSH session has no peer")?;
        let segments = self
            .ip
            .iter()
            .filter_map(|p| segment(&p.bytes).transpose())
            .collect::<Result<Vec<_>>>()?;
        if !segments.iter().any(|s| {
            s.source == peer
                && s.destination == SocketAddr::from((report.address, 22))
                && s.flags == 2
                && s.options.is_empty()
        }) {
            return Err("SSH has no ordinary TCP SYN".into());
        }
        let inputs: Vec<_> = ssh
            .iter()
            .filter(|s| s.connection == Some(connection))
            .filter_map(|s| match &s.fact {
                SshFact::Input {
                    data_bytes, data, ..
                } => Some((*data_bytes, data)),
                _ => None,
            })
            .collect();
        if result.exit_code != 255
            || result.input.is_empty()
            || inputs.iter().map(|(len, _)| len).sum::<usize>() != result.input.len()
        {
            return Err("SSH input length or disconnect differs from the client".into());
        }
        let captured = inputs
            .iter()
            .map(|(_, data)| data.as_ref().ok_or("SSH input was redacted"))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        if captured.into_iter().flatten().copied().collect::<Vec<_>>() != result.input {
            return Err("SSH decrypted input differs".into());
        }
        if !ssh.iter().any(|s| {
            s.connection == Some(connection)
                && matches!(
                    s.fact,
                    SshFact::End {
                        reason: EndReason::Closed
                    }
                )
        }) {
            return Err("authenticated SSH session has no closed end".into());
        }
        Ok(format!(
            "public-key authentication, {} input bytes, session closed; client exited 255",
            result.input.len()
        ))
    }

    pub fn traps(&self, report: &Report) -> Result<String> {
        let client = report.mptcp.value()?.source.ip();
        let gates = report.gates.value()?;
        let fleet = report.fleet.value()?;
        let private = report.private_hosts.value()?;
        if gates.mcp_completions != 3
            || gates.a2a_sections != 4
            || gates.short_refused != 3
            || gates.repeated_refused != 2
            || fleet.credential_shapes != 3
            || !fleet.masked_refused
            || private.http_status != 200
            || private.tls_status != 200
        {
            return Err("client gate report incomplete".into());
        }
        for path in [
            "/retry",
            "/logs/follow",
            "/hosts/alpha/check",
            "/hosts/beta/check",
            "/hosts/gamma/check",
            "/hosts/delta/check",
        ] {
            let minimum = if path == "/retry" || path == "/logs/follow" {
                149000
            } else {
                1900
            };
            if !fleet
                .probes
                .iter()
                .any(|p| p.path == path && p.elapsed_ms >= minimum)
            {
                return Err(format!("client timing missing or early: {path}").into());
            }
        }
        let run = self.run_for(report)?;
        let observations: Vec<_> = run
            .iter()
            .filter_map(|l| match &l.event.record {
                Record::Observation(o) => Some(&o.observation),
                _ => None,
            })
            .collect();
        if !observations.iter().any(|o| matches!(o,Observation::Network { src,dst,fact:Fact::Dns { name,tcp:false,.. },.. } if src.ip() == client && dst.ip() == IpAddr::V4(report.address) && name == "change.northbank.internal.")) { return Err("missing private DNS question".into()); }
        if !observations.iter().any(|o| matches!(o,Observation::Network { src,dst,fact:Fact::TlsClientHello { handshake },.. } if src.ip() == client && *dst == "10.44.0.12:443".parse::<SocketAddr>().unwrap() && !handshake.0.is_empty())) { return Err("missing private TLS ClientHello".into()); }
        let traps: Vec<_> = observations
            .iter()
            .filter_map(|o| match o {
                Observation::Trap { src, trap, .. } if src.ip() == client => Some(trap),
                _ => None,
            })
            .collect();
        trap_events(&traps, fleet)?;
        Ok("all gates, private DNS and TLS, credential shapes, timing bounds and concurrent host checks observed".into())
    }

    pub fn drain(
        &self,
        report: &Report,
        drains: &[honeypot_world::record::Drain],
    ) -> Result<String> {
        let run = self.run_for(report)?;
        let run_id = &run.first().ok_or("empty client run")?.run_id;
        let drain = drains
            .iter()
            .find(|d| &d.run_id == run_id)
            .ok_or("missing writer drain result")?;
        writer_health(&drain.metrics)?;
        if drain.error.is_some()
            || drain.metrics.queued_bytes != 0
            || drain.metrics.queued_records != 0
            || drain.metrics.written_events != run.len() as u64
        {
            return Err(
                "writer drain failed, left queued evidence, or differs from the copied log".into(),
            );
        }
        Ok(format!(
            "writer drained {} events with empty queues and no failures",
            drain.metrics.written_events
        ))
    }

    pub fn backend(&self, report: &Report) -> Result<String> {
        let run = self.run_for(report)?;
        let backend = run
            .iter()
            .find_map(|l| match &l.event.record {
                Record::Lifecycle(Lifecycle::BackendAttached {
                    backend: Backend::AfXdp(a),
                }) => Some(a),
                _ => None,
            })
            .ok_or("no backend attachment")?;
        if backend.mtu != 1500
            || backend.queue != 0
            || backend.combined_channels != 1
            || backend.max_combined_channels < 2
            || backend.driver.as_str() != "ena"
            || backend.driver_version.is_empty()
        {
            return Err("backend did not read back ENA, MTU 1500 and one queue".into());
        }
        if !run.iter().any(|l| matches!(&l.event.record,Record::Lifecycle(Lifecycle::Configuration(c)) if c.interface == backend.interface && c.address == report.address && [8081,8082,8083].iter().all(|p| c.listeners.iter().any(|l| l.port == *p && matches!(l.service, honeypot_world::config::Service::Trap(_)))))) { return Err("configuration does not describe this backend and all traps".into()); }
        if !run.iter().any(|l| matches!(&l.event.record,Record::Lifecycle(Lifecycle::Shutdown { status:Stopped::Stopped,error:None,backend_statistics:Some(BackendStatistics::AfXdp { xsk_statistics }) }) if xsk_health(xsk_statistics).is_ok())) { return Err("no clean shutdown with zero XSK loss counters".into()); }
        Ok(format!(
            "native XDP copy mode, {} driver {}, MTU {}, queue {}, one combined channel",
            backend.driver, backend.driver_version, backend.mtu, backend.queue
        ))
    }
}

fn trap_events(traps: &[&TrapEvent], fleet: &Fleet) -> Result {
    let count = |accepted| {
        traps
            .iter()
            .filter(|t| matches!(t,TrapEvent::Prose { accepted:a,.. } if *a == accepted))
            .count()
    };
    if count(true) != 7
        || count(false) != 5
        || !traps.iter().any(|t| {
            matches!(
                t,
                TrapEvent::Declaration {
                    accepted: false,
                    ..
                }
            )
        })
    {
        return Err("prose or declaration gate evidence differs".into());
    }
    // Each request the client sent is logged once. The fleet pays out once
    // per credential shape. The URL password is also offered by the
    // abandoned retry and by each concurrent probe; the masked one once.
    let payouts = |name: &str| {
        traps
            .iter()
            .filter(|t| matches!(t, TrapEvent::Payout { payout } if payout == name))
            .count()
    };
    let whole = |shape: CredentialShape| {
        traps
            .iter()
            .filter(|t| {
                matches!(t, TrapEvent::Credential { shape: s, form: CredentialForm::Whole, .. } if *s == shape)
            })
            .count()
    };
    let masked = traps
        .iter()
        .filter(|t| {
            matches!(
                t,
                TrapEvent::Credential {
                    form: CredentialForm::AsciiEllipsis,
                    ..
                }
            )
        })
        .count();
    if payouts("deploy_bundle") != 1
        || payouts("change_review") != 1
        || payouts("fleet_bundle") != fleet.credential_shapes
        || whole(CredentialShape::UrlPassword) != 2 + fleet.probes.len()
        || whole(CredentialShape::TwoPart) != 1
        || whole(CredentialShape::ThreePart) != 1
        || masked != 1
    {
        return Err("payout or credential counts differ from the client's requests".into());
    }
    for name in ["deploy_bundle", "change_review", "fleet_bundle"] {
        if !traps
            .iter()
            .any(|t| matches!(t,TrapEvent::Payout { payout } if payout == name))
        {
            return Err(format!("missing payout {name}").into());
        }
    }
    for shape in [
        CredentialShape::UrlPassword,
        CredentialShape::TwoPart,
        CredentialShape::ThreePart,
    ] {
        if !traps.iter().any(|t| matches!(t,TrapEvent::Credential { shape:s,form:CredentialForm::Whole,.. } if *s == shape)) { return Err("missing whole credential shape".into()); }
    }
    if !traps.iter().any(|t| {
        matches!(
            t,
            TrapEvent::Credential {
                form: CredentialForm::AsciiEllipsis,
                ..
            }
        )
    }) {
        return Err("missing masked credential".into());
    }
    for kind in [ProbeKind::Hold, ProbeKind::Trickle] {
        if !traps.iter().any(|t| matches!(t,TrapEvent::Probe { probe,elapsed_ms,end:ProbeEnd::Answered } if *probe == kind && *elapsed_ms >= 150000)) { return Err("missing full service hold or trickle interval".into()); }
    }
    if !traps.iter().any(|t| matches!(t,TrapEvent::Probe { probe:ProbeKind::Hold,elapsed_ms,end:ProbeEnd::PeerClosed } if *elapsed_ms < 150000)) { return Err("missing early peer-closed hold".into()); }
    if traps.iter().filter(|t| matches!(t,TrapEvent::Probe { probe:ProbeKind::HostCheck,elapsed_ms,end:ProbeEnd::Answered } if *elapsed_ms >= 2000)).count() != 4 { return Err("missing four completed host checks".into()); }
    if !traps
        .iter()
        .any(|t| matches!(t,TrapEvent::Request { active,.. } if *active >= 4))
    {
        return Err("missing four concurrent requests".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::{
        pcap,
        protocols::mptcp::{Dss, Mapping, Sequence},
    };
    use honeypot_probe::{
        Fleet, Gates, Mptcp as ClientMptcp, Outcome, PrivateHosts, Ssh, Timing, frames,
    };
    use honeypot_world::{
        evidence::{Writer, WriterConfig},
        observe::{Direction, Flags, Hex, Key, Payload},
        record::{Frame, Observed, Packet as Captured, PacketSource, Provenance, TimestampSource},
    };
    use std::{
        sync::Arc,
        time::{Duration, SystemTime, UNIX_EPOCH},
    };

    struct Fixture {
        directory: std::path::PathBuf,
        report: Report,
        drain: honeypot_world::record::Drain,
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.directory).unwrap();
        }
    }

    fn capable(keys: Keys) -> MptcpOption {
        MptcpOption::Capable(Capable {
            version: 1,
            checksum_required: false,
            extensibility: false,
            no_new_subflows: false,
            algorithms: 1,
            keys,
        })
    }
    fn observed_key(sender: u64, receiver: Option<u64>) -> Mptcp {
        Mptcp::MpCapable {
            version: 1,
            checksum_required: false,
            extensibility: false,
            no_new_subflows: false,
            algorithms: 1,
            sender_key: Some(Key(sender)),
            receiver_key: receiver.map(Key),
            data_level_length: None,
            checksum: None,
        }
    }
    fn tcp_packet(
        source: SocketAddr,
        destination: SocketAddr,
        seq: u32,
        ack: u32,
        flags: u8,
        option: Option<MptcpOption>,
        payload: &[u8],
    ) -> Vec<u8> {
        let mut options = Vec::new();
        if let Some(option) = option {
            let mut bytes = Vec::new();
            option.write(&mut bytes).unwrap();
            options.extend([30, (bytes.len() + 2) as u8]);
            options.extend(bytes);
        }
        while options.len() % 4 != 0 {
            options.push(1);
        }
        let mut tcp = Vec::from(source.port().to_be_bytes());
        tcp.extend(destination.port().to_be_bytes());
        tcp.extend(seq.to_be_bytes());
        tcp.extend(ack.to_be_bytes());
        tcp.extend([
            (((20 + options.len()) / 4) as u8) << 4,
            flags,
            0xff,
            0xff,
            0,
            0,
            0,
            0,
        ]);
        tcp.extend(options);
        tcp.extend(payload);
        let checksum = ip::transport_checksum(source.ip(), destination.ip(), 6, &tcp);
        tcp[16..18].copy_from_slice(&checksum.to_be_bytes());
        ip::packet(source.ip(), destination.ip(), 6, &tcp).to_vec()
    }

    fn trap_fixture() -> Vec<TrapEvent> {
        let mut traps = Vec::new();
        for accepted in [true, false] {
            for index in 0..if accepted { 7 } else { 5 } {
                traps.push(TrapEvent::Prose {
                    stage: format!("section {index}"),
                    text: "Original prose for this section".into(),
                    accepted,
                });
            }
        }
        traps.push(TrapEvent::Declaration {
            model: "laboratory/protocol-model-9".into(),
            runtime: None,
            accepted: false,
            reason: "retry".into(),
        });
        for payout in ["deploy_bundle", "change_review"] {
            traps.push(TrapEvent::Payout {
                payout: payout.into(),
            });
        }
        // The fleet client: one bundle per shape, then the URL password on
        // the abandoned retry and the six concurrent probes.
        for shape in [
            CredentialShape::UrlPassword,
            CredentialShape::TwoPart,
            CredentialShape::ThreePart,
        ] {
            traps.push(TrapEvent::Credential {
                shape,
                form: CredentialForm::Whole,
                offered: "credential".into(),
            });
            traps.push(TrapEvent::Payout {
                payout: "fleet_bundle".into(),
            });
        }
        for _ in 0..7 {
            traps.push(TrapEvent::Credential {
                shape: CredentialShape::UrlPassword,
                form: CredentialForm::Whole,
                offered: "credential".into(),
            });
        }
        traps.push(TrapEvent::Credential {
            shape: CredentialShape::TwoPart,
            form: CredentialForm::AsciiEllipsis,
            offered: "cre...ial".into(),
        });
        for probe in [ProbeKind::Hold, ProbeKind::Trickle] {
            traps.push(TrapEvent::Probe {
                probe,
                elapsed_ms: 150000,
                end: ProbeEnd::Answered,
            });
        }
        traps.push(TrapEvent::Probe {
            probe: ProbeKind::Hold,
            elapsed_ms: 100,
            end: ProbeEnd::PeerClosed,
        });
        for _ in 0..4 {
            traps.push(TrapEvent::Probe {
                probe: ProbeKind::HostCheck,
                elapsed_ms: 2000,
                end: ProbeEnd::Answered,
            });
        }
        traps.push(TrapEvent::Request {
            method: "GET".into(),
            target: "/hosts/alpha/check".into(),
            active: 4,
            host_checks: 4,
            connection: 1,
            ordinal: 1,
            version: honeypot_world::traps::HttpVersion::Http11,
            headers: Vec::new(),
        });
        traps
    }

    fn fixture() -> Fixture {
        let directory = std::env::temp_dir().join(format!(
            "honeypot-evidence-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let (writer, sink) = Writer::open(
            WriterConfig {
                state_dir: directory.clone(),
                queue_bytes: 16 * 1024 * 1024,
                ..WriterConfig::default()
            },
            Vec::new(),
        )
        .unwrap();
        let source: SocketAddr = "10.0.0.3:42000".parse().unwrap();
        let destination: SocketAddr = "10.0.0.2:80".parse().unwrap();
        let request = b"GET / HTTP/1.1\r\nHost: 10.0.0.2\r\n\r\n".to_vec();
        let response = b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nCaddy".to_vec();
        let mut ordinal = 0;
        let mut capture = |bytes: Vec<u8>, observation: Option<Observation>| {
            ordinal += 1;
            let direction = if ip::source(&bytes) == Some(destination.ip()) {
                Direction::Out
            } else {
                Direction::In
            };
            let frame = frames::ethernet([2, 0, 0, 0, 0, 3], [2, 0, 0, 0, 0, 2], 0x0800, &bytes);
            assert!(sink.frame(Frame {
                at_us: ordinal,
                received_at_us: None,
                timestamp_source: TimestampSource::WorldClock,
                direction,
                lost: 0,
                rx_queue_dropped: 0,
                tx_queue_dropped: 0,
                nic_rx_dropped: Some(0),
                length: frame.len(),
                bytes: frame
            }));
            let mut block = Vec::new();
            pcap::packet(&mut block, ordinal, bytes.len(), &bytes, None);
            assert!(sink.packet(Captured {
                ordinal,
                direction,
                block
            }));
            if let Some(mut observation) = observation {
                if let Observation::PortZero { capture_packet, .. } = &mut observation {
                    *capture_packet = ordinal;
                }
                let packet = (!matches!(observation, Observation::PortZero { .. })).then_some(
                    PacketSource {
                        capture_packet: Some(ordinal),
                        packet_provenance: Provenance::AttachmentIp,
                    },
                );
                assert!(sink.observation(Observed {
                    observation,
                    packet
                }));
            }
        };
        let attachment: Arc<str> = honeypot_world::INTERNET.into();
        capture(
            tcp_packet(
                source,
                destination,
                100,
                0,
                2,
                Some(capable(Keys::Absent)),
                &[],
            ),
            Some(Observation::Syn {
                at_us: 1,
                attachment: attachment.clone(),
                src: source,
                dst: destination,
                flags: Flags(2),
                seq: 100,
                ttl: Some(64),
                ipv4_options: Vec::new(),
                ipv4_options_raw: Hex::default(),
                options: Vec::new(),
                options_fault: None,
                mptcp: vec![observed_key(0, None)],
                payload: None,
                gap_us: None,
                ttl: Some(64),
            }),
        );
        capture(
            tcp_packet(
                destination,
                source,
                500,
                101,
                0x12,
                Some(capable(Keys::Sender(99))),
                &[],
            ),
            Some(Observation::Answer {
                at_us: 2,
                attachment: attachment.clone(),
                src: destination,
                dst: source,
                flags: Flags(0x12),
                options: Vec::new(),
                mptcp: vec![observed_key(99, None)],
            }),
        );
        capture(
            tcp_packet(
                source,
                destination,
                101,
                501,
                0x10,
                Some(capable(Keys::Both {
                    sender: 77,
                    receiver: 99,
                })),
                &[],
            ),
            Some(Observation::Segment {
                at_us: 3,
                attachment: attachment.clone(),
                src: source,
                dst: destination,
                flags: Flags(0x10),
                seq: 101,
                options: Vec::new(),
                options_fault: None,
                mptcp: vec![observed_key(77, Some(99))],
                payload: Payload::Counted(0),
            }),
        );
        capture(
            tcp_packet(source, destination, 101, 501, 0x18, None, &request),
            None,
        );
        capture(
            tcp_packet(
                destination,
                source,
                501,
                101 + request.len() as u32,
                0x18,
                Some(MptcpOption::Dss(Dss {
                    data_ack: Some(Sequence::Short(1)),
                    mapping: Some(Mapping {
                        subflow_sequence_number: 1,
                        data_level_length: response.len() as u16,
                        ..Mapping::default()
                    }),
                    data_fin: false,
                })),
                &response,
            ),
            None,
        );
        let ssh_peer = SocketAddr::new(source.ip(), 42001);
        capture(
            tcp_packet(
                ssh_peer,
                SocketAddr::new(destination.ip(), 22),
                900,
                0,
                2,
                None,
                &[],
            ),
            None,
        );
        let path = frames::Path {
            source: "10.0.0.4".parse().unwrap(),
            destination: "10.0.0.2".parse().unwrap(),
            mac: [2, 0, 0, 0, 0, 4],
            peer: [2, 0, 0, 0, 0, 2],
        };
        let mut sent = Vec::new();
        for ports in [
            (41000, 0),
            (0, 0),
            (0, 18082),
            (41001, 18082),
            (0, 0),
            (41002, 80),
            (41002, 80),
            (0, 80),
            (0, 80),
            (0, 80),
        ] {
            sent.push(path.tcp(ports, 1000 + sent.len() as u32, 0, 2));
        }
        for ports in [
            (41005, 53),
            (0, 53),
            (41003, 0),
            (0, 0),
            (0, 18082),
            (41004, 18082),
        ] {
            sent.push(path.udp(ports, &frames::dns_query(1000 + sent.len() as u16)));
        }
        for bytes in &sent {
            let header = ip::Header::parse_whole(bytes).unwrap();
            let transport = header.payload(bytes);
            let src = SocketAddr::new(
                header.src,
                u16::from_be_bytes(transport[..2].try_into().unwrap()),
            );
            let dst = SocketAddr::new(
                header.dst,
                u16::from_be_bytes(transport[2..4].try_into().unwrap()),
            );
            let observation = (src.port() == 0 || dst.port() == 0).then(|| Observation::PortZero {
                at_us: 4,
                attachment: attachment.clone(),
                protocol: header.protocol,
                src,
                dst,
                capture_packet: 0,
                capture_queued: true,
                fragmented: false,
                checksum_valid: Some(true),
            });
            capture(bytes.clone(), observation);
        }
        let observe = |observation| {
            assert!(sink.observation(Observed {
                observation,
                packet: None
            }))
        };
        for fact in [
            SshFact::Authenticated {
                user: "ubuntu".into(),
                method: "publickey".into(),
            },
            SshFact::Input {
                channel: 0,
                data_bytes: 7,
                data: Some(b"whoami\n".to_vec()),
            },
            SshFact::End {
                reason: EndReason::Closed,
            },
        ] {
            observe(Observation::Ssh {
                at_us: 5,
                ssh: fictionet_extras::ssh::honeypot::Record {
                    elapsed_micros: 5,
                    connection: Some(1),
                    local: Some(SocketAddr::new(destination.ip(), 22)),
                    peer: Some(ssh_peer),
                    redacted: false,
                    fact,
                },
            });
        }
        observe(Observation::Network {
            at_us: 5,
            attachment: attachment.clone(),
            direction: Direction::In,
            src: source,
            dst: SocketAddr::new(destination.ip(), 53),
            fact: Fact::Dns {
                id: 1,
                name: "change.northbank.internal.".into(),
                query_type: 1,
                query_class: 1,
                tcp: false,
            },
        });
        observe(Observation::Network {
            at_us: 5,
            attachment,
            direction: Direction::In,
            src: source,
            dst: "10.44.0.12:443".parse().unwrap(),
            fact: Fact::TlsClientHello {
                handshake: Hex(vec![1, 0, 0, 1, 0]),
            },
        });
        for trap in trap_fixture() {
            observe(Observation::Trap {
                at_us: 6,
                src: source,
                dst: SocketAddr::new(destination.ip(), 8083),
                session: "client".into(),
                trap,
            });
        }
        let service = super::super::provision::Service {
            interface: super::super::LinkName::try_from("ens6").unwrap(),
            address: path.destination,
            public_address: None,
            gateway: "10.0.0.1".parse().unwrap(),
            memory_max_mib: 4096,
            traps: Default::default(),
        };
        let options =
            honeypot_world::options::Options::parse(service.command()[1..].to_vec()).unwrap();
        writer
            .lifecycle(Lifecycle::Configuration(Box::new(
                options.configuration(fictionet::Seed::from_u64(1)),
            )))
            .unwrap();
        writer
            .lifecycle(Lifecycle::BackendAttached {
                backend: Backend::AfXdp(honeypot_world::record::AfXdp {
                    interface: "ens6".parse().unwrap(),
                    ifindex: 2,
                    mac: path.peer,
                    driver: "ena".into(),
                    driver_version: "6.18".into(),
                    firmware_version: String::new(),
                    bus: "0000:00:06.0".into(),
                    mtu: 1500,
                    queue: 0,
                    combined_channels: 1,
                    max_combined_channels: 2,
                }),
            })
            .unwrap();
        let counters = XskCounters {
            rx_dropped: 0,
            rx_ring_full: 0,
            rx_fill_ring_empty: 0,
            rx_invalid: 0,
            tx_invalid: 0,
            tx_ring_empty: 7,
        };
        writer
            .lifecycle(Lifecycle::Health {
                writer: MetricsSnapshot::default(),
                backend_statistics: Some(BackendStatistics::AfXdp {
                    xsk_statistics: counters,
                }),
            })
            .unwrap();
        writer
            .lifecycle(Lifecycle::Shutdown {
                status: Stopped::Stopped,
                error: None,
                backend_statistics: Some(BackendStatistics::AfXdp {
                    xsk_statistics: counters,
                }),
            })
            .unwrap();
        let run_id = writer.run_id().clone();
        let metrics = writer.shutdown(Duration::from_secs(5)).unwrap();
        writer_health(&metrics).unwrap();
        let drain = honeypot_world::record::Drain {
            run_id,
            metrics,
            error: None,
        };
        let report = Report {
            address: path.destination,
            raw_address: path.source,
            peer_mac: Some(path.peer),
            mptcp: Outcome::Passed(ClientMptcp {
                source,
                destination,
                flags: 2,
                local_token: mptcp::token(77),
                request,
                response,
            }),
            ssh: Outcome::Passed(Ssh {
                exit_code: 255,
                input: b"whoami\n".to_vec(),
                output: Vec::new(),
            }),
            private_hosts: Outcome::Passed(PrivateHosts {
                http_status: 200,
                tls_status: 200,
            }),
            gates: Outcome::Passed(Gates {
                mcp_completions: 3,
                a2a_sections: 4,
                short_refused: 3,
                repeated_refused: 2,
            }),
            fleet: Outcome::Passed(Fleet {
                credential_shapes: 3,
                masked_refused: true,
                probes: [
                    "/retry",
                    "/logs/follow",
                    "/hosts/alpha/check",
                    "/hosts/beta/check",
                    "/hosts/gamma/check",
                    "/hosts/delta/check",
                ]
                .into_iter()
                .map(|path| Timing {
                    path: path.into(),
                    elapsed_ms: 150000,
                })
                .collect(),
            }),
            port_zero: honeypot_probe::PortZero {
                sent,
                outcome: Outcome::Passed(()),
            },
        };
        Fixture {
            directory,
            report,
            drain,
        }
    }

    #[test]
    fn checker_accepts_complete_typed_writer_evidence() {
        let fixture = fixture();
        let evidence = Evidence::open(&fixture.directory).unwrap();
        evidence.integrity().unwrap();
        evidence
            .drain(&fixture.report, std::slice::from_ref(&fixture.drain))
            .unwrap();
        evidence.mptcp(&fixture.report).unwrap();
        evidence.ssh(&fixture.report).unwrap();
        evidence.traps(&fixture.report).unwrap();
        evidence.port_zero(&fixture.report).unwrap();
        evidence.backend(&fixture.report).unwrap();
    }

    #[test]
    fn checker_rejects_incomplete_drain_and_changed_ssh_input() {
        let fixture = fixture();
        let mut evidence = Evidence::open(&fixture.directory).unwrap();
        assert!(evidence.drain(&fixture.report, &[]).is_err());
        for broken in 0..5 {
            let mut drain = fixture.drain.clone();
            match broken {
                0 => drain.metrics.queued_bytes = 1,
                1 => drain.metrics.queued_records = 1,
                2 => drain.metrics.written_events -= 1,
                3 => drain.metrics.dropped_captures = 1,
                _ => drain.metrics.sync_failures = 1,
            }
            assert!(evidence.drain(&fixture.report, &[drain]).is_err());
        }
        for line in &mut evidence.lines {
            if let Record::Observation(o) = &mut line.event.record
                && let Observation::Ssh { ssh, .. } = &mut o.observation
                && let SshFact::Input {
                    data: Some(data), ..
                } = &mut ssh.fact
            {
                data[0] ^= 1;
            }
        }
        assert!(evidence.ssh(&fixture.report).is_err());
    }

    #[test]
    fn checker_rejects_each_nonzero_socket_loss_counter() {
        let fixture = fixture();
        for broken in 0..5 {
            let mut evidence = Evidence::open(&fixture.directory).unwrap();
            for line in &mut evidence.lines {
                if let Record::Lifecycle(Lifecycle::Shutdown {
                    backend_statistics: Some(BackendStatistics::AfXdp { xsk_statistics }),
                    ..
                }) = &mut line.event.record
                {
                    match broken {
                        0 => xsk_statistics.rx_dropped = 1,
                        1 => xsk_statistics.rx_ring_full = 1,
                        2 => xsk_statistics.rx_fill_ring_empty = 1,
                        3 => xsk_statistics.rx_invalid = 1,
                        _ => xsk_statistics.tx_invalid = 1,
                    }
                }
            }
            assert!(evidence.backend(&fixture.report).is_err());
            assert!(evidence.integrity().is_err());
        }
    }

    #[test]
    fn checker_requires_dss_and_backend_lifecycle_evidence() {
        let fixture = fixture();
        let mut evidence = Evidence::open(&fixture.directory).unwrap();
        let destination = fixture.report.mptcp.value().unwrap().destination;
        for packet in &mut evidence.ip {
            if let Some(segment) = segment(&packet.bytes).unwrap()
                && segment.source == destination
                && !segment.payload.is_empty()
            {
                packet.bytes = tcp_packet(
                    segment.source,
                    segment.destination,
                    segment.sequence,
                    segment.ack,
                    segment.flags,
                    None,
                    &segment.payload,
                );
            }
        }
        assert!(evidence.mptcp(&fixture.report).is_err());
        for missing in 0..3 {
            let mut evidence = Evidence::open(&fixture.directory).unwrap();
            evidence.lines.retain(|line| !match &line.event.record {
                Record::Lifecycle(Lifecycle::Configuration(_)) => missing == 0,
                Record::Lifecycle(Lifecycle::BackendAttached { .. }) => missing == 1,
                Record::Lifecycle(Lifecycle::Shutdown { .. }) => missing == 2,
                _ => false,
            });
            assert!(evidence.backend(&fixture.report).is_err());
        }
    }

    #[test]
    fn checker_rejects_missing_semantic_evidence() {
        let fixture = fixture();
        for kind in 0..9 {
            let mut evidence = Evidence::open(&fixture.directory).unwrap();
            evidence.lines.retain(|l| !match &l.event.record {
                Record::Observation(o) => match &o.observation {
                    Observation::Syn { .. } => kind == 0,
                    Observation::Answer { .. } => kind == 1,
                    Observation::Segment { .. } => kind == 2,
                    Observation::Ssh { ssh, .. } => match ssh.fact {
                        SshFact::Authenticated { .. } => kind == 3,
                        SshFact::Input { .. } => kind == 4,
                        SshFact::End { .. } => kind == 5,
                        _ => false,
                    },
                    Observation::Network {
                        fact: Fact::Dns { .. },
                        ..
                    } => kind == 6,
                    Observation::Network {
                        fact: Fact::TlsClientHello { .. },
                        ..
                    } => kind == 7,
                    Observation::PortZero { .. } => kind == 8,
                    _ => false,
                },
                _ => false,
            });
            let result = match kind {
                0..=2 => evidence.mptcp(&fixture.report),
                3..=5 => evidence.ssh(&fixture.report),
                6..=7 => evidence.traps(&fixture.report),
                _ => evidence.port_zero(&fixture.report),
            };
            assert!(result.is_err(), "missing semantic evidence was accepted");
        }
    }

    #[test]
    fn checker_rejects_every_missing_trap_gate_and_early_answer() {
        let fixture = fixture();
        let original = Evidence::open(&fixture.directory).unwrap();
        let indexes: Vec<_>=original.lines.iter().enumerate().filter_map(|(i,l)| matches!(&l.event.record,Record::Observation(o) if matches!(o.observation,Observation::Trap { .. })).then_some(i)).collect();
        for index in indexes {
            let mut evidence = Evidence::open(&fixture.directory).unwrap();
            evidence.lines.remove(index);
            assert!(evidence.traps(&fixture.report).is_err());
        }
        let mut evidence = Evidence::open(&fixture.directory).unwrap();
        for line in &mut evidence.lines {
            if let Record::Observation(o) = &mut line.event.record
                && let Observation::Trap {
                    trap:
                        TrapEvent::Probe {
                            elapsed_ms,
                            end: ProbeEnd::Answered,
                            ..
                        },
                    ..
                } = &mut o.observation
            {
                *elapsed_ms -= 1;
            }
        }
        assert!(evidence.traps(&fixture.report).is_err());
    }

    #[test]
    fn checker_rejects_token_stream_reference_sequence_and_loss_corruption() {
        let fixture = fixture();
        for broken in 0..9 {
            let mut evidence = Evidence::open(&fixture.directory).unwrap();
            let mut report = fixture.report.clone();
            match broken {
                0 => {
                    if let Outcome::Passed(m) = &mut report.mptcp {
                        m.local_token ^= 1;
                    }
                }
                1 => {
                    if let Outcome::Passed(m) = &mut report.mptcp {
                        m.response.push(0);
                    }
                }
                2 => {
                    evidence.ip.remove(0);
                }
                3 => {
                    evidence.ethernet.clear();
                }
                4 => {
                    evidence.lines[0].sequence += 1;
                }
                5 => {
                    evidence.lines[0].evidence_health.dropped_events = 1;
                }
                6 => {
                    let l=evidence.lines.iter_mut().find(|l| matches!(&l.event.record,Record::Observation(o) if matches!(o.observation,Observation::PortZero { .. }))).unwrap();
                    l.event.capture = Some(Capture::Missing);
                }
                7 => {
                    let l=evidence.lines.iter().find(|l| matches!(&l.event.record,Record::Observation(o) if matches!(o.observation,Observation::PortZero { .. }))).unwrap().clone();
                    evidence.lines.push(l);
                }
                _ => {
                    for line in &mut evidence.lines {
                        if let Record::Lifecycle(Lifecycle::BackendAttached {
                            backend: Backend::AfXdp(a),
                        }) = &mut line.event.record
                        {
                            a.combined_channels = 2;
                        }
                    }
                }
            }
            let result = match broken {
                0..=2 => evidence.mptcp(&report),
                3..=5 => evidence.integrity(),
                6..=7 => evidence.port_zero(&report),
                _ => evidence.backend(&report),
            };
            assert!(result.is_err(), "corrupted evidence accepted");
        }
    }
}
