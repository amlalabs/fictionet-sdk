import TcpLayer.Top.Join.ConnReadings
import TcpLayer.Top.Join.DataArrivesParts
import TcpLayer.Lemmas.DataArrives.Host

/-! # A segment with text that arrives at TCP in ESTABLISHED: what the connection is after it

The segment is the one header prediction reads (RFC 9293 3.10.7.4, the fifth and seventh
checks in their usual case): at RCV.NXT, ACK of SND.UNA (nothing new acknowledged), no
options, text that fits RCV.WND and the free receive buffer. `QuietRow`, `QuietHost` and
`Elsewhere` are TCP's; only TCP opens them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_interface_datagrams
open TcpLayerTopInv TcpLayerPureAck
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `bytes` is a valid TCP segment with ACK (PSH does not matter), no options and the
nonempty text `text`, from the connection's peer, at RCV.NXT, acknowledging SND.UNA. -/
structure DataSegment (row : conn.Conn Bf Rn) (net : fictionet_proto_tcp.segment.Network)
    (sourcePort destinationPort : U16) (bytes : Slice U8) (window : U16) (text : List U8) : Prop where
  ends : MatchesPeerConn row net sourcePort destinationPort
  segment : ∃ (segment : TcpProtoSpec.Segment) (psh : Bool) (ackWire : U32) (seqWire : U32),
    TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok segment ∧
    segment.header.srcPort.toNat = sourcePort.val ∧ segment.header.dstPort.toNat = destinationPort.val ∧
    segment.header.flags = { cwr := false, ece := false, urg := false, ack := true, psh := psh,
                             rst := false, syn := false, fin := false } ∧
    segment.options = [] ∧ segment.data.map (fun x => x.toNat) = text.map (fun x => x.val) ∧
    segment.header.window.toNat = window.val ∧
    segment.header.seq.toNat = seqWire.val ∧ seq.wire row.recv.next = ok seqWire ∧
    segment.header.ack.toNat = ackWire.val ∧ seq.wire row.send.una = ok ackWire
  opened : 0 < window.val
  some : 0 < text.length

/-- The connection after the segment, in the words of RFC 9293, 6298 and 1122. -/
structure AfterData (laws : TcpStorageLaws mem) (b : conn.Conn Bf Rn) (text : List U8) (window : U16)
    (clock : U64) (a : conn.Conn Bf Rn) : Prop where
  state : a.state = .Established
  received : a.recv.next.val = b.recv.next.val + text.length
  edge : a.recv.edge = b.recv.edge ∧ a.recv.fin = b.recv.fin
  toRead : toRead laws a = toRead laws b ++ text
  told : toldReadable a ∧ a.reports = b.reports
  sent : a.send.una = b.send.una ∧ a.send.next = b.send.next ∧ a.send.max = b.send.max ∧
    a.send.iss = b.send.iss ∧ a.send.fin = b.send.fin
  windowNew : Newer b b.send.una → a.send.window.val = window.val * 2 ^ b.agreed.send_shift.val ∧
    a.send.wl1 = b.recv.next ∧ a.send.wl2 = b.send.una
  windowOld : ¬ Newer b b.send.una → a.send.window = b.send.window ∧
    a.send.wl1 = b.send.wl1 ∧ a.send.wl2 = b.send.wl2
  toSend : toSend laws a = toSend laws b
  agreed : a.agreed = b.agreed
  same : SameConnection b a
  ack : ∃ t, ackAt a (connTime b clock) = some t ∧
    (AckAtOnce b (connTime b clock) → t = connTime b clock) ∧
    (¬ AckAtOnce b (connTime b clock) → b.timers.ack = seq.FAR →
      t.val = min ((connTime b clock).val + b.settings.ack_delay_ms.val) (seq.FAR.val - 1)) ∧
    (¬ AckAtOnce b (connTime b clock) → b.timers.ack ≠ seq.FAR → t = b.timers.ack)
  resends : retransmitAt a = retransmitAt b
  cwnd : a.congestion.cwnd = b.congestion.cwnd
  rto : a.rtt = b.rtt
  quiet : QuietRow laws a clock

theorem tcp_data_arrives (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {d : Datagram (Slice U8)} {bytes : Slice U8} {window : U16} {text : List U8} {now : U64}
    {protocol : U8}
    (host : QuietHost (mem := mem) h) (row : Holds (mem := mem) h i b)
    (quiet : QuietRow laws b (clockAfter h now))
    (state : b.state = .Established)
    (sending : 0 < b.send.window.val)
    (carried : Carries d net bytes) (size : bytes.length = 20 + text.length)
    (fits : text.length ≤ receiveWindow b ∧ text.length ≤ receiveRoom laws b)
    (short : ∃ m, fictionet_proto_tcp.segment.max_segment_len net = ok m ∧ bytes.length ≤ m.val)
    (segment : DataSegment b net sp dp bytes window text) :
    ∃ h' a,
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple mem).arrive
        h now (.Upward (.Transport protocol d)) = ok (.Done, h') ∧
      QuietHost (mem := mem) h' ∧ h'.clock = clockAfter h now ∧
      Holds (mem := mem) h' i a ∧ Elsewhere (mem := mem) h h' i ∧
      AfterData laws b text window (clockAfter h now) a := by
  have ready := quiet.sound
  obtain ⟨_, _, _, _, decodes, -, -, flagged, -⟩ := segment.segment
  obtain ⟨syns, arrive⟩ := arrive_of_take (mem := mem) (h := h) (now := now) (protocol := protocol)
    carried.ends carried.delivery carried.single carried.octets
    decodes (by rw [flagged]) host.noCookie
  obtain ⟨a, h', run, clock', count, readA, others, cookie, owed, taken⟩ :=
    TcpLayerDataArrives.host_takes_data laws (mtu := h.device_mtu) (syns := syns) row host.counted
      (host.one net) (decide_eq_false carried.noCe) quiet.sound quiet.sound.recvRing
      quiet.sound.edgeLimit state quiet.stamps quiet.early quiet.idle quiet.keepAlive sending
      quiet.timers quiet.tx size fits short segment.ends segment.segment segment.opened segment.some
  have frame := taken.frame
  refine ⟨h', a, arrive _ _ run, ?_, clock', readA, ⟨count, others⟩, ?_⟩
  · refine ⟨?_, fun net' sp' dp' => one_after row readA others (by rw [frame]) (fun _ => by rw [state]; trivial)
      (host.one net' sp' dp'), by rw [cookie]; exact host.noCookie, ?_,
      clock_after host row readA others clock' taken.now⟩
    · rw [count]; exact host.counted
    · intro none_ j r read
      have before : h.reports_owed = false := owed none_
      by_cases ji : j = i
      · subst ji
        rw [readA] at read
        have e := Option.some.inj (Library.ok_inj read)
        subst e
        have same : a.reports = b.reports := by rw [frame]
        rw [same]
        exact host.noted before j b row
      · rw [others j ji] at read
        exact host.noted before j r read
  · have limit : b.recv.next.val + text.length < seq.LIMIT.val := by
      have win : text.length ≤ b.recv.edge.val - b.recv.next.val := fits.1
      have edge := quiet.sound.edgeLimit
      have low := quiet.sound.recvLimit
      omega
    refine {
      state := by rw [frame]; exact state
      received := taken.next
      edge := by rw [frame]; exact ⟨rfl, rfl⟩
      toRead := by unfold toRead; rw [taken.bytes]
      told := ⟨taken.changed, by rw [frame]⟩
      sent := by rw [frame]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      windowNew := fun newer => taken.newer (wire_of_newer b b.send.una (by rw [state]; exact conn.State.noConfusion)
        (fun same => by
          have acked := quiet.sound.synAcked (Or.inl state)
          rw [same] at acked
          exact Nat.lt_irrefl _ acked) newer)
      windowOld := fun older => taken.older (by
        cases w : TcpEffect.updateWindowNewer b b.recv.next b.send.una
        · rfl
        · exact absurd (newer_of_wire b b.send.una w) older)
      toSend := by unfold toSend; rw [frame]
      agreed := by rw [frame]
      same := by rw [frame]; exact ⟨rfl, rfl⟩
      ack := ack_after laws taken
      resends := by unfold retransmitAt; rw [retransmit_after laws taken]
      cwnd := by rw [frame]
      rto := by rw [frame]
      quiet := quiet_after_data laws taken quiet sending segment.opened limit }

end TcpLayerTopJoin
