import TcpLayer.Top.Join.ConnReadings
import TcpLayer.Lemmas.FinArrives.After
import TcpLayer.Lemmas.PureAck.WellFormedFrame
import TcpLayer.Lemmas.FinArrives.Host

/-! # The peer's FIN that arrives at TCP in FIN-WAIT-2: what the connection is after it

RFC 9293 3.10.7.4, eighth check: in FIN-WAIT-2 a FIN in order moves the connection to
TIME-WAIT and starts the 2 MSL timer; the FIN is acknowledged. The segment carries ACK of
SND.UNA, no options and no text. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_interface_datagrams
open TcpLayerTopInv TcpLayerPureAck
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `bytes` is a valid TCP segment with FIN and ACK (PSH does not matter), no options and no
text, from the connection's peer, at RCV.NXT, acknowledging SND.UNA. -/
structure FinSegment (row : conn.Conn Bf Rn) (net : fictionet_proto_tcp.segment.Network)
    (sourcePort destinationPort : U16) (bytes : Slice U8) (window : U16) : Prop where
  ends : MatchesPeerConn row net sourcePort destinationPort
  segment : ∃ (segment : TcpProtoSpec.Segment) (psh : Bool) (ackWire : U32) (seqWire : U32),
    TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok segment ∧
    segment.header.srcPort.toNat = sourcePort.val ∧ segment.header.dstPort.toNat = destinationPort.val ∧
    segment.header.flags = { cwr := false, ece := false, urg := false, ack := true, psh := psh,
                             rst := false, syn := false, fin := true } ∧
    segment.options = [] ∧ segment.data = [] ∧
    segment.header.window.toNat = window.val ∧
    segment.header.seq.toNat = seqWire.val ∧ seq.wire row.recv.next = ok seqWire ∧
    segment.header.ack.toNat = ackWire.val ∧ seq.wire row.send.una = ok ackWire
  opened : 0 < window.val

/-- The connection after the FIN, in the words of RFC 9293, 6298 and 1122. -/
structure AfterFin (laws : TcpStorageLaws mem) (b : conn.Conn Bf Rn) (window : U16) (clock : U64)
    (a : conn.Conn Bf Rn) : Prop where
  state : a.state = .TimeWait
  received : a.recv.next.val = b.recv.next.val + 1 ∧ a.recv.fin = true ∧ a.recv.edge = b.recv.edge
  toRead : toRead laws a = toRead laws b
  told : toldReadable a ∧ a.reports = b.reports
  released : Released a ↔ Released b
  sent : a.send.una = b.send.una ∧ a.send.next = b.send.next ∧ a.send.max = b.send.max ∧
    a.send.iss = b.send.iss ∧ a.send.fin = b.send.fin
  windowNew : Newer b b.send.una → a.send.window.val = window.val * 2 ^ b.agreed.send_shift.val ∧
    a.send.wl1 = b.recv.next ∧ a.send.wl2 = b.send.una
  windowOld : ¬ Newer b b.send.una → a.send.window = b.send.window ∧
    a.send.wl1 = b.send.wl1 ∧ a.send.wl2 = b.send.wl2
  toSend : toSend laws a = toSend laws b
  agreed : a.agreed = b.agreed
  same : SameConnection b a
  ack : ackAt a (connTime b clock) = some (connTime b clock)
  timeWait : ∃ t, timeWaitEnds a = some t ∧
    t.val = min ((connTime b clock).val + 2 * TcpProtoSpec.mslMs) seq.FAR.val
  stopped : retransmitAt a = none ∧ persistAt a = none ∧ idleAt a = none
  cwnd : a.congestion.cwnd = b.congestion.cwnd
  rto : a.rtt = b.rtt
  sound : WellFormedRow laws a ∧ Plain a ∧ TxChecksumAndMtuOk a

theorem tcp_fin_arrives_fin_wait_two (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {d : Datagram (Slice U8)} {bytes : Slice U8} {window : U16} {now : U64} {protocol : U8}
    (host : QuietHost (mem := mem) h) (row : Holds (mem := mem) h i b)
    (quiet : QuietRow laws b (clockAfter h now)) (tx : TxChecksumAndMtuOk b)
    (state : b.state = .FinWait2)
    (room : 0 < receiveWindow b)
    (carried : Carries d net bytes) (size : bytes.length = 20)
    (segment : FinSegment b net sp dp bytes window) :
    ∃ h' a,
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
        h now (.Upward (.Transport protocol d)) = ok (.Done, h') ∧
      QuietHost (mem := mem) h' ∧ h'.clock = clockAfter h now ∧
      Holds (mem := mem) h' i a ∧ Elsewhere (mem := mem) h h' i ∧
      AfterFin laws b window (clockAfter h now) a := by
  have synAcked : b.send.iss.val < b.send.una.val := quiet.sound.synAcked (Or.inr (Or.inl state))
  have sending : 0 < b.send.window.val := by
    rcases quiet.mask with sr | eq | tx
    · rw [state] at sr; cases sr
    · rw [eq] at synAcked; exact absurd synAcked (Nat.lt_irrefl _)
    · apply Nat.pos_of_ne_zero
      intro zero
      have hz : b.send.window = 0#u64 := UScalar.eq_of_val_eq zero
      apply quiet.sound.mask.1 _ tx
      unfold coldTx
      simp [state, hz]
  have room' : b.recv.next.val < b.recv.edge.val := by unfold receiveWindow at room; omega
  obtain ⟨_, _, _, _, decodes, -, -, flagged, -⟩ := segment.segment
  obtain ⟨syns, arrive⟩ := arrive_of_take (mem := mem) (h := h) (now := now) (protocol := protocol)
    carried.ends carried.delivery carried.single carried.noCe carried.octets
    decodes (by rw [flagged])
  obtain ⟨d', sg, hdec, hsg, src, dst, atSeq, atAck, flags, win, -, empty, -, -, sack0⟩ :=
    TcpLayerFinArrives.fin_decoded segment.segment size
  obtain ⟨offered, next, mask, timers, offVal, hrw, taken⟩ := TcpLayerFinArrives.row_takes_fin laws
    (key := h.key)
    (twOffers := TcpEffect.rowSynOffer { b with now := rowTime b (TcpLayerStepClock.effNow h now) } sg)
    (clock := TcpLayerStepClock.effNow h now) quiet.sound quiet.plain quiet.stamps quiet.idle
    quiet.keepAlive quiet.timers state room' sending sack0 flags atSeq atAck win segment.opened empty
  obtain ⟨h', run, clk, cnt, readA, others, cookie, owedF⟩ := TcpLayerFinArrives.host_takes_fin laws
    (mtu := h.device_mtu) (syns := syns) row host.counted (host.one net) host.noCookie segment.ends
    state quiet.timers size hdec hsg src dst flags hrw
  obtain ⟨wnd, wl1, wl2, tk, ed, o, waited, shape, newW, oldW⟩ := TcpLayerFinArrives.windowed_shape
    { b with now := rowTime b (TcpLayerStepClock.effNow h now) } offered window
  rw [shape] at readA taken owedF
  set a := { TcpLayerFinArrives.finTaken { TcpLayerFinArrives.noted
      { b with now := rowTime b (TcpLayerStepClock.effNow h now) } offered window with
        owes := o
        incarnation.send := { (TcpLayerFinArrives.noted
          { b with now := rowTime b (TcpLayerStepClock.effNow h now) } offered window).incarnation.send with
            window := wnd, wl1 := wl1, wl2 := wl2, taken := tk, edge := ed }
        incarnation.timers := waited } next mask timers with owes := true } with ha
  have notSr : b.state ≠ .SynReceived := by rw [state]; exact conn.State.noConfusion
  have notIss : b.send.una ≠ b.send.iss := fun e => by rw [e] at synAcked; exact Nat.lt_irrefl _ synAcked
  have wndPos : 0 < wnd.val := by
    cases newer : TcpEffect.updateWindowNewer b b.recv.next b.send.una
    · rw [(oldW newer).1]; exact sending
    · rw [(newW newer).1, offVal]; exact Nat.mul_pos segment.opened (Nat.two_pow_pos _)
  have plainA : Plain a :=
    quiet.plain.frame rfl (taken.mask (quiet.plain.frame rfl quiet.plain.mask) quiet.stamps wndPos).2
  have nextA : a.recv.next.val = b.recv.next.val + 1 := taken.next
  have maskA : ColdMaskSound a := by
    have stampsA : a.agreed.stamps = .Off := quiet.stamps
    have earlyA : a.early.len = 0#usize := rfl
    have openA : (a.send.window == 0#u64) = false := by
      rw [beq_eq_false_iff_ne]
      intro same
      have v : wnd.val = 0 := by
        show a.send.window.val = 0
        rw [same]; rfl
      omega
    refine ⟨fun t => absurd t ?_, fun r => absurd r ?_⟩
    · unfold coldTx
      simp [show a.tos = 0#u8 from plainA.tos, show a.hop_limit = none from plainA.hopLimit,
        plainA.ecn, stampsA, plainA.urgent, plainA.loss, openA, earlyA, plainA.algorithm]
    · unfold coldRx
      simp [plainA.ecn, plainA.urgent, plainA.loss, plainA.sackDups, plainA.reopened, plainA.advice,
        plainA.algorithm]
  have wf : WellFormedRow laws a :=
    quiet.sound.frame_recv maskA rfl rfl rfl rfl rfl
      (by have := quiet.sound.edgeLimit; omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ => synAcked) (fun s => by cases s)
      (fun s => by rcases s with s | s | s | s <;> cases s) (fun _ => quiet.sound.ourFinAcked (Or.inl state))
  refine ⟨h', a, arrive _ _ run, ⟨by rw [cnt]; exact host.counted, fun net' sp' dp' =>
      one_after row readA others rfl (fun _ => by rw [state]; trivial) (host.one net' sp' dp'),
      cookie.trans host.noCookie, ?_, clock_after host row readA others clk rfl⟩,
    clk, readA, ⟨cnt, others⟩, ?_⟩
  · intro owed j r read
    obtain ⟨hOwed, -, aPend⟩ := owedF owed
    by_cases ji : j = i
    · subst ji
      rw [readA] at read
      have e := Option.some.inj (Library.ok_inj read)
      subst e
      exact aPend
    · rw [others j ji] at read
      exact host.noted hOwed j r read
  · refine {
      state := rfl
      received := ⟨nextA, rfl, rfl⟩
      toRead := rfl
      told := ⟨rfl, rfl⟩
      released := Iff.rfl
      sent := ⟨rfl, rfl, rfl, rfl, rfl⟩
      windowNew := fun nw => ?_
      windowOld := fun nw => ?_
      toSend := rfl
      agreed := rfl
      same := ⟨rfl, rfl⟩
      ack := by simp [ackAt, a, TcpLayerFinArrives.finTaken]
      timeWait := ⟨a.timers.time_wait, rfl, taken.timeWait⟩
      stopped := ⟨ite_eq_left taken.stopped.1, ite_eq_left taken.stopped.2.2.1, ite_eq_left taken.stopped.2.2.2⟩
      cwnd := rfl
      rto := rfl
      sound := ⟨wf, plainA, tx⟩ }
    · obtain ⟨e1, e2, e3⟩ := newW ((wire_newer b b.send.una notSr notIss).mp nw)
      exact ⟨by show wnd.val = _; rw [e1, offVal], e2, e3⟩
    · obtain ⟨e1, e2, e3⟩ := oldW (Bool.eq_false_iff.mpr (fun yes =>
        nw ((wire_newer b b.send.una notSr notIss).mpr yes)))
      exact ⟨e1, e2, e3⟩

end TcpLayerTopJoin
