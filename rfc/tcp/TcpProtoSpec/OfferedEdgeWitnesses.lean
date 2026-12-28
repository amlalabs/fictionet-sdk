import TcpProtoSpec.ZeroWindow
import TcpProtoSpec.SendStream

/-!
# The send window's right edge: positive and negative witnesses

A difftest against FreeRTOS-Plus-TCP found the engine sending past every
right edge the peer offered. The peer, after a loss, sent pure ACKs at its
SND.NXT, ahead of our RCV.NXT; one of them set SND.WL1. Its retransmission of
the lost text then carried a newer SEG.ACK and a smaller window, from a
SEG.SEQ below SND.WL1, so the §3.10.7.4 update test rejected the window.
SND.UNA moved and SND.WND stayed, and SND.UNA + SND.WND slid right by the
octets acknowledged.

The log below is that trace scaled down (ISS 1000, IRS 5000, no scaling):

* the peer's <SYN,ACK> offers 20 octets: edge 1001 + 20 = 1021;
* we send octets 1001..1010;
* the peer's pure ACK at SEG.SEQ 5003 (ahead of our RCV.NXT 5001, its
  2 octets at 5001 lost) acknowledges 1006 with window 15: edge 1021, and
  SND.WL1 <- 5003;
* the peer's retransmission at SEG.SEQ 5001 of those 2 octets acknowledges
  1011 with window 11: edge 1022. SEG.SEQ 5001 < SND.WL1 5003, so the window
  is not taken. SND.UNA <- 1011, SND.WND stays 15: SND.UNA + SND.WND = 1026;
* we send 15 octets 1011..1025.

The highest edge the peer offered is 1022. Octets 1022..1025 lie past it.

* `buggy_valid`: every rule but `OfferedEdgeOk` accepts that log, so the
  spec before it (`ValidTrace` without the rule) accepted it. This is the
  gap: `DataWindowOk` checks against 1026.
* `buggy_invalid`: `ValidTrace` now rejects it.
* `buggy_rejected`: `OfferedEdgeOk` rejects the last send.
* `fixed_valid`, `fixed_edge_ok`: the engine's fixed behavior (SND.WND
  shrinks by the 5 octets acknowledged, edge stays 1021, it sends 1011..1020)
  meets both.
* `at_edge_ok`, `past_edge_rejected`: the rule's boundary is the offered edge
  1022 exactly, not the engine's 1021.
* `shrink_*`: the peer shrinks its window after we sent into the earlier edge.
  The retransmission of the octets now past the shrunk edge is accepted
  (§3.8.6 MAY-7); new data past the earlier edge is not.
* `conn_offered_edge_ok`, `probe_offered_edge_ok`: the rule holds on the
  satisfiability connection of `TcpProtoSpec.Satisfiable` and on the
  zero-window probe log of `TcpProtoSpec.ZeroWindow`, both valid logs, so it
  is satisfiable together with the rest of the spec. The probe is an empty
  segment at SND.UNA - 1 (`keepAliveForm`), exempt like a keep-alive.
* `preZ_state` .. `unaByte_invalid`: one octet at SND.UNA while the literal
  window is 15 and the effective window (to the last adopted edge) is 0.
  The old rule's per-octet SND.UNA exception accepted it, and so does
  `DataWindowOk`; the current rule rejects it, so the log is not correct: no
  new octet goes past the offered edge, and the probe is empty.
  `probe_timing` is the real probe, accepted by `ProbeTimingOk`.
* `offers20_events`, `offers20_timing`, `offers20_past_the_window`: the old
  segment offers 20 octets instead of 0. One octet or a FIN goes at once, and
  neither is the probe of a closed window; octets past the window are refused.
* `laterEdge_exact`, `offer_past_2_30`, `crossing_zero`: `lt32` orders the
  retained edge and a new offer correctly when both lie less than half the
  space past SND.UNA, including across 2^32 -> 0.
-/

namespace TcpProtoSpec.OfferedEdgeWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable

/-! ## The FreeRTOS trace, scaled down -/

/-- The peer's <SYN,ACK>, MSS 1460, window 20. -/
def synAck20 : Rx := rx 10 (wire rp lp 5000 1001 18 20 mss1460 []) [.mss 1460] 5001

/-- The ACK that completes the open. -/
def openAck : Tx := tx 11 (wire lp rp 1001 5001 16 65535 [] []) []

/-- Ten octets, 1001..1010. -/
def data10 : Tx := tx 12 (wire lp rp 1001 5001 24 65535 [] (List.replicate 10 104)) []

/-- The peer's pure ACK at its SND.NXT 5003, ahead of our RCV.NXT 5001: it
acknowledges 1006 and offers 15 octets, edge 1021. It sets SND.WL1 = 5003. -/
def aheadAck : Rx := rx 20 (wire rp lp 5003 1006 16 15 [] []) [] 5001

/-- The peer's retransmission of its 2 lost octets at 5001: it acknowledges
1011 and offers 11 octets, edge 1022. SEG.SEQ 5001 < SND.WL1 5003. -/
def retrans : Rx := rx 21 (wire rp lp 5001 1011 24 11 [] [119, 119]) [] 5001

def pre : List Event :=
  [.sent openSyn, .received synAck20, .sent openAck, .sent data10, .received aheadAck,
   .received retrans]

/-- What the engine sent before the fix: 15 octets from SND.UNA, 1011..1025. -/
def buggySend : Tx := tx 22 (wire lp rp 1011 5003 24 65535 [] (List.replicate 15 104)) []

/-- What the fixed engine sends: SND.WND 15 - 5 = 10, edge 1021, 1011..1020. -/
def fixedSend : Tx := tx 22 (wire lp rp 1011 5003 24 65535 [] (List.replicate 10 104)) []

/-- Eleven octets, 1011..1021: up to the offered edge 1022. -/
def atEdgeSend : Tx := tx 22 (wire lp rp 1011 5003 24 65535 [] (List.replicate 11 104)) []

/-- Twelve octets, 1011..1022: one past the offered edge. -/
def pastEdgeSend : Tx := tx 22 (wire lp rp 1011 5003 24 65535 [] (List.replicate 12 104)) []

/-- The state the trace reaches: SND.UNA 1011, the spec's SND.WND 15 (from
the pure ACK, SND.WL1 5003), so its edge is 1026; the highest offered edge is
1022. -/
theorem pre_state :
    (sndState agreed pre).una = 1011 ∧
    (sndState agreed pre).wnd = some (5003, 1006, 15) ∧
    peerAckWindow agreed pre = some (1011, 15) ∧
    maxOfferedEdge agreed pre = some 1022 := by
  decide +kernel

/-! ### The old spec accepts the buggy send -/

theorem ev1 : EventOk exNet exWireConfig agreed ([.sent openSyn], .received synAck20) := by
  event_rules []

theorem ev2 : EventOk exNet exWireConfig agreed (pre.take 2, .sent openAck) := by
  have h1 : openAck.loc.held = fun _ => false := rfl
  have h2 : openAck.seg.sackValues = [] := rfl
  have h3 : openAck.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (pre.take 2) = [.ackData] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem ev3 : EventOk exNet exWireConfig agreed (pre.take 3, .sent data10) := by
  have h1 : data10.loc.held = fun _ => false := rfl
  have h2 : data10.seg.sackValues = [] := rfl
  have h3 : data10.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (pre.take 3) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem ev4 : EventOk exNet exWireConfig agreed (pre.take 4, .received aheadAck) := by
  event_rules []

theorem ev5 : EventOk exNet exWireConfig agreed (pre.take 5, .received retrans) := by
  event_rules []

/-- The buggy send meets every rule of a sent segment but `OfferedEdgeOk`:
given that one, it is an `EventOk` entry. -/
theorem evBuggy (hedge : OfferedEdgeOk agreed pre buggySend.seg) :
    EventOk exNet exWireConfig agreed (pre, .sent buggySend) := by
  have h1 : buggySend.loc.held = fun _ => false := rfl
  have h2 : buggySend.seg.sackValues = [] := rfl
  have h3 : buggySend.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed pre = [] := by decide +kernel
  event_rules [h1, h2, h3, h4, hedge]

theorem evFixed : EventOk exNet exWireConfig agreed (pre, .sent fixedSend) := by
  have h1 : fixedSend.loc.held = fun _ => false := rfl
  have h2 : fixedSend.seg.sackValues = [] := rfl
  have h3 : fixedSend.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed pre = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem withPrefix_send (x : Tx) : withPrefix (pre ++ [.sent x]) =
    [([], .sent openSyn), ([.sent openSyn], .received synAck20), (pre.take 2, .sent openAck),
     (pre.take 3, .sent data10), (pre.take 4, .received aheadAck), (pre.take 5, .received retrans),
     (pre, .sent x)] := rfl

/-- The log `pre` with one send at its end is a correct log when that last
entry is: the rules over the whole log are decided on it. -/
macro "valid_send" ev:term : tactic => `(tactic| (
    unfold ValidTrace
    rw [exWireCfgOf_zero]
    refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide,
      by decide, by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
    · intro h
      exact absurd h (by decide +kernel)
    · apply ackDeadlinesOk_of_acked
      decide +kernel
    · apply ackCountOk_of_bounded
      decide +kernel
    · rw [withPrefix_send]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨ev0, ev1, ev2, ev3, ev4, ev5, $ev⟩))

/-- **The gap.** The new rule is the only one the buggy log breaks: with
`OfferedEdgeOk` granted for its last send, every entry meets its rules and
the log is correct, `DataWindowOk` included, since the spec's own SND.UNA +
SND.WND is 1026. Without `OfferedEdgeOk` in `SendRules` (the spec before
it), the log was accepted. -/
theorem buggy_valid :
    (OfferedEdgeOk agreed pre buggySend.seg →
      ValidTrace exWireCfgOf 0 exNet 0 agreed (pre ++ [.sent buggySend])) ∧
    DataWindowOk agreed pre buggySend.seg := by
  exact ⟨fun hedge => by valid_send (evBuggy hedge), by decide +kernel⟩

/-- **Negative, whole log.** With `OfferedEdgeOk` in `SendRules`, the log
that ends with the buggy send is not a correct log. -/
theorem buggy_invalid :
    ¬ ValidTrace exWireCfgOf 0 exNet 0 agreed (pre ++ [.sent buggySend]) := by
  intro h
  unfold ValidTrace at h
  have hev := h.2.2.2.2.2.2.2.2.2.2.2 (pre, .sent buggySend) (by rw [withPrefix_send]; simp)
  have hs : SendRules exNet (exWireCfgOf 0) agreed pre buggySend :=
    hev.2.2.2.2.2.2.2.1
  unfold SendRules at hs
  dsimp only at hs
  repeat (obtain ⟨-, hs⟩ := hs)
  exact (by decide +kernel : ¬ OfferedEdgeOk agreed pre buggySend.seg) hs

/-- **Negative.** `OfferedEdgeOk` rejects the buggy send: octet 1022 is at
the highest edge the peer offered, and 1023..1025 past it. -/
theorem buggy_rejected : ¬ OfferedEdgeOk agreed pre buggySend.seg := by
  decide +kernel

/-- **Positive.** The fixed engine's send (1011..1020, its edge 1021) gives a
correct log under the old spec and meets `OfferedEdgeOk`. -/
theorem fixed_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (pre ++ [.sent fixedSend]) ∧
    OfferedEdgeOk agreed pre fixedSend.seg := by
  exact ⟨by valid_send evFixed, by decide +kernel⟩

/-- **Boundary.** The rule's limit is the offered edge 1022 itself: eleven
octets (1011..1021) pass, twelve (1011..1022) do not. -/
theorem at_edge_ok : OfferedEdgeOk agreed pre atEdgeSend.seg := by
  decide +kernel

theorem past_edge_rejected :
    ¬ OfferedEdgeOk agreed pre pastEdgeSend.seg ∧ DataWindowOk agreed pre pastEdgeSend.seg := by
  decide +kernel

/-! ## The peer shrinks its window after we sent into the earlier edge

RFC 9293 §3.8.6: the receiver SHOULD NOT shrink the window, but the sender
MUST be robust against it, and MAY retransmit old data beyond
SND.UNA + SND.WND (MAY-7). -/

/-- Twenty octets, 1001..1020, up to the <SYN,ACK>'s edge 1021. -/
def data20 : Tx := tx 12 (wire lp rp 1001 5001 24 65535 [] (List.replicate 20 104)) []

/-- The peer acknowledges 1006 with window 5: edge 1011, left of 1021. -/
def shrinkAck : Rx := rx 20 (wire rp lp 5001 1006 16 5 [] []) [] 5001

def shrunk : List Event :=
  [.sent openSyn, .received synAck20, .sent openAck, .sent data20, .received shrinkAck]

/-- The retransmission of 1011..1020, now past the shrunk edge 1011. -/
def shrinkRetx : Tx := tx 1012 (wire lp rp 1011 5001 24 65535 [] (List.replicate 10 104)) []

/-- New data at 1021, past the earlier edge. -/
def shrinkNew : Tx := tx 1012 (wire lp rp 1021 5001 24 65535 [] [104]) []

theorem shrink_state :
    peerAckWindow agreed shrunk = some (1006, 5) ∧ maxOfferedEdge agreed shrunk = some 1021 := by
  decide +kernel

/-- **Positive.** The send into the earlier edge met the rule when it was
sent, and its retransmission past the shrunk edge still does. -/
theorem shrink_sent_ok :
    OfferedEdgeOk agreed (shrunk.take 3) data20.seg ∧
    OfferedEdgeOk agreed shrunk shrinkRetx.seg ∧ DataWindowOk agreed shrunk shrinkRetx.seg := by
  decide +kernel

/-- **Negative.** New data past every offered edge is rejected, by
`OfferedEdgeOk` and, here, by `DataWindowOk` too. -/
theorem shrink_new_rejected :
    ¬ OfferedEdgeOk agreed shrunk shrinkNew.seg ∧ ¬ DataWindowOk agreed shrunk shrinkNew.seg := by
  decide +kernel

/-! ## Satisfiable with the rest of the spec -/

/-- The satisfiability connection, a finished correct log, meets the rule at
every send. -/
theorem conn_offered_edge_ok :
    ValidFinishedTrace exWireCfgOf 0 exNet 0 Satisfiable.agreed conn ∧
    (withPrefix conn).all (fun pe => match pe.2 with
      | .sent t => decide (OfferedEdgeOk Satisfiable.agreed pe.1 t.seg)
      | _ => true) = true :=
  ⟨conn_finished, by decide +kernel⟩

/-- The zero-window probe log, a correct log, meets the rule: the offered
edge is 1001 + 0 = SND.UNA, and the probe is the empty segment at SND.UNA - 1
= 1000 (`keepAliveForm`), which carries no octet. The one-octet segment at
SND.UNA is past the edge and rejected. -/
theorem probe_offered_edge_ok :
    ValidTrace exWireCfgOf 0 exNet 0 Satisfiable.agreed
      (ZeroWindow.opened ++ [.sent (ZeroWindow.emptyProbeAt 4000)]) ∧
    maxOfferedEdge Satisfiable.agreed ZeroWindow.opened = some 1001 ∧
    (sndState Satisfiable.agreed ZeroWindow.opened).una = 1001 ∧
    OfferedEdgeOk Satisfiable.agreed ZeroWindow.opened (ZeroWindow.emptyProbeAt 4000).seg ∧
    ¬ OfferedEdgeOk Satisfiable.agreed ZeroWindow.opened (ZeroWindow.probeAt 4000).seg :=
  ⟨ZeroWindow.probed_valid, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem probe_is_eff_probe :
    effectiveWindow Satisfiable.agreed ZeroWindow.opened = some (1001, 0) ∧
    isEffProbe Satisfiable.agreed ZeroWindow.opened (ZeroWindow.probeAt 4000).seg = true ∧
    isProbe Satisfiable.agreed ZeroWindow.opened (ZeroWindow.probeAt 4000).seg = true := by
  decide +kernel

/-! ## An ordinary send at SND.UNA, past the offered edge

The log: open, the <SYN,ACK> offers 20 (edge 1021), we send 1001..1020, the
pure ACK at SEG.SEQ 5003 acknowledges 1006 with window 15 (SND.WL1 <- 5003),
then the peer's two octets at SEG.SEQ 5001 acknowledge 1021 with window 0.
SEG.SEQ 5001 < SND.WL1, so the literal window stays (WL1 5003, WL2 1006, 15):
`peerAckWindow` is (1021, 15). The highest offered edge is 1021 = SND.UNA, so
the effective width is 0. One millisecond later we send one octet at 1021.

An earlier rule exempted any octet at SND.UNA and accepted it, and
`DataWindowOk` accepts it (the literal window is 15). The current
`OfferedEdgeOk` has no exception for it: 1021 is not before the offered edge
1021, so the send is rejected and the log is not correct. The probe of a
closed window is an empty segment at SND.UNA - 1, and no new octet goes past
the offered edge. -/

/-- The peer's two octets at 5001: they acknowledge 1021 and offer 0. -/
def retransZero : Rx := rx 21 (wire rp lp 5001 1021 24 0 [] [119, 119]) [] 5001

def preZ : List Event :=
  [.sent openSyn, .received synAck20, .sent openAck, .sent data20, .received aheadAck,
   .received retransZero]

/-- One octet at SND.UNA 1021, sent 1 ms after the effective window closed. -/
def unaByte : Tx := tx 22 (wire lp rp 1021 5003 24 65535 [] [104]) []

/-- The rule before this change, kept here only to compare: any octet at
SND.UNA was exempt. -/
def oldOfferedEdgeOk (a : Agreed) (p : List Event) (s : Segment) : Bool :=
  keepAliveForm (sndState a p) s || s.header.flags.rst ||
  match maxOfferedEdge a p with
  | none => true
  | some e => (List.range s.data.length).all fun i =>
      lt32 (s.firstDataSeq + UInt32.ofNat i) e || s.firstDataSeq + UInt32.ofNat i == (sndState a p).una

theorem preZ_state :
    (sndState agreed preZ).una = 1021 ∧
    (sndState agreed preZ).wnd = some (5003, 1006, 15) ∧
    peerAckWindow agreed preZ = some (1021, 15) ∧
    maxOfferedEdge agreed preZ = some 1021 ∧
    effectiveWindow agreed preZ = some (1021, 0) ∧
    isProbe agreed preZ unaByte.seg = true ∧
    isEffProbe agreed preZ unaByte.seg = true := by
  decide +kernel

/-- The old rule and `DataWindowOk` accept the octet; the current rule
rejects it. -/
theorem unaByte_rules :
    oldOfferedEdgeOk agreed preZ unaByte.seg = true ∧
    ¬ OfferedEdgeOk agreed preZ unaByte.seg ∧ DataWindowOk agreed preZ unaByte.seg := by
  decide +kernel

/-- Two octets from SND.UNA are no probe: the current rule rejects them, and
so did the old one (1022 is past the edge). -/
theorem twoBytes_rejected :
    ¬ OfferedEdgeOk agreed preZ (tx 22 (wire lp rp 1021 5003 24 65535 [] [104, 104]) []).seg ∧
    DataWindowOk agreed preZ (tx 22 (wire lp rp 1021 5003 24 65535 [] [104, 104]) []).seg := by
  decide +kernel

theorem evZ3 : EventOk exNet exWireConfig agreed (preZ.take 3, .sent data20) := by
  have h1 : data20.loc.held = fun _ => false := rfl
  have h2 : data20.seg.sackValues = [] := rfl
  have h3 : data20.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (preZ.take 3) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem evZ4 : EventOk exNet exWireConfig agreed (preZ.take 4, .received aheadAck) := by
  event_rules []

theorem evZ5 : EventOk exNet exWireConfig agreed (preZ.take 5, .received retransZero) := by
  event_rules []

/-- **Negative, whole log.** The seven-entry log is not a correct log:
`OfferedEdgeOk` rejects the octet at SND.UNA. -/
theorem unaByte_invalid :
    ¬ ValidTrace exWireCfgOf 0 exNet 0 agreed (preZ ++ [.sent unaByte]) := by
  have hpre : withPrefix (preZ ++ [.sent unaByte]) =
      [([], .sent openSyn), ([.sent openSyn], .received synAck20), (preZ.take 2, .sent openAck),
       (preZ.take 3, .sent data20), (preZ.take 4, .received aheadAck),
       (preZ.take 5, .received retransZero), (preZ, .sent unaByte)] := rfl
  intro h
  unfold ValidTrace at h
  have hev := h.2.2.2.2.2.2.2.2.2.2.2 (preZ, .sent unaByte) (by rw [hpre]; simp)
  have hs : SendRules exNet (exWireCfgOf 0) agreed preZ unaByte :=
    hev.2.2.2.2.2.2.2.1
  unfold SendRules at hs
  dsimp only at hs
  repeat (obtain ⟨-, hs⟩ := hs)
  exact (by decide +kernel : ¬ OfferedEdgeOk agreed preZ unaByte.seg) hs

/-! ### The same log with an old segment that offers a window

The peer's two octets at 5001 acknowledge 1021 and offer 20 octets, the edge
1041. SEG.SEQ 5001 < SND.WL1 5003, so SND.WND stays 15 and the effective width
is 0, as above. But the peer announced a window that takes 1021, and 1021 is
within SND.UNA + SND.WND = 1036. New data or a FIN there goes into an open
window; it probes none. -/

def retransOpen : Rx := rx 21 (wire rp lp 5001 1021 24 20 [] [119, 119]) [] 5001

def offers20 : List Event := preZ.take 5 ++ [.received retransOpen]

/-- The FIN alone at SND.UNA 1021, 1 ms after the old segment. -/
def finOpen : Tx := tx 22 (wire lp rp 1021 5003 17 65535 [] []) []

theorem offers20_state :
    peerAckWindow agreed offers20 = some (1021, 15) ∧
    effectiveWindow agreed offers20 = some (1021, 0) ∧
    maxOfferedEdge agreed offers20 = some 1041 ∧
    isEffProbe agreed offers20 unaByte.seg = true ∧
    isEffProbe agreed offers20 finOpen.seg = true := by
  decide +kernel

theorem evOpenByte : EventOk exNet exWireConfig agreed (offers20, .sent unaByte) := by
  have h1 : unaByte.loc.held = fun _ => false := rfl
  have h2 : unaByte.seg.sackValues = [] := rfl
  have h3 : unaByte.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed offers20 = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem evOpenFin : EventOk exNet exWireConfig agreed (offers20, .sent finOpen) := by
  have h1 : finOpen.loc.held = fun _ => false := rfl
  have h2 : finOpen.seg.sackValues = [] := rfl
  have h3 : finOpen.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed offers20 = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

/-- **Positive.** The octet and the FIN meet every rule of a sent segment. -/
theorem offers20_events :
    EventOk exNet exWireConfig agreed (preZ.take 5, .received retransOpen) ∧
    EventOk exNet exWireConfig agreed (offers20, .sent unaByte) ∧
    OfferedEdgeOk agreed offers20 unaByte.seg ∧
    EventOk exNet exWireConfig agreed (offers20, .sent finOpen) ∧
    OfferedEdgeOk agreed offers20 finOpen.seg :=
  ⟨by event_rules [], evOpenByte, by decide +kernel, evOpenFin, by decide +kernel⟩

/-- **Negative.** 1036 is past SND.UNA + SND.WND, though before the edge. -/
theorem offers20_past_the_window :
    DataWindowOk agreed offers20
      (tx 22 (wire lp rp 1021 5003 24 65535 [] (List.replicate 15 104)) []).seg ∧
    ¬ DataWindowOk agreed offers20
      (tx 22 (wire lp rp 1021 5003 24 65535 [] (List.replicate 16 104)) []).seg := by
  decide +kernel

/-- The endpoint log of `offers20`. -/
def epOffers20 : List (Entry Unit) :=
  [.sent openSyn ZeroWindow.sendMore, .received synAck20 ZeroWindow.recvMore,
   .sent openAck ZeroWindow.sendMore, .sent data20 ZeroWindow.sendMore,
   .received aheadAck ZeroWindow.recvMore, .received retransOpen ZeroWindow.recvMore]

/-- That log and one more send. -/
def epOpen (x : Tx) : List (Entry Unit) := epOffers20 ++ [.sent x ZeroWindow.sendMore]

theorem prefixes_epOpen (x : Tx) : prefixes (epOpen x) =
    [([], .sent openSyn ZeroWindow.sendMore),
     (epOffers20.take 1, .received synAck20 ZeroWindow.recvMore),
     (epOffers20.take 2, .sent openAck ZeroWindow.sendMore),
     (epOffers20.take 3, .sent data20 ZeroWindow.sendMore),
     (epOffers20.take 4, .received aheadAck ZeroWindow.recvMore),
     (epOffers20.take 5, .received retransOpen ZeroWindow.recvMore),
     (epOffers20, .sent x ZeroWindow.sendMore)] := rfl

theorem epOpen_timing (x : Tx) : ProbeTimingOk EndpointSatisfiable.ecfg agreed (epOpen x) := by
  intro pe hpe
  rw [prefixes_epOpen] at hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | trivial
    | (intro probe
       simp only [isWindowProbe, Bool.and_eq_true] at probe
       exact absurd probe.1.1 (by decide +kernel))

/-- **Positive, endpoint.** The octet and the FIN go 1 ms after the old
segment and meet the probes' timing rule. -/
theorem offers20_timing :
    ProbeTimingOk EndpointSatisfiable.ecfg agreed (epOpen unaByte) ∧
    ProbeTimingOk EndpointSatisfiable.ecfg agreed (epOpen finOpen) :=
  ⟨epOpen_timing unaByte, epOpen_timing finOpen⟩

/-! ### The real zero-window probe at the endpoint -/

/-- The open with a zero window, SEND of one octet at 20, then the empty probe
at 4000. -/
def epProbe : List (Entry Unit) :=
  [.sent openSyn ZeroWindow.sendMore, .received ZeroWindow.zeroSynAck ZeroWindow.recvMore,
   .sent ZeroWindow.openAck ZeroWindow.sendMore, .user 20 (.send [104] false false),
   .sent (ZeroWindow.emptyProbeAt 4000) ZeroWindow.sendMore]

theorem prefixes_epProbe : prefixes epProbe =
    [([], .sent openSyn ZeroWindow.sendMore),
     (epProbe.take 1, .received ZeroWindow.zeroSynAck ZeroWindow.recvMore),
     (epProbe.take 2, .sent ZeroWindow.openAck ZeroWindow.sendMore),
     (epProbe.take 3, .user 20 (.send [104] false false)),
     (epProbe.take 4, .sent (ZeroWindow.emptyProbeAt 4000) ZeroWindow.sendMore)] := rfl

/-- **Positive, endpoint.** The probe meets `ProbeTimingOk`: the window
closed at 10 and the probe goes at 4000, more than one RTO later. -/
theorem probe_timing :
    isWindowProbe Satisfiable.agreed (epProbe.take 4) (ZeroWindow.emptyProbeAt 4000).seg = true ∧
    ProbeTimingOk EndpointSatisfiable.ecfg Satisfiable.agreed epProbe := by
  have hr : (rtoAfter EndpointSatisfiable.ecfg.rto Satisfiable.agreed (epProbe.take 4)).rto = 1000 := by
    decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro pe hpe
  rw [prefixes_epProbe] at hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl
  · intro h; exact absurd h (by decide +kernel)
  · trivial
  · intro h; exact absurd h (by decide +kernel)
  · trivial
  · intro _ z hz
    have hz' : zeroSinceEff Satisfiable.agreed (proj (epProbe.take 4)) = some 10 := by decide +kernel
    rw [hz'] at hz
    cases hz
    simp only [hr]
    split
    · decide +kernel
    all_goals
      rename_i heq
      have hl := congrArg List.isEmpty heq
      simp only [List.isEmpty_cons] at hl
      exact absurd hl (by decide +kernel)

/-! ## Comparability of edges in sequence space

`maxOfferedEdge` keeps the larger edge by `lt32`, which is the true order only
for numbers less than half the sequence space apart. Measured from SND.UNA
before an ACK is processed:

* the retained edge E lies in [SND.UNA, SND.UNA + 2^30): every ACK that moved
  SND.UNA to SEG.ACK offered SEG.ACK + SEG.WND ≥ SEG.ACK, so E ≥ SND.UNA, and
  E - SND.UNA ≤ the window that offered E, at most 65535 · 2^14 < 2^30;
* a usable offer SEG.ACK + SEG.WND, with SND.UNA ≤ SEG.ACK ≤ SND.NXT, lies in
  [SND.UNA, SND.UNA + 2^31): SND.NXT - SND.UNA ≤ E - SND.UNA + 2 (data stops
  at E but for the probe octet; the FIN takes one more), and SEG.WND < 2^30.
  It does NOT always lie within SND.UNA + 2^30: `offer_past_2_30` below.

`laterEdge_exact` shows `lt32` is exact on those ranges: the kept edge is
the one farther from SND.UNA. That the edges of every valid log lie in those
ranges is the invariant argued above; it is not yet proved over `ValidTrace`.
-/

/-- `laterEdge` keeps the edge farther from a common base when the retained
edge is within 2^30 of it and the offer within 2^31. -/
theorem laterEdge_exact (u : UInt32) {a b : Nat} (ha : a ≤ 2 ^ 30) (hb : b < 2 ^ 31) :
    laterEdge (some (u + UInt32.ofNat a)) (some (u + UInt32.ofNat b)) =
      some (u + UInt32.ofNat (max a b)) := by
  show some (if lt32 (u + UInt32.ofNat a) (u + UInt32.ofNat b) = true then _ else _) = _
  by_cases hab : a ≤ b
  · rw [SendStream.lt32_pos u hab (by omega)]
    by_cases h : a < b
    · simp [h, Nat.max_eq_right hab]
    · have : a = b := by omega
      subst this
      simp
  · have hba : b ≤ a := by omega
    rw [SendStream.lt32_pos_rev u hba (by omega)]
    simp [Nat.max_eq_left hba]

/-- The bound the offers need is 2^31, not 2^30: with the largest scaled
window 65535 · 2^14 = 2^30 - 2^14 offered from SND.UNA and all of it sent,
an ACK of everything offering the same window reaches 2^31 - 2^15 past the
old SND.UNA. `lt32` still orders it right. The base sits just before 2^32,
so both edges cross zero. -/
theorem offer_past_2_30 :
    let u : UInt32 := 0xF0000000
    let e := u + UInt32.ofNat (2 ^ 30 - 2 ^ 14)
    let c := e + UInt32.ofNat (2 ^ 30 - 2 ^ 14)
    2 ^ 30 < (c - u).toNat ∧ e.toNat < u.toNat ∧ laterEdge (some e) (some c) = some c := by
  decide +kernel

/-! ### Crossing zero: retention and replacement

SND.UNA sits 296 below 2^32. The <SYN,ACK> offers 200 octets from ISS + 1,
an edge before zero; we send 200 octets; the first ACK offers less than the
retained edge (it is retained); the second ACK, of everything, offers an edge
past zero (it replaces the retained one, though smaller as an unsigned
number); a third offers less again, past zero (the edge past zero is
retained). -/

def issZ : UInt32 := 0xFFFFFED7

def synZ : Tx := tx 0 (wire lp rp issZ 0 2 65535 mss1460 []) [.mss 1460]
def synAckZ : Rx := rx 10 (wire rp lp 5000 (issZ + 1) 18 200 mss1460 []) [.mss 1460] 5001
def ackZ : Tx := tx 11 (wire lp rp (issZ + 1) 5001 16 65535 [] []) []
def dataZ : Tx := tx 12 (wire lp rp (issZ + 1) 5001 24 65535 [] (List.replicate 200 104)) []
/-- Acknowledges 100 octets with window 50: edge issZ + 151, behind the
retained issZ + 201. -/
def retainZ : Rx := rx 20 (wire rp lp 5001 (issZ + 101) 16 50 [] []) [] 5001
/-- Acknowledges all 200 with window 400: edge issZ + 601, past zero. -/
def replaceZ : Rx := rx 21 (wire rp lp 5001 (issZ + 201) 16 400 [] []) [] 5001
/-- Acknowledges nothing new with window 100: edge issZ + 301, past zero and
behind issZ + 601. -/
def retainAfterZ : Rx := rx 22 (wire rp lp 5001 (issZ + 201) 16 100 [] []) [] 5001

def logZ : List Event :=
  [.sent synZ, .received synAckZ, .sent ackZ, .sent dataZ, .received retainZ, .received replaceZ,
   .received retainAfterZ]

theorem crossing_zero :
    issZ + 201 = 0xFFFFFFA0 ∧ issZ + 601 = 304 ∧ issZ + 301 = 4 ∧
    maxOfferedEdge agreed (logZ.take 4) = some (issZ + 201) ∧
    maxOfferedEdge agreed (logZ.take 5) = some (issZ + 201) ∧
    maxOfferedEdge agreed (logZ.take 6) = some 304 ∧
    maxOfferedEdge agreed logZ = some 304 ∧
    (sndState agreed logZ).una = issZ + 201 ∧
    effectiveWindow agreed (logZ.take 5) = some (issZ + 101, 50) ∧
    effectiveWindow agreed logZ = some (issZ + 201, 100) := by
  decide +kernel

/-! ## The adopted edge after a shrink or a probe acknowledgment -/

def probeBefore : List Event := ZeroWindow.opened ++ [.sent (ZeroWindow.emptyProbeAt 4000)]
/-- The peer's answer to the empty probe: nothing new acknowledged, its
window open to ten octets. -/
def probeAck : Rx := rx 4001 (wire rp lp 5001 1001 16 10 [] []) [] 5001

theorem probe_ack_event : EventOk exNet exWireConfig agreed (probeBefore, .received probeAck) := by
  event_rules []

theorem probe_ack_edges :
    maxOfferedEdge agreed probeBefore = some 1001 ∧
    (sndState agreed (probeBefore ++ [.received probeAck])).una = 1001 ∧
    maxOfferedEdge agreed (probeBefore ++ [.received probeAck]) = some 1011 ∧
    effectiveWindow agreed probeBefore = some (1001, 0) ∧
    effectiveWindow agreed (probeBefore ++ [.received probeAck]) = some (1001, 10) := by
  decide +kernel

theorem probe_ack_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (probeBefore ++ [.received probeAck]) := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide,
    by decide, by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · have events : withPrefix (probeBefore ++ [.received probeAck]) =
        [([], .sent openSyn), ([.sent openSyn], .received ZeroWindow.zeroSynAck),
         ([.sent openSyn, .received ZeroWindow.zeroSynAck], .sent ZeroWindow.openAck),
         (ZeroWindow.opened, .sent (ZeroWindow.emptyProbeAt 4000)),
         (probeBefore, .received probeAck)] := rfl
    rw [events]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ZeroWindow.ev1, ZeroWindow.ev2, ZeroWindow.ev3, probe_ack_event⟩

def acceptedZeroAck : Rx := rx 20 (wire rp lp 5001 1006 16 0 [] []) [] 5001
def acceptedShrink : List Event :=
  [.sent openSyn, .received synAck20, .sent openAck, .sent data20, .received acceptedZeroAck]

theorem accepted_shrink_state :
    peerAckWindow agreed acceptedShrink = some (1006, 0) ∧
    maxOfferedEdge agreed acceptedShrink = some 1021 ∧
    effectiveWindow agreed acceptedShrink = some (1006, 0) ∧
    isEffProbe agreed acceptedShrink
      (tx 1020 (wire lp rp 1006 5001 24 65535 [] [104]) []).seg = true := by
  decide +kernel

theorem accepted_shrink_event :
    EventOk exNet exWireConfig agreed (acceptedShrink.take 4, .received acceptedZeroAck) := by
  event_rules []

theorem accepted_shrink_valid : ValidTrace exWireCfgOf 0 exNet 0 agreed acceptedShrink := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide,
    by decide, by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · have events : withPrefix acceptedShrink =
        [([], .sent openSyn), ([.sent openSyn], .received synAck20),
         (acceptedShrink.take 2, .sent openAck), (acceptedShrink.take 3, .sent data20),
         (acceptedShrink.take 4, .received acceptedZeroAck)] := rfl
    rw [events]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, ev2, evZ3, accepted_shrink_event⟩

/-! ## An initial SYN does not acknowledge our send sequence space -/

/-- A simultaneous-open SYN carries no ACK, so its raw ACK field is zero. -/
def crossingSyn : Rx := rx 10 (wire rp lp 5000 0 2 20 mss1460 []) [.mss 1460] 0

def beforeSynAck : List Event := [.sent openSyn, .received crossingSyn]

theorem crossing_syn_event :
    EventOk exNet exWireConfig agreed ([.sent openSyn], .received crossingSyn) := by
  event_rules []

/-- The raw protocol tuple retains the header ACK. The pre-acknowledgment
window still has its full unscaled width, anchored at our unacknowledged SYN. -/
theorem crossing_syn_window :
    (sndState agreed beforeSynAck).synAcked = false ∧
    (sndState agreed beforeSynAck).una = 1000 ∧
    (sndState agreed beforeSynAck).wnd = some (5000, 0, 20) ∧
    peerAckWindow agreed beforeSynAck = some (1000, 20) ∧
    effectiveWindow agreed beforeSynAck = some (1000, 20) ∧
    maxOfferedEdge agreed beforeSynAck = some 1020 := by
  decide +kernel

end TcpProtoSpec.OfferedEdgeWitnesses
