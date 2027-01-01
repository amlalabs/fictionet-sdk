import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Offers
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Row.Edge.Handshake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_snoc_received sndState_agreed_noProc)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentEstFields (SynSentSnd maxWnd_noProc ofNat_succ owedReplies_synAck
  demandedReply_process_ne_rst ackAllowance_snoc_rx)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingFields

/-! # SYN-SENT crossing `<SYN>`: the fields of the SYN-RECEIVED row's match

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without ACK
moves the connection to SYN-RECEIVED, sets IRS = SEG.SEQ and RCV.NXT =
SEG.SEQ + 1, and owes `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>`.

The fields of `crossingNeeds` (`TcpLayerTopHandshakeSynSentCrossingRowOk`)
for the row `row'` the crossing branch leaves and the record
`crossingInc inc a' x m`, from the SYN-SENT row `row` and its match.

The send side: SND.UNA = ISS, SND.MAX = ISS + 1 (only our SYN sent), and the
SYN takes no acknowledgment, so the log's SND.UNA, SND.NXT and SYN latch stay
and the window comes from the SYN (`sndState_snoc_crossing`); the connection
is in SYN-RECEIVED, not established (`phase_snoc_crossing`).
-/

theorem crossingInc_agreed (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    (crossingInc inc a' x m).agreed = a' := rfl

theorem crossingInc_start (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    (crossingInc inc a' x m).start = inc.start := rfl

/-! ## The log after the crossing `<SYN>` -/

/-- No send window is taken from the peer while no segment is processed. -/
theorem wnd_noProc (a : Agreed) :
    ∀ (p : List Event), NoProc p → (sndState a p).wnd = none := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hnp
    have ih' := ih (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hnp)
    rw [ZeroWindow.sndState_append]
    cases e with
    | received r =>
      have hb : (r.d.action == .process) = false := beq_false_of_ne (noProc_snoc_received hnp)
      simp [sndStep, hb, ih']
    | sent t =>
      simp only [sndStep]
      split
      · exact ih'
      · split
        · split <;> simp [ih']
        · simp [ih']
    | _ => simp [sndStep, ih']

/-- The peer's SYN is the crossing `<SYN>`: no arrival was processed before. -/
theorem peerSyn_snoc_crossing {p : List Event} {x : Rx} (hnp : NoProc p)
    (hsyn : x.seg.isSyn = true) (hact : x.d.action = .process) :
    peerSyn (p ++ [.received x]) = some x := by
  have hps := TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp
  unfold peerSyn at hps ⊢
  rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.find?_append, hps]
  simp [hsyn, hact]

/-- The send variables after a processed initial `<SYN>` (RFC 9293 section
3.10.7.3: SND.WND, SND.WL1 and SND.WL2 from the segment; SND.UNA, SND.NXT and
the SYN latch unchanged, the SYN acknowledges nothing). -/
theorem sndState_snoc_crossing (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true) (hiss : (sndState a p).iss.isSome = true)
    (hwnd : (sndState a p).wnd = none) :
    sndState a (p ++ [.received x]) =
      { sndState a p with
        wnd := some (x.seg.header.seq, x.seg.header.ack, peerWindow x.seg 0)
        effWnd := peerWindow x.seg 0
        maxWnd := max (sndState a p).maxWnd (peerWindow x.seg 0) } := by
  rw [ZeroWindow.sndState_append]
  simp [sndStep, hact, hackf, hinit, hiss, hwnd]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore}

/-- `sndState_snoc_crossing` on the SYN-SENT record, under the Agreed `a'`. -/
theorem sndState_crossingInc (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true) :
    sndState a' (inc.proto ++ [.received x]) =
      { sndState inc.agreed inc.proto with
        wnd := some (x.seg.header.seq, x.seg.header.ack, peerWindow x.seg 0)
        effWnd := peerWindow x.seg 0
        maxWnd := max (sndState inc.agreed inc.proto).maxWnd (peerWindow x.seg 0) } := by
  have hsw := sndState_agreed_noProc inc.agreed a' _ hnp
  rw [sndState_snoc_crossing a' inc.proto x hact hackf hinit
    (by rw [← hsw]; simp [hs.iss]) (by rw [← hsw]; exact wnd_noProc _ _ hnp), ← hsw]

/-- The connection is in SYN-RECEIVED after the crossing `<SYN>`: the peer's
SYN processed, our SYN not acknowledged, no FIN of ours. -/
theorem phase_snoc_crossing (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hsyn : x.seg.isSyn = true) (hinit : x.seg.isInitialSyn = true)
    (hfin : ourFinSeq inc.proto = none) :
    phase a' (inc.proto ++ [.received x]) = .synReceived := by
  have hps := peerSyn_snoc_crossing hnp hsyn hact
  have hfs : ourFinSeq (inc.proto ++ [.received x]) = ourFinSeq inc.proto := by
    unfold ourFinSeq
    rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hsa : (sndState a' (inc.proto ++ [.received x])).synAcked = false := by
    rw [sndState_crossingInc hs hnp hact hackf hinit]
    exact hs.synAcked
  unfold phase established
  rw [hps, hfs, hfin, hsa]
  simp

/-- Not established after the crossing `<SYN>`. -/
theorem not_established_crossing (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true) :
    established a' (inc.proto ++ [.received x]) = false := by
  unfold established
  rw [sndState_crossingInc hs hnp hact hackf hinit]
  show ((peerSyn (inc.proto ++ [.received x])).isSome && (sndState inc.agreed inc.proto).synAcked) = false
  rw [hs.synAcked, Bool.and_false]

/-! ## The kept log reads' named inputs (`crossing_fieldKept`) -/

/-- No FIN of ours is on the SYN-SENT log while the row has sent none. -/
theorem crossing_ourFinSeq_none (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hnot : ∀ at', row.send.fin ≠ conn.Fin.Sent at') :
    ourFinSeq inc.proto = none := by
  have h := rowMatchesInc_field hm .fin_sent_iff
  simp only [Fld.holds] at h
  refine (h (by rw [hst]; trivial)).2 ?_
  cases hf : row.send.fin with
  | None => exact Or.inl rfl
  | Queued => exact Or.inr rfl
  | Sent at' => exact absurd hf (hnot at')

/-- The crossing `<SYN>` acknowledges nothing: the acknowledged stream offset
stays (`crossing_fieldKept`'s `hoff`). -/
theorem crossing_hoff (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true) :
    ackedStreamOffset a' (inc.proto ++ [.received x]) = ackedStreamOffset inc.agreed inc.proto := by
  have hsw := sndState_agreed_noProc inc.agreed a' _ hnp
  rw [TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received]
  simp only [sndState_crossingInc hs hnp hact hackf hinit, ← hsw,
    TcpLayerTopHandshakePreEstRxTrace.lt32_self_false, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte]
  exact (TcpLayerTopHandshakeSynSentAgreedUserCommon.ackedStreamOffset_noProc inc.agreed a' hnp).symm

/-- `owed_sync`: the crossing `<SYN>` owes our SYN,ACK (RFC 9293 section
3.10.7.3: "form a SYN,ACK segment <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK> and
send it"), and the row's SND.NXT is back at ISS to send it. -/
theorem crossing_owed_sync (hnp : NoProc inc.proto) (hact : x.d.action = .process)
    (hph : phase inc.agreed inc.proto = .synSent)
    (howed0 : owedReplies inc.agreed inc.proto = [])
    (hackf : x.seg.header.flags.ack = false)
    (hnext : row'.send.next = row'.send.iss) :
    Fld.owed_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds]
  intro _ r hr
  rw [crossingInc_agreed, crossingInc_proto, owedReplies_synAck hnp hact, howed0] at hr
  have hph' : phase a' inc.proto = .synSent := by
    rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' hnp, hph]
  cases hd : demandedReply a' inc.proto x with
  | none => rw [hd] at hr; cases hr
  | some q =>
    rw [hd] at hr
    simp only [List.nil_append, List.mem_singleton] at hr
    subst hr
    unfold demandedReply at hd
    rw [hact, hph', hackf] at hd
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    cases hd
    exact Or.inr (Or.inr ⟨rfl, hnext⟩)

/-- `ack_timer_unacked`: the delayed-ACK timer the SYN-SENT row left is off. -/
theorem crossing_ack_timer_unacked (hackt : row'.timers.ack = seq.FAR) :
    Fld.ack_timer_unacked.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds]
  intro _ _ hne
  exact absurd hackt hne

/-- `kept_fin_backed` when the row keeps no peer FIN out of order. -/
theorem crossing_kept_fin_backed (hkf : keptPeerFin row' = none) :
    Fld.kept_fin_backed.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds]
  intro _ h
  rw [hkf] at h
  cases h

theorem crossing_phase_eq (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hsyn : x.seg.isSyn = true) (hinit : x.seg.isInitialSyn = true)
    (hfin : ourFinSeq inc.proto = none) (hst' : row'.state = .SynReceived) :
    Fld.phase_eq.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  rw [phase_snoc_crossing hs hnp hact hackf hsyn hinit hfin]
  unfold rowPhase
  rw [hst']

/-- `cong_sync` says nothing before the connection is established. -/
theorem crossing_cong_sync (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto,
    not_established_crossing hs hnp hact hackf hinit]
  intro _ h
  cases h

/-- `last_send_rto` says nothing before the connection is established. -/
theorem crossing_last_send_rto (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true) :
    Fld.last_send_rto.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto,
    not_established_crossing hs hnp hact hackf hinit]
  intro _ h
  cases h

/-- `snd_sync`: SND.UNA, SND.NXT and the SYN latch as before (only our SYN
sent, nothing acknowledged), and SND.WND, SND.WL1, SND.WL2 and the largest
window from the crossing `<SYN>`. -/
theorem crossing_snd_sync (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true)
    (huna0 : row.send.una = row.send.iss) (hmax : row.send.max.val = row.send.iss.val + 1)
    (hiss : row'.send.iss = row.send.iss) (huna : row'.send.una = row.send.una)
    (hmx : row'.send.max = row.send.max)
    (hwin : peerWindow x.seg 0 = row'.send.window.val)
    (hmw : peerWindow x.seg 0 = row'.send.max_window.val)
    (hwl1 : x.seg.header.seq = UInt32.ofNat row'.send.wl1.val)
    (hwl2 : x.seg.header.ack = UInt32.ofNat row'.send.wl2.val) :
    Fld.snd_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ _
  rw [sndState_crossingInc hs hnp hact hackf hinit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (sndState inc.agreed inc.proto).iss = _
    rw [hs.iss, hiss]
  · show (sndState inc.agreed inc.proto).una = _
    rw [hs.una, huna, huna0]
  · show (sndState inc.agreed inc.proto).nxt = _
    rw [hs.nxt, hmx, hmax, ofNat_succ]
  · show (sndState inc.agreed inc.proto).synAcked = _
    rw [hs.synAcked, hiss, huna, huna0]
    simp
  · show max (sndState inc.agreed inc.proto).maxWnd (peerWindow x.seg 0) = _
    rw [maxWnd_noProc inc.agreed inc.proto hnp, hmw]
    simp
  · intro _ wl1 wl2 wnd hw
    have hw' : (x.seg.header.seq, x.seg.header.ack, peerWindow x.seg 0) = (wl1, wl2, wnd) :=
      Option.some.inj hw
    simp only [Prod.mk.injEq] at hw'
    obtain ⟨rfl, rfl, rfl⟩ := hw'
    exact ⟨hwl1, hwl2, hwin⟩
  · intro _ _ _ hn
    cases hn

/-- The first window is that of the crossing `<SYN>`, and its right edge from SND.UNA is the highest
one offered (`edge_sync`). -/
theorem crossing_edge_sync (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true)
    (huna0 : row.send.una = row.send.iss) (hiss : row'.send.iss = row.send.iss)
    (huna : row'.send.una = row.send.una) (maxLim : row.send.iss.val < seq.LIMIT.val)
    (taken : peerWindow x.seg 0 = row'.send.taken.val) (width : row'.send.taken.val ≤ 65535)
    (edge : row'.send.edge = core.num.U64.saturating_add row.send.una row'.send.taken) :
    Fld.edge_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ _
  have sameSnd := sndState_agreed_noProc a' inc.agreed _ hnp
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have start : row'.send.una = row'.send.iss := by rw [huna, huna0, hiss]
  have right : row'.send.edge.val = row'.send.una.val + row'.send.taken.val := by
    rw [edge, core.num.U64.saturating_add_val_eq, huna, huna0]
    scalar_tac
  rw [sndState_crossingInc hs hnp hact hackf hinit,
    TcpLayerEdge.maxOfferedEdge_crossing hnp hact hackf hinit (by rw [sameSnd, hs.iss]; rfl)
      (wnd_noProc _ _ hnp),
    sameSnd, hs.una, ← huna0, ← huna, taken]
  exact .of_first right (by omega) (fun h => by rw [start] at h; exact absurd h (Nat.lt_irrefl _))

/-- `sent_before`: no octet past SND.MAX = ISS + 1 has been sent. -/
theorem crossing_sent_before {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat}
    (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true)
    (huna0 : row.send.una = row.send.iss) (hmax : row.send.max.val = row.send.iss.val + 1)
    (hiss : row'.send.iss = row.send.iss) (huna : row'.send.una = row.send.una)
    (hmx : row'.send.max = row.send.max)
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a' (inc.proto ++ [.received x])) :
    Fld.sent_before.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hsnd := sndState_crossingInc (a' := a') hs hnp hact hackf hinit
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ y hy hlt
  have hts : textStart row' = row.send.iss.val + 1 := by
    unfold textStart
    rw [huna, huna0, hiss]
    exact Nat.max_eq_right (Nat.le_succ _)
  have hu : (sndState a' (inc.proto ++ [.received x])).una = UInt32.ofNat row'.send.una.val := by
    rw [hsnd]
    show (sndState inc.agreed inc.proto).una = _
    rw [hs.una, huna, huna0]
  have hn : (sndState a' (inc.proto ++ [.received x])).nxt = UInt32.ofNat row'.send.max.val := by
    rw [hsnd]
    show (sndState inc.agreed inc.proto).nxt = _
    rw [hs.nxt, hmx, hmax, ofNat_succ]
  have hfalse : sentBefore a' (inc.proto ++ [.received x]) (UInt32.ofNat y) = false := by
    refine TcpLayerTopDataUserHelpers.sentBefore_false_of_ge_max hv
      (una := row'.send.una.val) (max := row'.send.max.val) (Or.inr ⟨hu, hn, ?_, ?_⟩) ?_ ?_
    · rw [huna, hmx, huna0]; omega
    · rw [huna, hmx, huna0]; omega
    · rw [hmx, hmax, ← hts]; exact hy
    · exact Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
  rw [hfalse]
  have hge : row'.send.max.val ≤ y := by rw [hmx, hmax, ← hts]; exact hy
  simp only [Bool.false_eq, decide_eq_false_iff_not, Nat.not_lt]
  exact hge

/-- `ack_allowance_sync`: the `<SYN>` is a segment to acknowledge, and the
SYN-SENT row has counted none unacknowledged. -/
theorem crossing_ack_allowance_sync (hunack : row'.recv.unacknowledged = 0#u8)
    (answered : x.replyWithheld = false) :
    Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto, ackAllowance_snoc_rx _ _ _ answered]
  intro _ _
  refine ⟨?_, fun h => (by cases h), fun _ => Or.inl ?_⟩
  · rw [hunack]; exact Nat.zero_le _
  · split <;> omega

/-- `ack_owed_read` after the crossing `<SYN>`: it leaves ACK credit. -/
theorem crossing_ack_owed_read (answered : x.replyWithheld = false) :
    Fld.ack_owed_read.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ _ _ h0
  have := ackAllowance_snoc_received_pos a' inc.proto x answered
  omega

/-- `recv_buf_bytes` after the crossing `<SYN>`: nothing received, nothing
buffered, RCV.NXT = IRS + 1. -/
theorem crossing_recv_buf_bytes (hrcvd : rcvdData a' (inc.proto ++ [.received x]) = 0)
    (hrs : receivedStream (entries inc.log) = [])
    (hlen0 : row'.recv_buffer.len = 0#usize) (hfin : row'.recv.fin = false)
    (hnext : row'.recv.next.val = row'.recv.irs.val + 1)
    (hsig : row'.recv_cold.urgent_signaled = false) :
    Fld.recv_buf_bytes.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto, crossingInc_entries,
    TcpLayerTopHandshakePreEstRxTrace.receivedStream_snoc_rx, hrs, hrcvd, hlen0, hfin, hsig]
  intro _ _
  refine ⟨by simp, ?_, fun h => (by cases h), fun _ k hk => (by simp at hk)⟩
  simp [hnext]

/-- `rx_urgent_floor` with no receive urgent pointer: RCV.UP = RCV.NXT = IRS + 1. -/
theorem crossing_rx_urgent_floor (hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none)
    (hup : row'.recv.irs.val + 1 ≤ row'.recv.urgent.val) :
    Fld.rx_urgent_floor.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto, hup0]
  intro _ _ _
  exact ⟨hup, fun _ v hv => by cases hv⟩

/-- `rx_urgent_sync` with no receive urgent pointer: none signaled. -/
theorem crossing_rx_urgent_sync (hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none)
    (hsig : row'.recv_cold.urgent_signaled = false)
    (hup : row'.recv.urgent.val ≤ row'.recv.irs.val + 1) :
    Fld.rx_urgent_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto, hup0]
  intro _ _ _
  exact ⟨fun _ => ⟨hsig, hup⟩, fun v hv => by cases hv⟩

/-- `syn_ack_peer_sync`: the peer's SYN is the crossing `<SYN>`, and RCV.NXT =
SEG.SEQ + 1. -/
theorem crossing_syn_ack_peer_sync (hnp : NoProc inc.proto) (hsyn : x.seg.isSyn = true)
    (hact : x.d.action = .process)
    (hnext : UInt32.ofNat row'.recv.next.val = x.seg.header.seq + 1) :
    Fld.syn_ack_peer_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro _ _ _
  exact ⟨x, peerSyn_snoc_crossing hnp hsyn hact, hnext⟩

/-- `ecn_setup_syn_ack`: ECN is on only after an ECN-setup `<SYN>` (RFC 3168
section 6.1.1), which is the peer's SYN. -/
theorem crossing_ecn_setup_syn_ack (hnp : NoProc inc.proto) (hinit : x.seg.isInitialSyn = true)
    (hact : x.d.action = .process)
    (hecn : row'.agreed.ecn = .On → x.seg.isEcnSetupSyn = true) :
    Fld.ecn_setup_syn_ack.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro _ hon _
  exact List.any_eq_true.mpr ⟨x.seg,
    TcpLayerTopHandshakeSynSentCrossingOffers.peerSyns_snoc_initialSyn
      (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp) hinit hact, hecn hon⟩

/-- `no_pending_obl` of the record after the crossing `<SYN>` (named: the
endpoint obligations of its log). -/
theorem crossing_no_pending_obl (hno : NoPendingEndpointObligations tcpEndpointConfig a' (entries inc.log ++ [.received x m])
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    Fld.no_pending_obl.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_entries, crossingInc_start]
  exact (by exact_flag hno)

/-- A position past the left edge `s + 1` of the window of our SYN is not
before it (the window is below 2^31). -/
theorem not_lt32_left_of_inRange {s y : UInt32} {w : Nat} (hw : w < 2 ^ 31)
    (h : inRange32 (s + 1) w y = true) : lt32 y (s + 1) = false := by
  rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at h
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.inRange32 at h
  cases hc : TcpProtoSpec.Before.lt32 y (s + 1)
  · rfl
  · exfalso
    unfold TcpProtoSpec.Before.lt32 at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc h
    rw [UInt32.toNat_sub] at h hc
    have hy := y.toNat_lt
    have hs := (s + 1).toNat_lt
    omega

/-- The receive state after a taken crossing `<SYN>` that queues nothing,
whatever text or FIN it carries: RCV.NXT = SEG.SEQ + 1 (RFC 9293 section
3.10.7.3; the connection is not established, so nothing is consumed), no FIN
(the FIN is not before RCV.NXT and is not queued). -/
theorem receiveState_crossing {a' : Agreed} {p : List Event} {x : Rx} {syn : Segment}
    (hnp : NoProc p) (hlast : (ourSyns p).getLast? = some syn)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hest : established a' (p ++ [.received x]) = false) :
    receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false } := by
  have h0 : receiveState a' p = none :=
    TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' p hnp
  have hpos : ∀ y ∈ receivePositions a' p x, lt32 y (x.seg.header.seq + 1) = false := by
    intro y hy
    unfold receivePositions at hy
    rw [TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp, hlast] at hy
    simp only [Option.isNone_none, ↓reduceIte, List.mem_filter, Bool.and_eq_true] at hy
    exact not_lt32_left_of_inRange (by have := syn.header.window.toNat_lt; omega) hy.2.2
  have harr : ∃ q, receiveArrival a' p none x = some q ∧ q.next = x.seg.header.seq + 1 ∧
      q.finDone = false := by
    unfold receiveArrival
    simp only [htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    have hps0 := TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [hest, hps0, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [hest, hps0, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte]
      split
      · rename_i hc
        simp only [Option.any_some]
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        exact hpos _ hc.2
      · rfl
  obtain ⟨q, hq', hnext, hfd⟩ := harr
  unfold receiveState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change receiveStep a' (receiveState a' p) (p, .received x) = _
  rw [h0]
  simp only [receiveStep, hq', Option.map_some]
  rcases q with ⟨n, qu, f, fd⟩
  simp only at hnext hfd
  subst hnext
  subst hfd
  rw [hq]
  cases f <;> simp

/-- No data octet counts as received after such a crossing `<SYN>`. -/
theorem rcvdData_crossing {a' : Agreed} {p : List Event} {x : Rx}
    (hnp : NoProc p)
    (hrcv : receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false }) :
    rcvdData a' (p ++ [.received x]) = 0 := by
  unfold rcvdData
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]
  refine Nat.add_eq_zero_iff.mpr ⟨?_, ?_⟩
  · apply List.sum_eq_zero
    intro n hn
    obtain ⟨⟨q, e⟩, hpe, rfl⟩ := List.mem_map.mp hn
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      dsimp only
      rw [TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' _ hq]
      cases receiveState a' q <;> rfl
    | _ => rfl
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hrcv, TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' p hnp]
    simp

/-- `unacked_rx_le` after a crossing `<SYN>`: no arrival of the SYN-SENT log was processed,
and the `<SYN>` leaves RCV.NXT at SEG.SEQ + 1, where the default before it puts it, so it
needs no acknowledgment of its own. -/
theorem crossing_unacked_rx_le (hnp : NoProc inc.proto)
    (hrs : receiveState a' (inc.proto ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false })
    (hst' : row'.state = .SynReceived) :
    Fld.unacked_rx_le.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  exact TcpLayerTopHandshakeSynSentEstLog.unackedRxLe_noProc_syn hnp hrs
    (by rw [hst']; intro h; cases h)

/-- `rcv_sync` after a crossing `<SYN>` whose only octet is its SYN: RCV.NXT
= SEG.SEQ + 1, no FIN, no ACK sent yet, nothing queued (RFC 9293 section
3.10.7.3). -/
theorem crossing_rcv_sync (hnp : NoProc inc.proto)
    (hrs : receiveState a' (inc.proto ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false })
    (hq : x.d.queued = []) (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hseqw : x.seg.header.seq = UInt32.ofNat row'.recv.irs.val)
    (hnext : row'.recv.next.val = row'.recv.irs.val + 1)
    (hfin : row'.recv.fin = false) (hkf : keptPeerFin row' = none) :
    Fld.rcv_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hsa' : sentAcks a' (inc.proto ++ [.received x]) = [] := by
    rw [TcpLayerTopDataArriveRfcCore.sentAcks_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [← TcpLayerTopHandshakeSynSentAgreedUserCommon.sentAcks_noProc inc.agreed a' hnp, hsa0]
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ _
  refine ⟨_, hrs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x.seg.header.seq + 1 = UInt32.ofNat row'.recv.next.val
    rw [hnext, ofNat_succ, hseqw]
  · show false = row'.recv.fin
    rw [hfin]
  · intro _
    show (none : Option UInt32) = keptPeerFin row'
    rw [hkf]
  · unfold peerFinSeq
    rw [hrs, hfin]
    rfl
  · intro w hw
    rw [hsa'] at hw
    cases hw
  · intro sa hsa
    rw [hsa'] at hsa
    cases hsa
  · intro y hy
    have hy' : y ∈ x.d.queued := hy
    rw [hq] at hy'
    cases hy'

/-- `agreed_scaling_sync`: scaling is on exactly when the crossing `<SYN>`,
the one peer SYN, carries Window Scale (RFC 7323 section 2.2). -/
theorem crossing_agreed_scaling_sync (hnp : NoProc inc.proto) (hact : x.d.action = .process)
    (hsyn : x.seg.isSyn = true)
    (hscale : row'.agreed.scaling = conn.Scaling.On ↔ x.seg.wsValues.isEmpty = false)
    (hshift : row'.agreed.scaling = conn.Scaling.On →
      ∃ sc ∈ x.seg.wsValues, row'.agreed.send_shift.val = effectiveShift sc)
    (hts : row'.agreed.stamps = conn.Stamps.On → x.seg.tsValues ≠ []) :
    Fld.agreed_scaling_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro _ _
  rw [TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn]
  refine ⟨?_, fun hon => ?_, fun hst => ?_⟩
  · rw [TcpLayerTopPeerWsOffered.peerWsOffered_singleton, hscale]
    cases x.seg.wsValues.isEmpty <;> simp
  · obtain ⟨sc, hsc, h⟩ := hshift hon
    exact ⟨x.seg, List.mem_singleton_self _,
      fun s h => (List.mem_singleton.mp (List.mem_of_find?_eq_some h)).symm, sc, hsc, h⟩
  · have hne := hts hst
    cases hv : x.seg.tsValues with
    | nil => exact absurd hv hne
    | cons _ _ => simp [hv]

/-- `agreed_sack_sync`: SACK is on exactly when the crossing `<SYN>`, the one
peer SYN, permits it (RFC 2018 section 2); our SYNs, all sent in SYN-SENT,
permit it (`syn_sent_syns`). -/
theorem crossing_agreed_sack_sync (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hnp : NoProc inc.proto) (hact : x.d.action = .process)
    (hsyn : x.seg.isSyn = true)
    (hsack : row'.agreed.sack = conn.Sack.On ↔ x.seg.hasSackPermitted = true) :
    Fld.agreed_sack_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro _ _ _
  rw [TcpLayerTopHandshakeSynSentAgreedOk.peerSyn_snoc_syn hnp hact hsyn,
    TcpLayerTopInv.ourSyns_snoc_nonSent_keep _ _ (fun _ h => by cases h)]
  refine ⟨by simpa using hsack, fun _ hne => ?_⟩
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  exact List.any_eq_true.mpr ⟨s, hs, (hm.syn_sent_syns hst s hs).2.2.2.2.2⟩

/-- `crossing_offers` for the SYN-RECEIVED row of a crossing `<SYN>`: our SYNs are the
SYN-SENT row's (`syn_sent_syns`), and with timestamps on both SYNs offered them
(`TcpLayerTopHandshakeSynSentCrossingOffers.crossingOffers_snoc_crossingSyn`). -/
theorem crossing_crossing_offers (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hnp : NoProc inc.proto)
    (hinit : x.seg.isInitialSyn = true) (hact : x.d.action = .process)
    (hstamps : row'.agreed.stamps = .On →
      TcpLayerUser.connSynTimestampOffer row = true ∧ (!x.seg.tsValues.isEmpty) = true) :
    Fld.crossing_offers.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _
  exact TcpLayerTopHandshakeSynSentCrossingOffers.crossingOffers_snoc_crossingSyn row row' a'
    inc.proto x (fun s hs => ⟨(hm.syn_sent_syns hst s hs).1, (hm.syn_sent_syns hst s hs).2.1⟩)
    (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp) hinit hact hstamps

/-- `syn_recv_crossing_offer` for the SYN-RECEIVED row of a crossing `<SYN>`: our
SYNs are the SYN-SENT row's, each carrying a Timestamps option exactly when the
row's offer is on (`syn_sent_syns`), the offer is kept (`hoffer`), and either one
of our SYNs was sent (`hsent`) or the crossing options are already settled. -/
theorem crossing_syn_recv_crossing_offer (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent)
    (hsent : ourSyns inc.proto ≠ [] ∨ row'.send_cold.crossing = .Settled)
    (hoffer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row) :
    Fld.syn_recv_crossing_offer.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro _ hcr _
  rcases hsent with hne | hset
  · rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hoffer]
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    have hts := (hm.syn_sent_syns hst s hs).2.1
    cases hoff : TcpLayerUser.connSynTimestampOffer row
    · rw [List.any_eq_false]
      intro s' hs' hon
      have h' := (hm.syn_sent_syns hst s' hs').2.1
      rw [hoff, hon] at h'
      cases h'
    · exact List.any_eq_true.mpr ⟨s, hs, by rw [hts, hoff]⟩
  · exact absurd hset hcr

private theorem ourSyns_snoc_sent' (p : List Event) (x : Tx) :
    ourSyns (p ++ [.sent x]) = ourSyns p ++ (if x.seg.isSyn then [x.seg] else []) := by
  unfold ourSyns txs
  rw [List.filterMap_append]
  cases h : x.seg.isSyn <;> simp [List.filter_cons, Event.tx?, h]

/-- Before any segment is processed, every SYN of ours went without ACK: a `<SYN,ACK>`
needs the peer's SYN (`SendRules`), and none was processed (`NoProc`). -/
theorem ourSyns_initial_of_noProc {net : Network} {cfg : LocalConfig} {a : Agreed} :
    ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → NoProc p →
      ∀ s ∈ ourSyns p, s.isInitialSyn = true := by
  refine TcpProtoSpec.SendStream.snoc_induct (by simp [ourSyns, txs]) ?_
  intro p e ih hall hnp
  obtain ⟨hpre, hev⟩ := TcpProtoSpec.SendStream.allOk_snoc hall
  have hnp0 : NoProc p := fun r hr => hnp r (by
    unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hr)
  have ih := ih hpre hnp0
  intro s hs
  cases e
  case sent t =>
    rw [ourSyns_snoc_sent'] at hs
    rcases List.mem_append.mp hs with h | h
    · exact ih s h
    · cases hsyn : t.seg.isSyn <;> simp [hsyn] at h
      subst h
      have hso := hev.2.2.2.2.2.2
      have hrule := hso.2.1.2.2.2.2.2.1
      have hps : peerSyn p = none := by
        unfold peerSyn
        rw [List.find?_eq_none]
        intro r hr
        simp [hnp0 r hr]
      unfold Segment.isInitialSyn
      unfold Segment.isSyn at hsyn
      cases hack : t.seg.header.flags.ack
      · simp [hsyn]
      · have := (hrule hsyn hack).1
        rw [hps] at this; cases this
  all_goals
    unfold ourSyns txs at hs
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Event.tx?,
      List.append_nil] at hs
    exact ih s hs

/-- `syn_unacked_syn_acks` for the SYN-RECEIVED row of a crossing `<SYN>`: our SYNs all
went without ACK (`ourSyns_initial_of_noProc`), so with the crossing `<SYN>` they cross
and the field asks nothing. -/
theorem crossing_syn_unacked_syn_acks {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat}
    (hnp : NoProc inc.proto) (hact : x.d.action = .process) (hinit : x.seg.isInitialSyn = true)
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a' (inc.proto ++ [.received x])) :
    Fld.syn_unacked_syn_acks.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_proto]
  intro _ _ _ hnc s hs
  exfalso
  rw [TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx] at hs
  have hall := (TcpProtoSpec.SendStream.allOk_snoc hv.2.2.2.2.2.2.2.2.2.2).1
  have hini := ourSyns_initial_of_noProc inc.proto hall hnp s hs
  have hcr : crossingSyns (inc.proto ++ [.received x]) = true := by
    unfold crossingSyns
    rw [TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx, TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx]
    simp only [Bool.and_eq_true, List.any_eq_true, List.any_append, Bool.or_eq_true]
    refine ⟨⟨s, hs, hini⟩, Or.inr ⟨x, by simp, by simp [hinit, hact]⟩⟩
  rw [hcr] at hnc; cases hnc

/-- A row that has sent its SYN has a SYN of ours in the log (`snd_sync`). -/
theorem ourSyns_ne_of_sent {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hlt : row.send.iss.val < row.send.max.val) : TcpProtoSpec.ourSyns inc.proto ≠ [] := by
  intro hnil
  obtain ⟨h1, -⟩ := hm.snd_sync hft hlt
  rw [TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil _ hnil] at h1
  cases h1

end

end TcpLayerTopHandshakeSynSentCrossingFields

#print axioms TcpLayerTopHandshakeSynSentCrossingFields.wnd_noProc
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.peerSyn_snoc_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.sndState_snoc_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.phase_snoc_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.not_established_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_ourFinSeq_none
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_hoff
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_owed_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_ack_timer_unacked
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_kept_fin_backed
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_phase_eq
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_cong_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_last_send_rto
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_snd_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_sent_before
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_ack_allowance_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_recv_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_urgent_floor
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_urgent_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_syn_ack_peer_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_ecn_setup_syn_ack
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_no_pending_obl
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.not_lt32_left_of_inRange
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.receiveState_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.rcvdData_crossing
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_rcv_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_agreed_scaling_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_agreed_sack_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_crossing_offers
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_syn_recv_crossing_offer
