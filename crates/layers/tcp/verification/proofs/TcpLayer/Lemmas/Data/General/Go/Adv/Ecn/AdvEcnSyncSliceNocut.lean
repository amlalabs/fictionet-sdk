import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvEntryEcnSyncRow
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvNoNewOfRow
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read.NativeReceiveRttSample
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvEcn

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut tailEcnCe tailEcnCe_cwr
  ece_bit after_ack_established)
open TcpLayerTopCloseArriveAckSpec (handle_ece_hold)
open TcpLayerTopDataGeneralGoAdvEcnRow
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

section Slice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataProcBurst (optCwnd)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `RowMatchesInc.ecn_sync` of the processed row on the ESTABLISHED, accepted,
pre-FIN slice whose ACK moves SND.UNA to `ack`, for either controller, with
ECN on or off, the ECN-Echo taken or not, in or outside fast recovery. The
record's new log is the receive, its RTT sample and urgent report
(`headEs`), a congestion record, and `cwndReduced` exactly on a `handle_ece`
cut (`eceCut`, RFC 3168 section 6.1.2). Premises beyond the slice's:

* `hoff`: a row with ECN off owes no ECN-Echo (`rows.ecn_off`);
* `hmay`: a cut answers an ECN-Echo on a connection that may mark
  (`ecnMayMark`, RFC 3168 section 6.1.1);
* `hclock`, `hclock'`: now plus the old and the processed row's RTO is below
  `seq.FAR`;
* `hrto'`: the processed row's RTO is at least the RTO the new log gives
  (the processed row's `rto_sync`, `TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync`);
* `hno_ent`: the ACK check does not take the SACK entry into fast recovery
  (`TcpLayerTopDataGeneralGoAdvCongCc.advEntered`), whose marker this log does
  not record. -/
theorem adv_ecn_sync_slice_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    {cv : CongestionVars}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++ optCwnd (decide (eceCut c sg)) t))).rto ≤
        (c'.rtt.rto.val : Rat))
    (hno_ent : ¬ (c2.congestion.recovery = .Fast ∧
      ¬ (c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val)))
    (hcv : cv.cwnd = c'.congestion.cwnd.val) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++ optCwnd (decide (eceCut c sg)) t))) := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨view, sameRtt, -, sameTimer, est2, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨-, -, -, -, -, finKept, -⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback lwB lwE env hest hgo hlift hadv view
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, -, -, -, -, -, -, -, vst, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨tc1, tc2, tc3, tc4⟩ := tailEcnCe_cwr c2 sg ce
  rw [← tecn] at tc1 tc2 tc3 tc4
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    rangeInside.window_range
  have inRangeFacts := inside rangeInside
  have iss2 := inRangeFacts.iss_kept
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have agr2 := inRangeFacts.agreed_kept
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  -- the ACK check's ECN state and retransmission timer
  obtain ⟨w1, w2, w3, w4, w7, timing, -⟩ :=
    adv_ecn_walk lwB lwE (fun _ => env.cold) env.send_buf env.flight.planning.bounds env.sacked env.iss_lo env.max_lim env.cong
      env.rtt_valid env.rtt_bounded env.flight_le env.next_lim env.send_shift
      (by rcases hest.1 with he | he <;> rw [he] <;> intro no <;> cases no) env.iss_le_una hgo hlift hadv range.2
  have w6 := timing (by rcases est2.takesText hest.takesText with e | e | e <;> rw [e] <;> intro no <;> cases no)
  have hrto2 : TcpEffect.rtoMs c2 = TcpEffect.rtoMs c' := by
    simp only [TcpEffect.rtoMs, conn.Conn.rtt] at sameRtt ⊢; rw [sameRtt]
  have hsat : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c2)).val =
      min (c.now.val + c'.rtt.rto.val) seq.FAR.val := by
    rw [hrto2, TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpEffect.rtoMs_val]
    by_cases fits : c'.rtt.rto.val ≤ seq.FAR.val
    · rw [Nat.min_eq_left fits]
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
        Nat.min_eq_right (Nat.le_add_left _ _),
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge fits))
          (Nat.le_add_left _ _))]
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hcut_of : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ eceGuard c →
      eceCut c sg := by
    intro hece hon hng
    refine ⟨?_, hng⟩
    unfold eceBlock ecnOn
    rw [hon, ece_bit, ← hfl]
    simp [hece]
  have hsig : eceCut c sg → congestionSignal inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv])) = true := by
    intro hc
    exact ece_cut_signal hfl hact (headEs_advQuiet t optRtt optUrg cv) hc (hmay hc)
  -- the data end passes ISS: SND.UNA does, and the ACK moves it below SND.MAX
  have hdeU : c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
    have hackMax := range.2
    cases hf : c.send.fin with
    | None => rw [TcpLayerTier1.eceDataEnd_of_fin_none hf]; omega
    | Queued => rw [TcpLayerTier1.eceDataEnd_of_fin_queued hf]; omega
    | Sent y => rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]; omega
  -- without a new reduction the receive's own entries keep the last reduction
  have hquiet : decide (eceCut c sg) = false → x.seg.header.flags.ece = true →
      c.agreed.ecn = .On → (c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := fun hr hece hon => by
    by_contra hng
    exact absurd (hcut_of hece hon (fun g => g.elim (fun e => by omega) hng)) (of_decide_eq_false hr)
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hcw : decide (eceCut c sg) = false → x.seg.header.flags.ece = true →
      c.agreed.ecn = .On → c.congestion.recovery ≠ .Fast →
      c.congestion.cwnd.val ≤ cv.cwnd := by
    intro hr hece hon hnf
    have quiet : c2.congestion.recovery ≠ .Fast := fun h2 => hno_ent ⟨h2, fun h => hnf h.1⟩
    have h2 := TcpLayerTopDataGeneralGoAdvCongCc.adv_ece_guard_cwnd lwE env.iss_le_una env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong
      (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) env.next_lim
      env.send_shift hgo hlift hadv range.2 hnf hon (by rw [← hfl]; exact hece) quiet
      (hquiet hr hece hon)
    have h3 : cv.cwnd = c.congestion.cwnd.val := by rw [hcv, vcong, h2]
    omega
  refine adv_ecn_sync_row hm.butKarn hft (by rcases hest.1 with he | he <;> rw [he] <;> intro impossible <;> cases impossible)
    (Or.inl hestL) hact env.snd_una
    (by rw [vsend, una2']; exact huna') hxt (headEs_advQuiet t optRtt optUrg cv)
    (fun on => by rwa [tagr, agr2] at on)
    (.of_no_syn hm.butKarn hft hsyn (by rw [tagr, agr2])) (by rw [vsend, una2']; exact Nat.le_of_lt hadv)
    (by rw [vsend, una2']; have := env.flight_le; omega) (by rw [vsend, max2]) finKept
    (hiu.trans_le env.una_le_max)
    ?_ hoff ?_ ?_ ?_ hrto' ?_ (by rw [vsend, iss2])
    (by rw [vst]; rcases est2.takesText hest.takesText with e | e | e <;> rw [e] <;> intro impossible <;> cases impossible) (fun _ => hdeU)
    (adv_noNew_of_row hm hft (Or.inl hestL) hnew (fun _ => hquiet) (fun _ => hcw))
  · -- ECN-Echo owed
    intro _
    rw [tc4, hcex, hfl, w1]
    have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [agr2]
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
      rw [agr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    rw [hon, hb]
  · -- CWR owed and the reduction window
    by_cases hc : eceCut c sg
    · right
      obtain ⟨a1, a2⟩ := (w2 hc).resolve_right (fun hm => hno_ent hm.1)
      exact ⟨decide_eq_true hc, by rw [tc1]; exact a1, by rw [tc2]; exact a2, hsig hc⟩
    · left
      obtain ⟨a1, a2⟩ := (w3 hc).resolve_right (fun hm => hno_ent hm.1)
      exact ⟨decide_eq_false hc, by rw [tc1]; exact a1, by rw [tc2]; exact a2⟩
  · -- the hold kept
    intro h
    rw [tc3]; exact w4 h
  · -- the hold does not end earlier
    intro _
    refine HoldLater.of_hold_end fun h => ?_
    rw [sameTimer, tecn, TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end]
    exact (w6 (w4 h)).1 h
  · -- an ECN-Echo at one segment of window sets the hold and resets the timer
    intro _ hece hon hng hcw
    have hh2 := w7 (hcut_of hece hon hng) hcw
    refine ⟨by rw [tc3]; exact hh2, ?_⟩
    obtain ⟨-, hr, hrEnd⟩ := w6 hh2
    have hr := hr (Or.inl (hcut_of hece hon hng))
    have hrEnd := hrEnd (hcut_of hece hon hng)
    rw [hsat] at hr hrEnd
    rw [sameTimer, tecn, TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end]
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hrEnd⟩

#print axioms adv_ecn_sync_slice_any

/-- `adv_ecn_sync_slice_any` on an ACK without a `handle_ece` cut, for the
record's log of `TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_slice_any`:
the receive, its RTT sample and urgent report, and a congestion record. -/
theorem adv_ecn_sync_slice_nocut (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    {cv : CongestionVars}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hnc : ¬ eceCut c sg)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv]))).rto ≤ (c'.rtt.rto.val : Rat))
    (hno_ent : ¬ (c2.congestion.recovery = .Fast ∧
      ¬ (c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val)))
    (hcv : cv.cwnd = c'.congestion.cwnd.val) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv]))) := by
  have hlog : (headEs t optRtt optUrg ++ [Entry.congestion t cv] ++
      optCwnd (decide (eceCut c sg)) t : List (Entry Msg)) =
      headEs t optRtt optUrg ++ [Entry.congestion t cv] := by
    rw [decide_eq_false hnc, TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil]
  have h := adv_ecn_sync_slice_any (l := l) (l' := l') (nm' := nm') (m := m) (t := t)
    (optRtt := optRtt) (optUrg := optUrg) (cv := cv) lwB lwE env hm hwf hruns hroom hle
    hedge hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hcex hxt
    hlift hadv huna' hoff (fun hc => absurd hc hnc) (by rw [hlog]; exact hrto') hno_ent hcv
  rw [hlog] at h
  exact h

#print axioms adv_ecn_sync_slice_nocut

end Slice
end TcpLayerTopDataGeneralGoAdvEcn
