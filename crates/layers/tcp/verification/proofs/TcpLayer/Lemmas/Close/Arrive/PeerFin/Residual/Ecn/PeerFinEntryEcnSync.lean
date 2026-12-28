import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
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
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvEntryEcnSyncRow
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvNoNewOfRow
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

section PerSlice
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The ECN row facts of an advancing ACK past `SND.UNA = ISS`, read from the run**, for any
open-data row whose receive tail keeps the ACK check's send state, agreement, RTT state and
retransmission timer and takes the `<CWR>` and CE steps on `ece_owed` (`tailEcnCe`): the facts
`adv_ecn_sync_row` and `adv_entry_ecn_sync_row` take, in or outside a SACK entry (the ACK check
is read with `accept_ack_ecn_walk`, which covers fast recovery and its entry). The ACK of our
`<FIN>` in CLOSING moves the ACK check's row to TIME-WAIT: `hc2tw` is read only under
`c'.state ≠ .TimeWait`. -/
theorem peerFin_adv_ecn_steps {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hc2tw : c'.state ≠ .TimeWait → c2.state ≠ .TimeWait)
    (hagr : c'.agreed = c2.agreed) (hsend : c'.send = c2.send) (hrtt : c'.rtt = c2.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (hbefore : c.send.iss.val < c.send.una.val ∨ congestionNow (entries inc.log) = none)
    (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val) :
    (established inc.agreed inc.proto = true ∨ congestionNow (entries inc.log) = none) ∧
    c'.agreed = c.agreed ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c'.send.una.val ∧
    c.send.una.val ≤ c'.send.una.val ∧ c'.send.una.val - c.send.una.val < 2147483648 ∧
    c'.send.max = c.send.max ∧
    c'.send.fin = c.send.fin ∧
    c.send.iss.val < c.send.max.val ∧
    c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed) ∧
    (¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      (c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∨
        (TcpLayerTopDataGeneralGoAdvEcn.SackEntryMark c c2 ack ∧
          c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max)) ∧
    (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg →
      (c'.ecn.cwr_owed = true ∧
        c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∨
        (TcpLayerTopDataGeneralGoAdvEcn.SackEntryMark c c2 ack ∧
          c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max)) ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.state ≠ .TimeWait → HoldLater c c') ∧
    (c'.state ≠ .TimeWait → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c'.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat) ∧
        min ((c.now.val : Rat) + (c'.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.ecn.hold_end.val : Rat)) ∧
    c'.send.iss = c.send.iss ∧
    (x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c →
      TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) := by
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  have hestL : established inc.agreed inc.proto = true ∨ congestionNow (entries inc.log) = none := by
    refine hbefore.imp (fun hiu => ?_) id
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨tc1, tc2, tc3, tc4⟩ := TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce
  rw [← hecn'] at tc1 tc2 tc3 tc4
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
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
  have a_fa := inRangeFacts.fin_transition
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  -- The ACK check keeps the FIN state (CLOSING to TIME-WAIT included; the ACK of our FIN in
  -- LAST-ACK is a `Drop`, not `Go`).
  have fin2 : c2.send.fin = c.send.fin := by
    obtain ⟨hF, hT⟩ := a_fa
    refine TcpLayerTopDataGeneralGoAdvCong.bool_cases' (fun h => (hF h).2.2.2.2.1) (fun h => ?_)
    have hT' := hT h
    by_cases h1 : c.state = .FinWait1
    · exact (hT'.1 h1).2.2.2.2.2.1
    · by_cases h2 : c.state = .Closing
      · exact (hT'.2.1 h2).2.2.2.2.2.1
      · by_cases h3 : c.state = .LastAck
        · exact absurd (hT'.2.2.1 h3).1 (by intro hh; cases hh)
        · exact (hT'.2.2.2 h1 h2 h3).2.2.2.2.1
  obtain ⟨w1, w2, w3, w4, w7, w6, -⟩ :=
    TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws) (fun _ => env.cold)
      env.send_buf env.flight.planning.bounds env.sacked env.iss_lo env.max_lim env.cong env.rtt_valid env.rtt_bounded
      env.flight_le env.next_lim env.send_shift hntw env.iss_le_una hgo hlift hadv range.2
  have hrto2 : TcpEffect.rtoMs c2 = TcpEffect.rtoMs c' := by
    simp only [TcpEffect.rtoMs, conn.Conn.rtt] at hrtt ⊢; rw [hrtt]
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hcut_of : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c →
      TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
    intro hece hon hng
    refine ⟨?_, hng⟩
    unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
    rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
    simp [hece]
  refine ⟨hestL, by rw [hagr, agr2], by rw [hsend, una2']; exact huna',
    by rw [hsend, una2']; exact Nat.le_of_lt hadv,
    by rw [hsend, una2']; have := env.flight_le; omega, by rw [hsend, max2], by rw [hsend, fin2],
    (env.iss_le_una.trans_lt hadv).trans_le range.2, ?_,
    fun hc => (w3 hc).imp (fun k => ⟨by rw [tc1]; exact k.1, by rw [tc2]; exact k.2⟩)
      (fun hm => ⟨hm, by rw [tc1]; exact hm.2.2.2.1, by rw [tc2]; exact hm.2.2.2.2⟩),
    fun hc => (w2 hc).imp (fun k => ⟨by rw [tc1]; exact k.1, by rw [tc2]; exact k.2⟩)
      (fun hm => ⟨hm, by rw [tc1]; exact hm.2.2.2.1, by rw [tc2]; exact hm.2.2.2.2⟩),
    ?_, ?_, ?_, by rw [hsend, iss2], hcut_of⟩
  · -- ECN-Echo owed (RFC 3168 section 6.1.3)
    rw [tc4, hcex, hfl, w1]
    have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [agr2]
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
      rw [agr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    rw [hon, hb]
  · -- the hold kept
    intro h
    rw [tc3]; exact w4 h
  · -- the hold does not end earlier
    intro hntw'
    refine HoldLater.of_hold_end fun h => ?_
    rw [hrt' hntw', hecn', TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end]
    exact (w6 (hc2tw hntw') (w4 h)).1 h
  · -- an ECN-Echo at one segment of window sets the hold and resets the timer
    intro hntw' hece hon hng hcw
    have hh2 := w7 (hcut_of hece hon hng) hcw
    refine ⟨by rw [tc3]; exact hh2, ?_⟩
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
    obtain ⟨-, hr, hrEnd⟩ := w6 (hc2tw hntw') hh2
    have hr := hr (Or.inl (hcut_of hece hon hng))
    have hrEnd := hrEnd (hcut_of hece hon hng)
    rw [hsat] at hr hrEnd
    rw [hrt' hntw', hecn', TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end]
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hrEnd⟩

/-- **`RowMatchesInc.ecn_sync` of the processed row on an advancing ACK past `SND.UNA = ISS`**
outside a SACK entry, for any open-data row whose receive tail keeps the ACK check's send state,
agreement, RTT state and retransmission timer and takes the `<CWR>` and CE steps on `ece_owed`
(`tailEcnCe`): the peer `<FIN>` arrivals (`Established`, `FinWait1`, `CloseWait`) and the CLOSING
and LAST-ACK advancing ACK (CLOSING to TIME-WAIT included). The record's new
log is the receive, its RTT sample and urgent report, a congestion record and `cwndReduced`
exactly on a `handle_ece` cut (RFC 3168 section 6.1.2). Row facts from `peerFin_adv_ecn_steps`. -/
theorem peerFin_adv_ecn_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hseg : SegRel sg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hc2tw : c'.state ≠ .TimeWait → c2.state ≠ .TimeWait)
    (hagr : c'.agreed = c2.agreed) (hsend : c'.send = c2.send) (hrtt : c'.rtt = c2.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (hbefore : c.send.iss.val < c.send.una.val ∨ congestionNow (entries inc.log) = none)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg → ecnMayMark inc.proto = true)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++
        TcpLayerTopDataProcBurst.optCwnd (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) t))).rto ≤
        (c'.rtt.rto.val : Rat))
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsyn' : c'.state ≠ .SynSent)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val)
    (hcv : cv.cwnd = c2.congestion.cwnd.val) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++
        TcpLayerTopDataProcBurst.optCwnd (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) t))) := by
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  obtain ⟨hestL, hagr', huna'', huna, hspan, hmax, hfin, sent, hece, hnocut, hcut, hhold, hmono, hfloor,
      hiss', hcut_of⟩ :=
    peerFin_adv_ecn_steps env hm hst hseg hgo hc2tw hagr hsend hrtt hecn' hrt' hbefore hcex hlift hadv
      huna'
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsig : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg → congestionSignal inc.agreed
      (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        [Entry.congestion t cv])) = true := by
    intro hc
    exact TcpLayerTopDataGeneralGoAdvEcn.ece_cut_signal hfl hact
      (TcpLayerTopDataGeneralGoAdvEcnRow.headEs_advQuiet t optRtt optUrg cv) hc (hmay hc)
  -- without a new reduction the receive's own entries keep the last reduction
  have hquiet : decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) = false →
      x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      TcpLayerTopDataGeneralGoSameAckFields.eceGuard c := fun hr hece hon => by
    by_contra hng
    exact absurd (hcut_of hece hon hng) (of_decide_eq_false hr)
  -- on an established log SND.UNA is past ISS, so the guard is the reduction window's
  have hquiet' : established inc.agreed inc.proto = true →
      decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) = false →
      x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      (c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := by
    intro hest hr hece hon
    have hss := hm.snd_sync hft sent
    have hiu : c.send.iss.val < c.send.una.val := by
      unfold established at hest
      rw [hss.2.2.2.1] at hest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hest
      exact hest.2
    exact (TcpLayerTopDataGeneralGoSameAckFields.eceGuard_iff_of_ne (by omega)).mp
      (hquiet hr hece hon)
  have hhi : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', -, hhi'⟩ :=
      TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift'
    rw [TcpLayerArrive.ok_inj hlift']
    exact hhi'
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hcw : established inc.agreed inc.proto = true →
      decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg) = false →
      x.seg.header.flags.ece = true → c.agreed.ecn = .On → c.congestion.recovery ≠ .Fast →
      c.congestion.cwnd.val ≤ cv.cwnd := by
    intro hest hr hece hon hnf
    have quiet : c2.congestion.recovery ≠ .Fast := fun h2 => hno_ent ⟨h2, fun h => hnf h.1⟩
    have h2 := TcpLayerTopDataGeneralGoAdvCongCc.adv_ece_guard_cwnd (runsLaw laws) env.iss_le_una env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong
      (by rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no)
      hntw env.next_lim env.send_shift hgo hlift hadv hhi hnf hon (by rw [← hfl]; exact hece)
      quiet (hquiet' hest hr hece hon)
    have h3 : cv.cwnd = c.congestion.cwnd.val := by rw [hcv, h2]
    omega
  refine TcpLayerTopDataGeneralGoAdvEcnRow.adv_ecn_sync_row hm.butKarn hft hntw hestL hact
    env.snd_una huna'' hxt (TcpLayerTopDataGeneralGoAdvEcnRow.headEs_advQuiet t optRtt optUrg cv)
    (fun on => hagr' ▸ on) (.of_no_syn hm.butKarn hft hsyn hagr') huna hspan hmax hfin sent
    (fun _ => hece) hoff ?_ hhold hmono hrto' hfloor hiss' hsyn'
    (fun _ => peerFin_iss_lt_dataEnd env hm hst hfiniss hfinmax)
    (TcpLayerTopDataGeneralGoAdvEcnRow.adv_noNew_of_row hm hft hestL hnew hquiet' hcw)
  by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
  · obtain ⟨a1, a2⟩ := (hcut hc).resolve_right (fun hm => hno_ent hm.1.1)
    exact Or.inr ⟨decide_eq_true hc, a1, a2, hsig hc⟩
  · obtain ⟨a1, a2⟩ := (hnocut hc).resolve_right (fun hm => hno_ent hm.1.1)
    exact Or.inl ⟨decide_eq_false hc, a1, a2⟩

/-- An advancing ACK that enters SACK loss recovery with ECN agreed leaves the ACK check's marker
at SND.MAX: `enter_sack_recovery` writes `reduced_until := SND.MAX` under ECN
(crates/layers/tcp/src/arrive.rs ~866), after any `handle_ece` cut (`adv_ecn_walk`'s entry conjunct).
`hsaved`: the saved loss flight in fast recovery (`est_adv_saved_loss_flight`). -/
theorem peerFin_entry_marker_max
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hon : c.agreed.ecn = .On)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821) :
    c2.ecn.reduced_until = c.send.max := by
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    (TcpEffect.AckInside.of_out outside (by intro h; cases h)).window_range
  have hsum : c.congestion.recovery = .Fast → c.congestion.recover.val < ack.val →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := fun hF _ => by
    have := env.max_lim; have := range.2; have := hsaved hF
    have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  obtain ⟨-, -, -, -, -, -, hmark, -⟩ :=
    TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws) (fun _ => env.cold)
      env.send_buf env.flight.planning.bounds env.sacked env.iss_lo env.max_lim env.cong env.rtt_valid env.rtt_bounded
      env.flight_le env.next_lim env.send_shift hntw env.iss_le_una hgo hlift hadv range.2
  exact (hmark hent.1 hent.2 hon hsum).2.2.2.2

/-- **`RowMatchesInc.ecn_sync` of the processed row on an advancing ACK that enters SACK loss
recovery** (RFC 6675 section 5) past `SND.UNA = ISS`, generic over the open-data states as
`peerFin_adv_ecn_sync`: the record's new log is the receive, its RTT sample and urgent report, and
the entry's reaction, the loss detection, the congestion record and `cwndReduced` when the
window was reduced (`entryReaction` with `reduced := pinEntryRed c c2 sg`). `hrto'` is the
processed row's `rto_sync` on that log; the RTO at the receive's reaction is read from it with
`rto_append_quiet` (the loss detection, congestion record and `cwndReduced` keep the RTO). -/
theorem peerFin_entry_ecn_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {lost : UInt32}
    {cv : CongestionVars} {pre : Option CongestionVars}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hseg : SegRel sg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hc2tw : c2.state ≠ .TimeWait)
    (hagr : c'.agreed = c2.agreed) (hsend : c'.send = c2.send) (hrtt : c'.rtt = c2.rtt)
    (hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit)
    (hbefore : c.send.iss.val < c.send.una.val ∨ (congestionNow (entries inc.log) = none ∧
      established inc.agreed (inc.proto ++ [.received x]) = true))
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) ++
        (Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t)))).rto ≤
        (c'.rtt.rto.val : Rat))
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsyn' : c'.state ≠ .SynSent)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hfiniss : TcpLayerTopRowReads.FinPastIss c)
    (hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) ++
        (Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t)))) := by
  have hft : HasFourTuple c.state := by rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro no <;> cases no
  obtain ⟨hestL, hagr', -, -, -, hmax, -, sent, hece, hnocut, hcut, hhold, hmono, hfloor, hiss', -⟩ :=
    peerFin_adv_ecn_steps env hm hst hseg hgo
      (fun _ => hc2tw) hagr hsend hrtt hecn' hrt' (hbefore.imp id And.left) hcex hlift hadv huna'
  have hes0 : ∀ e ∈ ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) : List (Entry Msg)),
      TcpLayerTopDataGeneralGoAdvEcnRow.AdvQuiet e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact TcpLayerTopDataGeneralGoAdvEcnRow.headEs_advQuiet t optRtt optUrg cv e
        (List.mem_append_left _ he)
    · cases pre with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at he
      | some cv' =>
        exact TcpLayerTopDataGeneralGoAdvEcnRow.headEs_advQuiet t optRtt optUrg cv' e
          (List.mem_append_right _ he)
  have hestP : established inc.agreed (proj (entries inc.log ++ Entry.received x m ::
      (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)))) = true := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases hbefore with hiu | ⟨-, hestX⟩
    · have hestO : established inc.agreed inc.proto = true := by
        have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
        unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
      exact TcpLayerTopHandshakeTickTrace.established_mono _ _ _ hestO
    · have h1 := TcpLayerTopHandshakeTickTrace.established_mono inc.agreed (inc.proto ++ [.received x])
        (proj ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) : List (Entry Msg))) hestX
      rw [List.append_assoc, List.singleton_append] at h1
      exact h1
  have hquiet : ∀ e ∈ ((Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t) : List (Entry Msg)),
      TcpLayerTopDataGeneralGoSameAckReact.QuietReact e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inr ⟨t, lost, rfl⟩)
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ⟨t, cv, rfl⟩
    unfold TcpLayerTopDataProcBurst.optCwnd at he
    split at he
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inl ⟨t, he⟩)
    · simp at he
  have hrto0 := (TcpLayerTopDataGeneralGoSameAckReact.rto_append_quiet tcpEndpointConfig.rto
    inc.agreed _ _ hestP (fun e he => Or.inl (hquiet e he))).1
  have hsplit : entries inc.log ++ Entry.received x m ::
      ((TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t)) ++ (Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t)) =
      (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++ TcpLayerTopDataProcBurst.optEntry pre (Entry.congestion t))) ++
        (Entry.lossDetected t lost :: Entry.congestion t cv ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) t) := by
    simp
  rw [hsplit, hrto0] at hrto'
  refine TcpLayerTopDataGeneralGoAdvEcnRow.adv_entry_ecn_sync_row hm.butKarn hft hntw hestL hact
    hsyn hxt hes0 hagr' hmax sent hece hoff ?_ hhold hmono hrto' hfloor hiss' hsyn' ?_
  rotate_left
  · -- the marker covers the data end and ISS + 1: the entry's marker is SND.MAX
    intro hon
    have hru2 : c'.ecn.reduced_until = c2.ecn.reduced_until := by
      rw [hecn']; exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce).2.1
    rw [hru2, peerFin_entry_marker_max env hst hgo hlift hadv hent hon hsaved]
    have hde := TcpLayerTier1.eceDataEnd_le_max c'.send
    have hmv : c'.send.max.val = c.send.max.val := by rw [hmax]
    have hi := peerFin_iss_lt_dataEnd env hm hst
      hfiniss hfinmax
    have hdc := TcpLayerTier1.eceDataEnd_le_max c.send
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hcw' : c'.ecn.cwr_owed = c2.ecn.cwr_owed ∧ c'.ecn.reduced_until = c2.ecn.reduced_until := by
    rw [hecn']
    exact ⟨(TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce).1,
      (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg ce).2.1⟩
  cases hr : pinEntryRed c c2 sg
  · -- no reduction recorded: no cut and no entry marker, so the ECN state is kept
    have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg := by
      intro hc
      unfold pinEntryRed at hr
      rw [decide_eq_true hc, Bool.true_or] at hr
      cases hr
    rcases hnocut hnc with ⟨a1, a2⟩ | ⟨hmk, -, -⟩
    · exact Or.inl ⟨rfl, a1, a2⟩
    · exfalso
      obtain ⟨-, -, hon, hcw2, hru2⟩ := hmk
      unfold pinEntryRed at hr
      have hon' : ecnOn c = true := by simp [ecnOn, hon]
      rw [decide_eq_false hnc, hon', hcw2, decide_eq_true hru2] at hr
      simp at hr
  · -- the reduction recorded: a `handle_ece` cut, or the entry's marker at SND.MAX
    refine Or.inr ⟨rfl, ?_⟩
    by_cases hc : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · rcases hcut hc with ⟨a1, a2⟩ | ⟨-, b1, b2⟩
      · exact ⟨a1, Or.inl a2⟩
      · exact ⟨b1, Or.inr b2⟩
    · unfold pinEntryRed at hr
      rw [decide_eq_false hc, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hr
      obtain ⟨⟨-, hcw2⟩, hru2⟩ := hr
      exact ⟨hcw'.1.trans hcw2, Or.inr (hcw'.2.trans hru2)⟩

end PerSlice
end TcpLayerTopCloseArrivePeerFinResidual
