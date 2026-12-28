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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopStreamClosed (RxClosed)
open TcpLayerTopDataProcBurst (optEntry optCwnd)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAdvReact (burstEs)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopCloseArrivePeerFinResidual (pinCong pinCwndRed pinReaction pinEntryRed exitCong)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamClosedPeerFin

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {rR : core.convert.AsRef Rn (Slice assemble.Run)} {rM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwR : PoolProofs.Lawful rR rM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-! # The congestion closures of a peer-`<FIN>` arrival's reaction (`TcpLayerTopStreamClosedPeerFin`)

`peerFin_rowMatchesInc_arm` takes `StreamClosed` of the log with the arrival and its reaction.
The leaves pin three reaction shapes (`pinCong`, `pinCwndRed`, `pinReaction`, `keptReaction`):

* an advancing ACK that takes no SACK entry: the burst's record of the ACK check's row, with
  `.cwndReduced` on an ECN-Echo cut (`sc_adv_noEntry`);
* a SACK entry (advancing or not): the pre-entry record, `.lossDetected`, the entry's record and
  `.cwndReduced` when the window was reduced (`sc_adv_entry`, `sc_nonAdv_entry`);
* an ACK of nothing new without the entry: the same-ACK quiet reaction
  (`TcpLayerTopStreamClosedRxCut.sc_same_ack_quiet`).

Each arrival closes its own closures: without an ECN-Echo cut it opens none
(`rxClosed_noCut`); with one its record is within the cut (`adv_cut_cong`, `same_ack_cut_cong`)
and `.cwndReduced` follows (`rxClosed_cut_of_cong`). Each record closes its `cwndCong` trigger:
`.cwndReduced` follows it, it does not lower cwnd, it is the deflation at the end of fast
recovery, or no ECT was sent.
-/

/-- **An advancing ACK that takes no SACK entry** keeps `StreamClosed` with its burst (the
record of the ACK check's row, `.cwndReduced` on an ECN-Echo cut): with a cut the record is
within the cut (`adv_cut_cong`) and `.cwndReduced` follows; without one the arrival opens no
closure (`rxClosed_noCut`) and the record is the deflation at the end of fast recovery
(`deflation_of_recovery`) or does not lower cwnd (`adv_noCut_cwnd_ge`). -/
theorem sc_adv_noEntry {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc) (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hnsr : row.state ≠ .SynReceived)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    (hnew : acksNew inc.agreed inc.proto x = true)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hadv : row.send.una.val < ack.val) (hle : ack.val ≤ row.send.max.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack)
    (hcong : c'.congestion = c2.congestion)
    (t : Nat) (optRtt optUrg : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      burstEs t optRtt optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        (decide (eceCut row sg))) := by
  by_cases hcut : eceCut row sg
  · rw [decide_eq_true hcut]
    have hnf : row.congestion.recovery ≠ .Fast := fun hf =>
      TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrd hft hf hcut
    obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.adv_cut_cong lwR env.iss_le_una env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong hnsr hne env.next_lim
      env.send_shift hgo hlift hadv hle hnf hcut
    rw [← hcong] at bm bcw bss
    refine TcpLayerTopStreamClosedRx.sc_rx_burst hm hft hne ?_ (Or.inl rfl)
    refine TcpLayerTopStreamClosedRxCut.rxClosed_cut_of_cong hm hft hest hiu env.una_le_max
      env.flight_le _
      (k := (TcpLayerTopDataGeneralGoAdvCong.headEs (M := Msg) t optRtt optUrg).length) (t := t)
      (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩) ?_
      (by show c'.congestion.mss.val = _; rw [bm]) bcw bss
      ⟨(TcpLayerTopDataGeneralGoAdvCong.headEs (M := Msg) t optRtt optUrg).length + 1, t, ?_⟩
    · cases optRtt <;> cases optUrg <;>
        simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, optEntry, optCwnd]
    · cases optRtt <;> cases optUrg <;>
        simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, optEntry, optCwnd]
  · rw [decide_eq_false hcut]
    refine TcpLayerTopStreamClosedRx.sc_rx_burst hm hft hne
      (TcpLayerTopStreamClosedRx.rxClosed_noCut hm hft hest rfl rfl rfl hseg hiu hcut rfl _)
      (Or.inr ?_)
    obtain ⟨⟨pc0, hpc0, hpcw, -, -⟩, -, -, -, -, hfast, -⟩ := hm.cong_sync hft hest
    by_cases hf : row.congestion.recovery = .Fast
    · right
      exact TcpLayerTopStreamClosedRx.deflation_of_recovery
        (TcpLayerTopStreamClosedRx.headEs_noCong _ _ _) hnew (hfast.mp hf)
    · left
      intro pc hpc
      rw [hpc0] at hpc
      cases hpc
      rw [hpcw]
      show row.congestion.cwnd.val ≤ c'.congestion.cwnd.val
      rw [hcong]
      exact TcpLayerTopStreamClosedRx.adv_noCut_cwnd_ge lwR env.iss_le_una env.sacked
        (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong hnsr hne env.next_lim
        env.send_shift hgo hlift hadv hle hf (fun h2 => hno_ent ⟨h2, fun h => hf h.1⟩) env.cold
        hcut (hrd.cwnd_le_largest hft).1

#print axioms sc_adv_noEntry

/-- The head of a SACK entry's reaction (a burst with no record of its own, or the pre-entry
record) is quiet or a congestion record, and sends nothing. -/
theorem entry_head_facts (t : Nat) (optRtt optUrg : Option Nat) (pre : Option CongestionVars) :
    (∀ e ∈ (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        optEntry pre (Entry.congestion t) : List (Entry Msg)),
      TcpLayerTopStreamClosed.QuietEntry e ∨ ∃ t c, e = .congestion t c) ∧
    (∀ e ∈ (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg ++
        optEntry pre (Entry.congestion t) : List (Entry Msg)),
      ∀ y, e.event? ≠ some (.sent y)) := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with he | he
    · left
      simp only [TcpLayerTopDataGeneralGoAdvCong.headEs, List.mem_append] at he
      cases optRtt <;> cases optUrg <;> simp [optEntry] at he <;>
        rcases he with rfl | rfl <;> trivial
    · right
      cases pre <;> simp [optEntry] at he
      exact ⟨_, _, he⟩
  · intro e he y
    rcases List.mem_append.mp he with he | he
    · simp only [TcpLayerTopDataGeneralGoAdvCong.headEs, List.mem_append] at he
      cases optRtt <;> cases optUrg <;> simp [optEntry] at he <;>
        rcases he with rfl | rfl <;> simp [Entry.event?]
    · cases pre <;> simp [optEntry] at he
      subst he; simp [Entry.event?]

/-- **A SACK entry's reaction keeps `StreamClosed`** given the head (`entry_head_facts`), that
ECN on means the window reduction is recorded (`hred`), and the arrival's own closures: with an
ECN-Echo cut the entry's record is within the cut (`hcutB`), without one the arrival opens none
(`rxClosed_noCut`). -/
theorem sc_entry_of (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val) (hle : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    {c' : conn.Conn Bf Rn} {red : Bool} {t : Nat} (hd : List (Entry Msg))
    (hhd : ∀ e ∈ hd, TcpLayerTopStreamClosed.QuietEntry e ∨ ∃ t c, e = .congestion t c)
    (hsend : ∀ e ∈ hd, ∀ y, e.event? ≠ some (.sent y))
    (hred : row.agreed.ecn = .On → red = true)
    (hcutB : eceCut row sg → red = true ∧ c'.congestion.mss = row.congestion.mss ∧
      c'.congestion.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd row.settings.algorithm
        row.congestion.cwnd.val (row.send.max.val - row.send.una.val) row.congestion.mss.val ∧
      c'.congestion.ssthresh.val ≤ lossThresholdFor
        (TcpLayerTopCloseArriveUnaSpec.isCubic row.settings.algorithm)
        (row.send.max.val - row.send.una.val) row.congestion.mss.val) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (hd ++ Entry.lossDetected t (UInt32.ofNat c'.send.una.val) ::
        Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩ :: optCwnd red t)) := by
  refine TcpLayerTopStreamClosedRxCut.sc_rx_entry hm hft hne hd hhd hsend hred ?_
  by_cases hcut : eceCut row sg
  · obtain ⟨hr, bm, bcw, bss⟩ := hcutB hcut
    subst hr
    exact TcpLayerTopStreamClosedRxCut.rxClosed_cut_of_cong hm hft hest hiu hle hdiff _
      (k := hd.length + 1) (t := t)
      (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      (by
        rw [List.getElem?_append_right (by omega), show hd.length + 1 - hd.length = 1 by omega]
        rfl)
      (by show c'.congestion.mss.val = _; rw [bm]) bcw bss
      ⟨hd.length + 2, t, by
        rw [List.getElem?_append_right (by omega), show hd.length + 2 - hd.length = 2 by omega]
        rfl⟩
  · exact TcpLayerTopStreamClosedRx.rxClosed_noCut hm hft hest rfl rfl rfl hseg hiu hcut rfl _

#print axioms sc_entry_of

/-- **An advancing ACK that takes the SACK entry** keeps `StreamClosed`: the pre-entry record
and the entry's record are followed by `.cwndReduced` with ECN on (the entry's marker,
`adv_ecn_walk`), and with an ECN-Echo cut the entry's record is within the cut
(`adv_cut_cong`). -/
theorem sc_adv_entry {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc) (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hnsr : row.state ≠ .SynReceived)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hadv : row.send.una.val < ack.val) (hle : ack.val ≤ row.send.max.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack)
    (hcong : c'.congestion = c2.congestion)
    (hsaved : row.congestion.recovery = .Fast → row.send_cold.loss_flight.val ≤ 1073741821)
    (t : Nat) (optRtt optUrg : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (burstEs t optRtt optUrg (exitCong c2) false ++
        TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t (pinEntryRed row c2 sg))) := by
  rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_exit_eq]
  obtain ⟨hhd, hsend⟩ := entry_head_facts t optRtt optUrg (exitCong c2)
  refine sc_entry_of hm hft hne hest hiu env.una_le_max env.flight_le hseg _ hhd hsend ?_ ?_
  · intro hon
    have hside : row.congestion.recovery = .Fast → row.congestion.recover.val < ack.val →
        ack.val + max row.send_cold.loss_flight.val 1 < 2 ^ 64 := fun hf _ => by
      have h1 := hsaved hf
      have h2 := env.max_lim
      rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at h2
      omega
    have mark := (TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk lwB lwR
      (fun _ => env.cold) env.send_buf env.flight.planning.bounds env.sacked env.iss_lo env.max_lim env.cong env.rtt_valid
      env.rtt_bounded env.flight_le env.next_lim env.send_shift hne env.iss_le_una hgo hlift
      hadv hle).2.2.2.2.2.2.1 hent.1 hent.2 hon hside
    unfold TcpLayerTopCloseArrivePeerFinResidual.pinEntryRed
    simp [ecnOn, hon, mark.2.2.2.1, mark.2.2.2.2]
  · intro hcut
    have hnf : row.congestion.recovery ≠ .Fast := fun hf =>
      TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrd hft hf hcut
    obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.adv_cut_cong lwR env.iss_le_una env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong hnsr hne env.next_lim
      env.send_shift hgo hlift hadv hle hnf hcut
    rw [← hcong] at bm bcw bss
    refine ⟨?_, bm, bcw, bss⟩
    unfold TcpLayerTopCloseArrivePeerFinResidual.pinEntryRed
    rw [decide_eq_true hcut]
    rfl

#print axioms sc_adv_entry

/-- **The ACK check on an ACK of nothing new that counts no duplicate** (text or a `<FIN>`):
a SACK entry with ECN on leaves the entry's marker (CWR owed, `reduced_until` at SND.MAX,
`sackEntryEcn`); without the entry the row keeps its recovery state and, after an ECN-Echo cut,
the cut's marker (`reduced_until` past the data sent). -/
theorem nonAdv_fin_walk {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hncl : row.state ≠ .Closing)
    {sg : arrive.Seg} (hnd : sg.text ≠ 0#usize ∨ ((sg.flags &&& arrive.FIN) != 0#u8) = true)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hnadv : ¬ row.send.una.val < ack.val) :
    (TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack → row.agreed.ecn = .On →
      c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = row.send.max) ∧
    (¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack →
      c2.congestion.recovery = row.congestion.recovery ∧
      (eceCut row sg → (TcpLayerTier1.eceDataEnd row.send).val ≤ c2.ecn.reduced_until.val)) := by
  have hle : ack.val ≤ row.send.una.val := Nat.le_of_not_lt hnadv
  have hlim : row.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨s1, s2, s3, ece, nsack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt,
      ⟨-, e1iss⟩, hecev, hcall, hskip, hframe2, -, e2max, -, -, e2agr, stage, hkeep3,
      -, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk lwR env.sacked hlim env.cong
      env.state hgo hlift hle
  obtain ⟨hcut2, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece e1ecn e1tim e1cong e1una e1max
      e1fin e1now e1rtt e1iss hecev hcall hskip
  obtain ⟨keep32, rec32, send32⟩ := TcpLayerTopDataGeneralGoSameAckFields.duplicate_stage_quiet
    (by rw [hframe2.mss_kept]; exact env.cong.1)
    (fun _ counts => by
      rcases hnd with h | h
      · exact absurd counts.no_text h
      · rw [bne_eq_false_iff_eq.mpr counts.no_fin] at h; cases h)
    stage
  have hrec3 : s3.congestion.recovery = row.congestion.recovery := rec32.trans hframe2.recovery_kept
  rcases hkeep3 with (⟨⟨ke, -, -⟩, kr⟩ | ⟨ke, -, -, kn, kf⟩) | ⟨hcl, -⟩
  · -- the ACK check keeps the ECN state and the congestion state
    have hrc : c2.congestion.recovery = row.congestion.recovery := by rw [kr, hrec3]
    refine ⟨fun hE _ => ?_, fun _ => ⟨hrc, fun hcut => ?_⟩⟩
    · exfalso
      have hfast : row.congestion.recovery = .Fast := by rw [← hrc]; exact hE.1
      exact hE.2 ⟨hfast, Nat.le_trans hle (hrd.fast_una_le hft hfast)⟩
    · rw [ke, keep32.1, (hcut2 hcut).2]
  · -- the SACK entry
    refine ⟨fun _ hon => ?_, fun hE => ?_⟩
    · have hag : s3.agreed.ecn = .On := (congrArg (·.ecn) keep32.2.2).trans (e2agr.trans hon)
      rw [ke]
      unfold TcpLayerArrive.sackEntryEcn
      rw [hag]
      exact ⟨rfl, (congrArg (·.max) send32).trans e2max⟩
    · exfalso
      apply hE
      refine ⟨kf, fun ⟨hf, _⟩ => ?_⟩
      rw [← hrec3, kn] at hf
      cases hf
  · exact absurd hcl hncl

#print axioms nonAdv_fin_walk

/-- **A `<FIN>` on an ACK of nothing new that takes the SACK entry** keeps `StreamClosed`: the
entry's marker records the reduction with ECN on (`nonAdv_fin_walk`), and with an ECN-Echo cut
the entry's record is within the cut (`same_ack_cut_cong`). -/
theorem sc_nonAdv_entry {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc) (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hncl : row.state ≠ .Closing)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    (hnd : sg.text ≠ 0#usize ∨ ((sg.flags &&& arrive.FIN) != 0#u8) = true)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hnadv : ¬ row.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack)
    (hcong : c'.congestion = c2.congestion)
    (t : Nat) (optUrg : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (burstEs t none optUrg none false ++
        TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t (pinEntryRed row c2 sg))) := by
  rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_exit_eq]
  obtain ⟨hhd, hsend⟩ := entry_head_facts t none optUrg none
  have hwalk := (nonAdv_fin_walk env hrd hft hncl hnd hgo hlift hnadv).1 hent
  refine sc_entry_of hm hft hne hest hiu env.una_le_max env.flight_le hseg _ hhd hsend ?_ ?_
  · intro hon
    obtain ⟨h1, h2⟩ := hwalk hon
    unfold TcpLayerTopCloseArrivePeerFinResidual.pinEntryRed
    simp [ecnOn, hon, h1, h2]
  · intro hcut
    obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.same_ack_cut_cong lwR env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong env.state hgo hlift
      (Nat.le_of_not_lt hnadv) hcut
    rw [← hcong] at bm bcw bss
    refine ⟨?_, bm, bcw, bss⟩
    unfold TcpLayerTopCloseArrivePeerFinResidual.pinEntryRed
    rw [decide_eq_true hcut]
    rfl

#print axioms sc_nonAdv_entry

/-- An ACK lifted at most to SND.UNA does not advance it on the wire (`lt32` on the segment's
ACK field). -/
theorem noadv_of_le {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    {sg : arrive.Seg} {s : Segment} (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg s) {ack : U64}
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack) (hle : ack.val ≤ row.send.una.val) :
    lt32 (UInt32.ofNat row.send.una.val) s.header.ack = false := by
  have limit : row.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨lifted, run, value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec row.send.una sg.ack limit)
  rw [hlift] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  rw [value] at hle
  rw [hseg.ack, TcpLayerArrive.lt32_nat, decide_eq_false_iff_not]
  simp only [TcpLayerArrive.ofNat32]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hle
  split at hle <;> omega

/-- **A `<FIN>` on an ACK of nothing new without the SACK entry** keeps `StreamClosed` with its
quiet reaction (`sc_same_ack_quiet`): the row keeps its recovery state and, after a cut, the
cut's marker (`nonAdv_fin_walk`); a `<FIN>` is no first duplicate ACK. -/
theorem sc_nonAdv_quiet {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc) (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hncl : row.state ≠ .Closing) (hsent : row.state ≠ .SynSent)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    (hnd : sg.text ≠ 0#usize ∨ ((sg.flags &&& arrive.FIN) != 0#u8) = true)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hnadv : ¬ row.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack)
    (hcong : c'.congestion = c2.congestion)
    (hru : c'.ecn.reduced_until = c2.ecn.reduced_until)
    (t : Nat) (optUrg : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (burstEs t none optUrg none false ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction row c' t
          (decide (eceCut row sg)))) := by
  rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_urg_eq]
  obtain ⟨hkept, hcutRu⟩ := (nonAdv_fin_walk env hrd hft hncl hnd hgo hlift hnadv).2 hno_ent
  have hnoadv := noadv_of_le env hseg hlift (Nat.le_of_not_lt hnadv)
  exact TcpLayerTopStreamClosedRxCut.sc_same_ack_quiet env hm hft hne hsent hest hiu
    (hrd.cwnd_le_largest hft).1 hseg hnoadv hgo hcong hkept
    (fun _ ht hf _ => by
      rcases hnd with h | h
      · exact absurd ht h
      · rw [h] at hf; cases hf)
    (fun hcut => by rw [hru]; exact hcutRu hcut) optUrg

#print axioms sc_nonAdv_quiet

/-- **An ACK of nothing new whose reaction is the loss suffix** keeps `StreamClosed`: with an
ECN-Echo cut the record is within the cut (`sc_same_ack_cut`), without one the arrival opens no
closure (`rxClosed_noCut`, `sc_rx_lossSuffix`). -/
theorem sc_nonAdv_loss {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hnadv : ¬ row.send.una.val < ack.val)
    (hcong : c'.congestion = c2.congestion)
    (t : Nat) (optUrg : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (burstEs t none optUrg none false ++
        TcpLayerTopDataGeneralGoReact.lossSuffix row c' t (ecnOn row))) := by
  rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_urg_eq]
  by_cases hcut : eceCut row sg
  · exact TcpLayerTopStreamClosedRxCut.sc_same_ack_cut env hm hft hne hest hseg
      (noadv_of_le env hseg hlift (Nat.le_of_not_lt hnadv)) hgo hcong hcut optUrg
  · exact TcpLayerTopStreamClosedRx.sc_rx_lossSuffix hm hft hne rfl optUrg
      (TcpLayerTopStreamClosedRx.rxClosed_noCut hm hft hest rfl rfl rfl hseg hiu hcut rfl _)

#print axioms sc_nonAdv_loss

/-- **The pinned reaction on an ACK of nothing new** (`pinReaction`: the SACK entry's loss
reaction, or the same-ACK quiet reaction) keeps `StreamClosed` (`sc_nonAdv_entry`,
`sc_nonAdv_quiet`). -/
theorem sc_pin_nonAdv {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc) (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hncl : row.state ≠ .Closing) (hsent : row.state ≠ .SynSent)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    (hnd : sg.text ≠ 0#usize ∨ ((sg.flags &&& arrive.FIN) != 0#u8) = true)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hnadv : ¬ row.send.una.val < ack.val)
    (hcong : c'.congestion = c2.congestion)
    (hru : c'.ecn.reduced_until = c2.ecn.reduced_until)
    (t : Nat) (optUrg : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (burstEs t none optUrg none false ++ pinReaction row c2 c' ack sg t)) := by
  by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack
  · rw [((TcpLayerTopCloseArrivePeerFinResidual.pin_facts (c := row) (c2 := c2) (c' := c')
      (ack := ack) (sg := sg) (t := t)).2.2.1 hent).2.2]
    exact sc_nonAdv_entry env hm hrd hft hne hncl hest hiu hseg hnd hgo hlift hnadv hent hcong
      t optUrg
  · have hq : pinReaction row c2 c' ack sg t =
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction row c' t (decide (eceCut row sg)) := by
      unfold TcpLayerTopCloseArrivePeerFinResidual.pinReaction
      rw [ite_eq_right hent, ite_eq_right hnadv]
    rw [hq]
    exact sc_nonAdv_quiet env hm hrd hft hne hncl hsent hest hiu hseg hnd hgo hlift hnadv hent
      hcong hru t optUrg

#print axioms sc_pin_nonAdv

/-- A `<FIN>` on the wire is a `<FIN>` in the segment's flag byte. -/
theorem fin_u8_of {sg : arrive.Seg} {s : Segment}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg s) (hf : s.header.flags.fin = true) :
    ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
  have h1 := TcpLayerArrive.has_fin sg.flags
  rw [TcpLayerHas.has_eq] at h1
  exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hf)

/-- The receive tail changes only `ece_owed` of the ACK check's ECN state (`tailEcnCe`). -/
theorem ru_of_tail {c2 c' : conn.Conn Bf Rn} {sg : arrive.Seg} {ce : Bool}
    (h : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce) :
    c'.ecn.reduced_until = c2.ecn.reduced_until := by
  rw [h]
  unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe TcpLayerTopDataGeneralGo.tailEcn
  split <;> split <;> rfl

/-- **No SACK entry when nothing is outstanding** (SND.UNA = SND.MAX): the ACK check keeps the
recovery state (`same_ack_congestion`: no duplicate step, and the entry needs SND.UNA below
SND.MAX), and a row in fast recovery has SEG.ACK at or below `recover` (`FastUnaLe`). -/
theorem noEnt_of_una_max {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc) (hft : HasFourTuple row.state)
    (hum : row.send.una.val = row.send.max.val)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hnadv : ¬ row.send.una.val < ack.val) :
    ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack := by
  intro hE
  have hle : ack.val ≤ row.send.una.val := Nat.le_of_not_lt hnadv
  have hlim : row.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      row.send.una.val < row.send.max.val ∧ row.has_rx_ack_window = true ∧
      row.last_rx_ack_window = sg.window) := by
    intro h; omega
  obtain ⟨cg, c3, hframe, -, -, hnodup, hentry, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwR env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      env.state hgo hlift hle
  have hc3 : c3.recovery = row.congestion.recovery := by
    have e := congrArg congestion.Congestion.recovery (hnodup (fun _ _ => hnodup_cond)).1
    exact e.trans hframe.recovery_kept
  rcases hentry with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
  · have hfast : row.congestion.recovery = .Fast := by
      rw [← hc3, ← same]; exact hE.1
    exact hE.2 ⟨hfast, Nat.le_trans hle (hrd.fast_una_le hft hfast)⟩
  · have hlt := entered.2.2.1
    rw [pre.1, pre.2.1, hum] at hlt
    exact Nat.lt_irrefl _ hlt

#print axioms noEnt_of_una_max

/-- **The pinned reaction of an advancing ACK** keeps `StreamClosed`, with or without the SACK
entry (`sc_adv_entry`, `sc_adv_noEntry`). -/
theorem sc_pin_adv {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc) (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hnsr : row.state ≠ .SynReceived)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hadv : row.send.una.val < ack.val) (hle : ack.val ≤ row.send.max.val)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcong : c'.congestion = c2.congestion)
    (hsaved : row.congestion.recovery = .Fast → row.send_cold.loss_flight.val ≤ 1073741821)
    (t : Nat) (optRtt optUrg : Option Nat) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (burstEs t optRtt optUrg (pinCong row c2 c' ack) (pinCwndRed row c2 ack sg) ++
        pinReaction row c2 c' ack sg t)) := by
  obtain ⟨-, hpin, hpinE, -⟩ := TcpLayerTopCloseArrivePeerFinResidual.pin_facts (c := row)
    (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := t)
  by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack
  · obtain ⟨hoc, hoe, hor⟩ := hpinE hent
    rw [hoc hadv, hoe, hor]
    exact sc_adv_entry env hm hrd hft hne hnsr hest hiu hseg hgo hlift hadv hle hent hcong
      hsaved t optRtt optUrg
  · obtain ⟨hoc, hoe, hor⟩ := hpin hadv hent
    rw [hoc, hoe, hor, List.append_nil]
    exact sc_adv_noEntry env hm hrd hft hne hnsr hest hiu hseg hnew hgo hlift hadv hle
      hent hcong t optRtt optUrg

#print axioms sc_pin_adv

/-- **No SACK entry when the ACK check keeps the recovery state** on an ACK of nothing new: a
row already in fast recovery has SEG.ACK at or below `recover` (`FastUnaLe`). -/
theorem noEnt_of_kept (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc) (hft : HasFourTuple row.state)
    {c2 : conn.Conn Bf Rn} {ack : U64}
    (hkept : c2.congestion.recovery = row.congestion.recovery)
    (hle : ack.val ≤ row.send.una.val) :
    ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack := by
  intro hE
  have hfast : row.congestion.recovery = .Fast := by rw [← hkept]; exact hE.1
  exact hE.2 ⟨hfast, Nat.le_trans hle (hrd.fast_una_le hft hfast)⟩

/-- **A kept-`<FIN>` join on an ACK of nothing new** (`keptReaction`: the loss suffix on the SACK
entry, the same-ACK quiet reaction otherwise) keeps `StreamClosed` (`sc_nonAdv_loss`,
`sc_nonAdv_quiet`). -/
theorem sc_kept {rs0 : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwR row inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwR l nm row inc) (hrd : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    (hncl : row.state ≠ .Closing) (hsent : row.state ≠ .SynSent)
    (hest : established inc.agreed inc.proto = true)
    (hiu : row.send.iss.val < row.send.una.val)
    {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg)
    (hnd : sg.text ≠ 0#usize ∨ ((sg.flags &&& arrive.FIN) != 0#u8) = true)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hgo : arrive.Conn.arrive_ack_with bR bM rR rM row sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hnadv : ¬ row.send.una.val < ack.val)
    (hcong : c'.congestion = c2.congestion)
    (hru : c'.ecn.reduced_until = c2.ecn.reduced_until)
    (t : Nat) (optUrg : Option Nat) {rs : List (Entry Msg)}
    (hrsE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack →
      rs = TcpLayerTopDataGeneralGoReact.lossSuffix row c' t (ecnOn row))
    (hrsQ : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack →
      rs = TcpLayerTopDataGeneralGoSameAckCong.quietReaction row c' t (decide (eceCut row sg))) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m ::
      (burstEs t none optUrg none false ++ rs)) := by
  by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered row c2 ack
  · rw [hrsE hent]
    exact sc_nonAdv_loss env hm hft hne hest hiu hseg hgo hlift hnadv hcong t optUrg
  · rw [hrsQ hent]
    exact sc_nonAdv_quiet env hm hrd hft hne hncl hsent hest hiu hseg hnd hgo hlift hnadv hent
      hcong hru t optUrg

#print axioms sc_kept

/-- A list with at most one congestion record has none before it. -/
theorem hone_of_single {es : List (Entry Msg)}
    (h : (es.filter Entry.isCongestion).length ≤ 1) :
    ∀ i t c, es[i]? = some (.congestion t c) →
      ∀ e ∈ es.take i, ∀ t' c', e ≠ .congestion t' c' := by
  intro i t c hi e he t' c' heq
  subst heq
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  have hd : Entry.congestion t c ∈ es.drop i := by
    rw [List.drop_eq_getElem_cons hlt, hget]
    exact List.Mem.head _
  have h1 : 0 < ((es.take i).filter Entry.isCongestion).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨he, rfl⟩)
  have h2 : 0 < ((es.drop i).filter Entry.isCongestion).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hd, rfl⟩)
  have h3 := congrArg (fun l => (l.filter Entry.isCongestion).length) (List.take_append_drop i es)
  simp only [List.filter_append, List.length_append] at h3
  omega

/-- **An arrival after a log with no congestion state, with a reaction of at most one record**
(the ACK of our SYN not yet taken): `StreamClosed.noCong_rx`. -/
theorem sc_noCong_single {net? : Option Network} {a : Agreed} {tr es : List (Entry Msg)}
    {x : Rx} {m : RecvMore}
    (hnone : ∀ j, congestionNow (tr.take j) = none) (htw : twLive a (proj tr) = false)
    (hnest : established a (proj tr) = false)
    (hq : ∀ e ∈ es, (∃ t c, e = .congestion t c) ∨
      (TcpLayerTopStreamClosed.QuietEntry e ∧ ∀ t c, e ≠ .idleRestart t c))
    (h1 : (es.filter Entry.isCongestion).length ≤ 1) :
    StreamClosed deviceMtu net? a (tr ++ .received x m :: es) :=
  StreamClosed.noCong_rx hnone htw hnest hq (hone_of_single h1)

/-- **A kept-`<FIN>` join's reaction after a log with no congestion state** (`keptReaction`):
the urgent report, then the loss suffix or the same-ACK quiet reaction, at most one record. -/
theorem sc_noCong_kept {net? : Option Network} {a : Agreed} {tr : List (Entry Msg)}
    {x : Rx} {m : RecvMore} {c c' : conn.Conn Bf Rn} {t : Nat} {optUrg : Option Nat}
    {rs : List (Entry Msg)}
    (hnone : ∀ j, congestionNow (tr.take j) = none) (htw : twLive a (proj tr) = false)
    (hnest : established a (proj tr) = false)
    (hrs : rs = TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c) ∨
      (∃ r, rs = TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t r) ∨
      ∃ red, rs = TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t red) :
    StreamClosed deviceMtu net? a (tr ++ .received x m :: (burstEs t none optUrg none false ++ rs)) := by
  refine sc_noCong_single hnone htw hnest ?_ ?_
  · intro e he
    rcases List.mem_append.mp he with he | he
    · right
      cases optUrg <;> simp [burstEs, optEntry, optCwnd] at he
      subst he
      exact ⟨trivial, by simp⟩
    · rcases hrs with rfl | ⟨r, rfl⟩ | ⟨red, rfl⟩
      · generalize ecnOn c = b at he
        simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, List.mem_cons, List.mem_append] at he
        rcases he with (rfl | he) | he
        · exact Or.inr ⟨trivial, by simp⟩
        · simp [optEntry] at he; exact Or.inl ⟨_, _, he⟩
        · cases b <;> simp [optCwnd] at he; subst he; exact Or.inr ⟨trivial, by simp⟩
      · unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at he
        split at he
        · cases he
        · rcases List.mem_cons.mp he with rfl | he
          · exact Or.inl ⟨_, _, rfl⟩
          · cases r <;> simp [optCwnd] at he; subst he; exact Or.inr ⟨trivial, by simp⟩
      · simp only [TcpLayerTopDataGeneralGoAdvCongCc.entryReaction, List.mem_cons] at he
        rcases he with rfl | rfl | he
        · exact Or.inr ⟨trivial, by simp⟩
        · exact Or.inl ⟨_, _, rfl⟩
        · cases red <;> simp [optCwnd] at he; subst he; exact Or.inr ⟨trivial, by simp⟩
  · rcases hrs with rfl | ⟨r, rfl⟩ | ⟨red, rfl⟩
    · cases optUrg <;> cases ecnOn c <;>
        simp only [burstEs, optEntry, optCwnd, TcpLayerTopDataGeneralGoReact.lossSuffix,
          List.append_nil, List.nil_append, List.cons_append, List.singleton_append] <;>
        exact Nat.le_of_eq rfl
    · unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      split <;> cases optUrg <;> cases r <;>
        simp only [burstEs, optEntry, optCwnd, List.append_nil, List.nil_append,
          List.cons_append, List.singleton_append] <;>
        first | exact Nat.le_of_eq rfl | exact Nat.zero_le _
    · cases optUrg <;> cases red <;>
        simp only [burstEs, optEntry, optCwnd, TcpLayerTopDataGeneralGoAdvCongCc.entryReaction,
          List.append_nil, List.nil_append, List.cons_append, List.singleton_append] <;>
        exact Nat.le_of_eq rfl

end TcpLayerTopStreamClosedPeerFin
