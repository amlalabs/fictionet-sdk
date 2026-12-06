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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Min64

/-! # TcpLayerTopStreamClosedRx: an arrival's own closures on an established row

The pieces of `TcpLayerTopStreamClosed.RxClosed` every processed arrival on a synchronized row
shares:

* `eceCut_of_trigger`: an ECN-Echo that triggers `ecn` or `cwndEce` (ECN set up, the window not
  yet reduced, our SYN acknowledged) makes `handle_ece` cut (RFC 3168 section 6.1.2): the
  native guard holding would mean a reduced window (`RowMatchesInc.ecn_sync`, its clause on
  `reduced_until`).
* `rxClosed_noCut`: an arrival that does not cut opens neither ECN closure, and opens no `ack`
  closure: on an established row fast recovery comes with a loss episode
  (`RowMatchesInc.cong_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock eceGuard ece_bit)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamClosedRx

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row c : conn.Conn Bf Rn} {inc : Inc Msg}
  {sg : arrive.Seg} {seg : Segment}

/-- **An ECN-Echo trigger is a cut.** -/
theorem eceCut_of_trigger (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hseg : SegRel sg seg) (hiss : row.send.iss.val < row.send.una.val)
    (hece : seg.header.flags.ece = true) (hmay : ecnMayMark inc.proto = true)
    (hred : reducedThisWindow inc.agreed (entries inc.log) = false) : eceCut c sg := by
  obtain ⟨_, h2, _, _, _, _, h7, _⟩ := hm.ecn_sync hft
  have hon : row.agreed.ecn = .On := h2 hmay
  refine ⟨?_, ?_⟩
  · unfold eceBlock
    have h1 : ecnOn c = true := by unfold ecnOn; rw [hag, hon]
    have h3 : ((sg.flags &&& arrive.ECE) != 0#u8) = true := by
      rw [ece_bit, ← hseg.flags]; exact hece
    rw [h1, h3]; rfl
  · intro hg
    unfold eceGuard at hg
    rw [hs, he] at hg
    rcases hg with h | h | h
    · omega
    · rw [h7 (Or.inl h)] at hred; cases hred
    · rw [h7 (Or.inr h)] at hred; cases hred

/-- **A processed arrival that does not cut closes its own closures**, on a row established
before it with its SYN acknowledged. -/
theorem rxClosed_noCut (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hseg : SegRel sg seg) (hiss : row.send.iss.val < row.send.una.val)
    (hnocut : ¬ eceCut c sg) {x : Rx} {m : RecvMore} (hx : x.seg = seg)
    (sfx : List (Entry Msg)) :
    TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (.received x m :: sfx) 0 (.received x m) := by
  have htake : (entries inc.log ++ Entry.received x m :: sfx).take
      ((entries inc.log).length + 0) = entries inc.log := by simp
  have hp : proj (entries inc.log) = inc.proto := rfl
  refine ⟨x, m, rfl, ?_, ?_, ?_⟩
  · intro _ hrec hlep pc _
    rw [htake] at hrec hlep
    have hsome := (hm.cong_sync hft hest).2.2.2.2.2.2.1 hrec
    revert hsome hlep
    cases (lossEpisode inc.agreed (entries inc.log)).1 <;> simp
  · intro pc _ hece _ _ hmay _ hred
    rw [htake, hp] at hmay
    rw [htake] at hred
    exact absurd (eceCut_of_trigger hm hft hag hs he hseg hiss (by rw [← hx]; exact hece) hmay hred)
      hnocut
  · intro pc _ hece _ _ hmay _ _ _ hred
    rw [htake, hp] at hmay
    rw [htake] at hred
    exact absurd (eceCut_of_trigger hm hft hag hs he hseg hiss (by rw [← hx]; exact hece) hmay hred)
      hnocut

/-! ## Appending an arrival and its reaction -/

open TcpLayerTopStreamClosed (QuietEntry CongClosed RxClosed take_len_add)
open TcpLayerTopDataProcBurst (optEntry optCwnd)

/-- Entries that send nothing keep `ectEver`. -/
theorem ectEver_append_noSend (tr p : List (Entry Msg))
    (h : ∀ e ∈ p, ∀ y, e.event? ≠ some (.sent y)) :
    ectEver (proj (tr ++ p)) = ectEver (proj tr) := by
  unfold ectEver txs proj
  rw [List.filterMap_append, List.filterMap_append, List.any_append]
  have hnil : (p.filterMap Entry.event?).filterMap Event.tx? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro ev hev
    obtain ⟨e, he, hee⟩ := List.mem_filterMap.mp hev
    cases ev with
    | sent y => exact absurd hee (h e he y)
    | _ => rfl
  rw [hnil]; simp

/-- `ectEver` at any point of an appended suffix that sends nothing is the log's. -/
theorem ectEver_take_noSend (tr sfx : List (Entry Msg)) (j : Nat)
    (h : ∀ e ∈ sfx, ∀ y, e.event? ≠ some (.sent y)) :
    ectEver (proj ((tr ++ sfx).take (tr.length + j))) = ectEver (proj tr) := by
  rw [take_len_add]
  exact ectEver_append_noSend tr _ (fun e he => h e (List.mem_of_mem_take he))

/-- A congestion record with `.cwndReduced` after it closes its `cwndCong` trigger. -/
theorem congClosed_of_cwndReduced {a : Agreed} {tr sfx : List (Entry Msg)} {j k t t' : Nat}
    {c : CongestionVars} (hjk : j < k) (hk : sfx[k]? = some (.wire (.cwndReduced t'))) :
    CongClosed a tr sfx j (.congestion t c) :=
  ⟨t, c, rfl, fun _ _ _ _ _ => ⟨k, t', hjk, hk⟩⟩

/-- A congestion record logged before any ECT closes its `cwndCong` trigger. -/
theorem congClosed_of_noEct {a : Agreed} {tr sfx : List (Entry Msg)} {j t : Nat}
    {c : CongestionVars} (h : ectEver (proj ((tr ++ sfx).take (tr.length + j))) = false) :
    CongClosed a tr sfx j (.congestion t c) :=
  ⟨t, c, rfl, fun _ _ _ _ hect => by rw [h] at hect; cases hect⟩

/-- A congestion record at the end of fast recovery (its deflation) closes its `cwndCong`
trigger. -/
theorem congClosed_of_deflation {a : Agreed} {tr sfx : List (Entry Msg)} {j t : Nat}
    {c : CongestionVars}
    (h : isRecoveryDeflation a ((tr ++ sfx).take (tr.length + j)) = true) :
    CongClosed a tr sfx j (.congestion t c) :=
  ⟨t, c, rfl, fun _ _ _ hd _ => by rw [h] at hd; cases hd⟩

/-- **An arrival that closes its own closures, and a reaction whose entries are quiet or
congestion records that close theirs, keep `StreamClosed`**, on a log not in TIME-WAIT. -/
theorem _root_.TcpLayerTopInv.StreamClosed.rx_append {net? : Option Network} {a : Agreed}
    {tr es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (h : StreamClosed net? a tr) (htw : twLive a (proj tr) = false)
    (hrx : RxClosed a tr (.received x m :: es) 0 (.received x m))
    (hes : ∀ j e, es[j]? = some e →
      QuietEntry e ∨ CongClosed a tr (.received x m :: es) (j + 1) e) :
    StreamClosed net? a (tr ++ .received x m :: es) := by
  refine h.append_ok ?_ (fun h' => by rw [htw] at h'; cases h')
  intro j e hj
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact Or.inr (Or.inr (Or.inr (Or.inl hrx)))
  · simp only [List.getElem?_cons_succ] at hj
    rcases hes j e hj with hq | hc
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hc))

/-- The `ack` closure of a processed arrival on an established row is never open: fast
recovery comes with a loss episode (`RowMatchesInc.cong_sync`). -/
theorem rxAck_closed (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true) {x : Rx} (sfx : List (Entry Msg)) {j : Nat}
    (hj : (entries inc.log ++ sfx).take ((entries inc.log).length + j) = entries inc.log) :
    acksNew inc.agreed (proj ((entries inc.log ++ sfx).take ((entries inc.log).length + j))) x =
        true →
      inRecovery inc.agreed ((entries inc.log ++ sfx).take ((entries inc.log).length + j)) = true →
      (lossEpisode inc.agreed
        ((entries inc.log ++ sfx).take ((entries inc.log).length + j))).1.isNone = true →
      ∀ pc, congestionNow ((entries inc.log ++ sfx).take ((entries inc.log).length + j)) = some pc →
      ∃ k t c, j < k ∧ sfx[k]? = some (.congestion t c) ∧ c.cwnd ≤ pc.ssthresh := by
  intro _ hrec hlep pc _
  rw [hj] at hrec hlep
  have hsome := (hm.cong_sync hft hest).2.2.2.2.2.2.1 hrec
  revert hsome hlep
  cases (lossEpisode inc.agreed (entries inc.log)).1 <;> simp

/-- **A processed arrival that cuts closes its own closures** when its reaction carries a
congestion record within the RFC 3168 section 6.1.2 bound (`hrec`) and, at cwnd <= SMSS with ECT
sent, a `.cwndReduced` (`hcwr`). -/
theorem rxClosed_cut (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    {x : Rx} {m : RecvMore} (es : List (Entry Msg))
    (hrec : ∀ pc, congestionNow (entries inc.log) = some pc →
      ∃ (k t : Nat) (c : CongestionVars), es[k]? = some (Entry.congestion t c) ∧
        c.cwnd ≤ (if cubicOn (entries inc.log)
          then max (7 * flightSize inc.agreed inc.proto / 10) c.smss
          else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto) c.smss)
    (hcwr : ∀ pc, congestionNow (entries inc.log) = some pc → pc.cwnd ≤ pc.smss →
      ectEver inc.proto = true →
        ∃ (k t' : Nat), es[k]? = some (Entry.wire (Event.cwndReduced t'))) :
    RxClosed inc.agreed (entries inc.log) (.received x m :: es) 0 (.received x m) := by
  have htake : (entries inc.log ++ Entry.received x m :: es).take
      ((entries inc.log).length + 0) = entries inc.log := by simp
  have hp : proj (entries inc.log) = inc.proto := rfl
  refine ⟨x, m, rfl, rxAck_closed hm hft hest _ htake, ?_, ?_⟩
  · intro pc _ _ _ _ _ hpc _
    rw [htake] at hpc
    obtain ⟨k, t, c, hk, hb⟩ := hrec pc hpc
    refine ⟨k + 1, t, c, by omega, by simpa using hk, ?_⟩
    rw [htake, hp]; exact hb
  · intro pc _ _ _ _ _ hect hpc hle _
    rw [htake] at hpc
    rw [htake, hp] at hect
    obtain ⟨k, t', hk⟩ := hcwr pc hpc hle hect
    exact ⟨k + 1, t', by omega, by simpa using hk⟩

/-- A row not in TIME-WAIT has a log not in TIME-WAIT. -/
theorem twLive_false_of_row (hm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait) :
    twLive inc.agreed (proj (entries inc.log)) = false := by
  have h := (hm.state_sync hft).1
  show (timeWait inc.agreed inc.proto && _) = false
  rw [h]
  cases hs : row.state <;> first | exact absurd hs hne | rfl

/-- With ECN off on the row no ECT was ever sent (`RowMatchesInc.ecn_sync`). -/
theorem ectEver_false_of_off (hm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hoff : row.agreed.ecn = .Off) :
    ectEver inc.proto = false := by
  cases h : ectEver inc.proto
  · rfl
  · rw [(hm.ecn_sync hft).1 h] at hoff; cases hoff

theorem off_of_ecnOn_false {B E : Type} {c : conn.Conn B E} {row : conn.Conn Bf Rn}
    (hag : c.agreed.ecn = row.agreed.ecn) (h : ecnOn c = false) : row.agreed.ecn = .Off := by
  rw [← hag]; unfold ecnOn at h; revert h; cases c.agreed.ecn <;> simp

/-- **An arrival and its loss reaction** (`lossSuffix`: `.lossDetected`, the congestion record,
`.cwndReduced` with ECN on), after an optional urgent report, keep `StreamClosed` when the
arrival closes its own closures: the record is followed by `.cwndReduced`, or ECN is off and no
ECT was sent. -/
theorem sc_rx_lossSuffix (hm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    {B E : Type} {c c' : conn.Conn B E} (hag : c.agreed.ecn = row.agreed.ecn)
    {x : Rx} {m : RecvMore} {t : Nat} (u : Option Nat)
    (hrx : RxClosed inc.agreed (entries inc.log)
      (.received x m :: (optEntry u (fun n => Entry.report t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c))) 0 (.received x m)) :
    StreamClosed (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      (optEntry u (fun n => Entry.report t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c))) := by
  refine hm.stream_closed.rx_append (twLive_false_of_row hm hft hne) hrx ?_
  have hns : ∀ e ∈ (Entry.received x m :: (optEntry u (fun n => Entry.report t (.urgent n)) ++
      TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c)) : List (Entry Msg)),
      ∀ y, e.event? ≠ some (.sent y) := by
    intro e he y
    cases u <;> cases hr : ecnOn c <;>
      simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, 
        TcpLayerTopDataProcBurst.optCwnd, hr, List.mem_cons, List.mem_append, List.mem_singleton,
        List.nil_append, List.cons_append, List.append_nil, List.not_mem_nil, ↓reduceIte,
        Bool.false_eq_true, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Entry.event?]
  have noEct : ∀ (j t0 : Nat) (cv : CongestionVars), ecnOn c = false →
      CongClosed inc.agreed (entries inc.log)
      (.received x m :: (optEntry u (fun n => Entry.report t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c))) j (.congestion t0 cv) := by
    intro j t0 cv hr
    apply congClosed_of_noEct
    rw [ectEver_take_noSend _ _ _ hns]
    exact ectEver_false_of_off hm hft (off_of_ecnOn_false hag hr)
  intro j e hj
  cases u <;> cases hr : ecnOn c
  · simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd, hr,
      List.nil_append, List.cons_append, List.append_nil, ↓reduceIte, Bool.false_eq_true] at hj
    rcases j with _ | _ | j <;> simp at hj <;> subst hj
    · left; trivial
    · right; have h := noEct (0 + 1 + 1) t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hr; rw [hr] at h; exact h
  · simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd, hr,
      List.nil_append, List.cons_append, List.append_nil, ↓reduceIte] at hj
    rcases j with _ | _ | _ | j <;> simp at hj <;> subst hj
    · left; trivial
    · right; refine congClosed_of_cwndReduced (k := 3) (t' := t) (by omega) ?_
      simp [TcpLayerTopDataGeneralGoReact.lossSuffix, optCwnd, optEntry]
    · left; trivial
  · simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd, hr,
      List.nil_append, List.cons_append, List.append_nil, ↓reduceIte, Bool.false_eq_true] at hj
    rcases j with _ | _ | _ | j <;> simp at hj <;> subst hj
    · left; trivial
    · left; trivial
    · right; have h := noEct (0 + 1 + 1 + 1) t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hr; rw [hr] at h; exact h
  · simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd, hr,
      List.nil_append, List.cons_append, List.append_nil, ↓reduceIte] at hj
    rcases j with _ | _ | _ | _ | j <;> simp at hj <;> subst hj
    · left; trivial
    · left; trivial
    · right; refine congClosed_of_cwndReduced (k := 4) (t' := t) (by omega) ?_
      simp [TcpLayerTopDataGeneralGoReact.lossSuffix, optCwnd, optEntry]
    · left; trivial

/-! ## Native: an ACK outside fast recovery does not lower cwnd below the cap -/

private theorem lw_eq : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
  unfold congestion.LARGEST_WINDOW; rfl

private theorem sat_add_val' (a b : U64) :
    (core.num.U64.saturating_add a b).val = min 18446744073709551615 (a.val + b.val) := by
  rw [core.num.U64.saturating_add_val_eq, UScalar.max_def]
  simp [UScalarTy.numBits]

/-- `open_ack` (RFC 5681 section 3.1) never lowers a cwnd at most `LARGEST_WINDOW`. -/
theorem open_ack_cwnd_ge {c c' : congestion.Congestion} {bytes una next : U64}
    (h : congestion.open_ack c bytes una next = ok c') (hlw : c.cwnd.val ≤ 1073725440) :
    c.cwnd.val ≤ c'.cwnd.val := by
  unfold congestion.open_ack at h
  split at h
  · rw [← TcpLayerArrive.ok_inj h]
  split at h
  · obtain ⟨i, hi, h⟩ := TcpLayerArrive.bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := TcpLayerArrive.bind_ok_inv h
    rw [← TcpLayerArrive.ok_inj h]
    rw [lw_eq] at hi2
    have h2 : i2.val = 1073725440 := by rw [← TcpLayerArrive.ok_inj hi2]; rfl
    show c.cwnd.val ≤ i3.val
    rw [TcpEffect.min64_val hi3, sat_add_val', h2]
    omega
  split at h
  · rw [← TcpLayerArrive.ok_inj h]
  · obtain ⟨i, hi, h⟩ := TcpLayerArrive.bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := TcpLayerArrive.bind_ok_inv h
    rw [← TcpLayerArrive.ok_inj h]
    rw [lw_eq] at hi2
    have h2 : i2.val = 1073725440 := by rw [← TcpLayerArrive.ok_inj hi2]; rfl
    show c.cwnd.val ≤ i3.val
    rw [TcpEffect.min64_val hi3, sat_add_val', h2]
    omega

/-- `cubic_new_ack` outside fast recovery (RFC 9438 sections 4.2-4.5) never lowers a cwnd at
most `LARGEST_WINDOW`. -/
theorem cubic_new_ack_cwnd_ge {c c' : congestion.Congestion} {cb cb' : congestion.Cubic}
    {acked ack rtt now : U64} {app : Bool}
    (run : congestion.cubic_new_ack c cb acked ack rtt now app = ok (c', cb'))
    (nonFast : c.recovery ≠ .Fast) (hlw : c.cwnd.val ≤ 1073725440) :
    c.cwnd.val ≤ c'.cwnd.val := by
  obtain ⟨empty, appl, -, -, -, -⟩ :=
    TcpLayerCubic.cubic_new_ack_other_arms c c' cb cb' acked ack rtt now app run nonFast
  by_cases zero : acked.val = 0
  · rw [(empty zero).1]
  by_cases happ : app = true
  · rw [(appl (Nat.pos_of_ne_zero zero) happ).1]
  by_cases slow : c.cwnd.val ≤ c.ssthresh.val
  · have happ' : app = false := by cases app <;> simp_all
    subst happ'
    unfold congestion.cubic_new_ack at run
    obtain ⟨⟨mode, fast⟩, hmode, run⟩ := TcpLayerArrive.bind_ok_inv run
    have notFast : fast = false := by
      cases he : c.recovery with
      | None => rw [he] at hmode; exact (Prod.mk.inj (TcpLayerArrive.ok_inj hmode)).2.symm
      | Fast => exact absurd he nonFast
      | Timeout => rw [he] at hmode; exact (Prod.mk.inj (TcpLayerArrive.ok_inj hmode)).2.symm
    subst fast
    have hne : ¬ acked = 0#u64 := fun h0 => zero (by rw [h0]; rfl)
    have hss : c.cwnd ≤ c.ssthresh := slow
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hne, hss] at run
    obtain ⟨i, hi, run⟩ := TcpLayerArrive.bind_ok_inv run
    simp only [lift, bind_ok] at run
    obtain ⟨i2, hi2, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨i3, hi3, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨hc', -⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
    subst hc'
    rw [lw_eq] at hi2
    have h2 : i2.val = 1073725440 := by rw [← TcpLayerArrive.ok_inj hi2]; rfl
    show c.cwnd.val ≤ i3.val
    rw [TcpEffect.min64_val hi3, sat_add_val', h2]
    omega
  · exact TcpLayerCubic.cubic_new_ack_ca_window_mono c c' cb cb' acked ack rtt now app run nonFast
      (Nat.lt_of_not_ge slow)

/-! ## The end of fast recovery: a deflation -/

/-- A record after an arrival that acknowledges new data in fast recovery or a loss episode,
with only non-congestion reaction entries between, is the recovery's deflation. -/
theorem deflation_of_recovery {a : Agreed} {tr pre : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (hpre : ∀ e ∈ pre, e.isReaction = true ∧ e.isCongestion = false)
    (hacks : acksNew a (proj tr) x = true)
    (hrec : inRecovery a tr = true ∨ (lossEpisode a tr).1.isSome = true) :
    isRecoveryDeflation a (tr ++ Entry.received x m :: pre) = true := by
  unfold isRecoveryDeflation
  rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react tr _ pre rfl
    (fun e he => (hpre e he).1)]
  simp only [TcpLayerTopDataProcTail.drop_append_head_react,
    List.take_append_of_le_length (Nat.le_refl _), List.take_length, hacks, Bool.true_or,
    Bool.and_true]
  have hnc : pre.any Entry.isCongestion = false := by
    rw [List.any_eq_false]; intro e he; simp [(hpre e he).2]
  rw [hnc]
  rcases hrec with h | h <;> simp [h]

/-! ## An advancing arrival's burst -/

theorem congestionNow_append_noCong {tr es : List (Entry Msg)}
    (hes : ∀ e ∈ es, (∀ t c, e ≠ .congestion t c) ∧ (∀ t c, e ≠ .idleRestart t c)) :
    congestionNow (tr ++ es) = congestionNow tr := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    have he := hes e (by simp)
    rw [← List.append_assoc, TcpLayerTopStreamClosed.congestionNow_snoc_quiet' _ _ he.1 he.2]
    exact ih (fun e' he' => hes e' (List.mem_append_left _ he'))

/-- **An arrival and its burst** (`burstEs`: an RTT sample, an urgent report, the congestion
record, `.cwndReduced` when `emit`) keep `StreamClosed` when the arrival closes its own
closures and the record closes its `cwndCong`: `.cwndReduced` follows it, it does not lower cwnd,
or it is the deflation at the end of fast recovery. -/
theorem sc_rx_burst (hm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    {emit : Bool}
    (hrx : RxClosed inc.agreed (entries inc.log)
      (.received x m :: TcpLayerTopDataGeneralGoAdvReact.burstEs t optRtt optUrg (some cv) emit)
      0 (.received x m))
    (hcv : emit = true ∨
      (∀ pc, congestionNow (entries inc.log) = some pc → pc.cwnd ≤ cv.cwnd) ∨
      isRecoveryDeflation inc.agreed (entries inc.log ++ .received x m ::
        TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg) = true) :
    StreamClosed (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      TcpLayerTopDataGeneralGoAdvReact.burstEs t optRtt optUrg (some cv) emit) := by
  refine hm.stream_closed.rx_append (twLive_false_of_row hm hft hne) hrx ?_
  set hd := (TcpLayerTopDataGeneralGoAdvCong.headEs t optRtt optUrg : List (Entry Msg)) with hhd
  have hes : TcpLayerTopDataGeneralGoAdvReact.burstEs t optRtt optUrg (some cv) emit =
      hd ++ Entry.congestion t cv :: optCwnd emit t := by
    simp [hhd, TcpLayerTopDataGeneralGoAdvReact.burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      optEntry, List.append_assoc]
  have hdq : ∀ e ∈ hd, QuietEntry e ∧ (∀ t c, e ≠ .congestion t c) ∧
      (∀ t c, e ≠ .idleRestart t c) := by
    intro e he
    rw [hhd] at he
    simp only [TcpLayerTopDataGeneralGoAdvCong.headEs, List.mem_append] at he
    cases optRtt <;> cases optUrg <;> simp [optEntry] at he <;>
      rcases he with rfl | rfl <;> exact ⟨trivial, by simp, by simp⟩
  intro j e hj
  rw [hes] at hj
  rcases Nat.lt_trichotomy j hd.length with hlt | heq | hgt
  · rw [List.getElem?_append_left hlt] at hj
    exact Or.inl (hdq e (List.mem_of_getElem? hj)).1
  · subst heq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    right
    have htake : (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataGeneralGoAdvReact.burstEs t optRtt optUrg (some cv) emit).take
          ((entries inc.log).length + (hd.length + 1)) = entries inc.log ++ Entry.received x m :: hd := by
      rw [take_len_add, hes]; simp
    have hnow : congestionNow (entries inc.log ++ Entry.received x m :: hd) =
        congestionNow (entries inc.log) := by
      rw [show entries inc.log ++ Entry.received x m :: hd =
        entries inc.log ++ (Entry.received x m :: hd) from rfl]
      apply congestionNow_append_noCong
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨by simp, by simp⟩
      · exact (hdq e he).2
    rcases hcv with hem | hle | hdef
    · subst hem
      refine congClosed_of_cwndReduced (k := hd.length + 2) (t' := t) (by omega) ?_
      rw [hes]; simp [List.getElem?_append_right]
    · refine ⟨t, cv, rfl, fun pc hpc hcut _ _ => ?_⟩
      rw [htake, hnow] at hpc
      have := hle pc hpc
      omega
    · refine ⟨t, cv, rfl, fun pc _ _ hd' _ => ?_⟩
      rw [htake, hdef] at hd'
      cases hd'
  · rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hj
    obtain ⟨k, hk⟩ : ∃ k, j - hd.length = k + 1 := ⟨j - hd.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at hj
    left
    have hm' := List.mem_of_getElem? hj
    cases emit <;> simp [optCwnd] at hm'
    subst hm'; trivial

/-- The head of an advancing burst (RTT sample, urgent report) is reaction entries that are no
congestion record. -/
theorem headEs_noCong (t : Nat) (r u : Option Nat) :
    ∀ e ∈ (TcpLayerTopDataGeneralGoAdvCong.headEs t r u : List (Entry Msg)),
      e.isReaction = true ∧ e.isCongestion = false := by
  intro e he
  simp only [TcpLayerTopDataGeneralGoAdvCong.headEs, List.mem_append] at he
  cases r <;> cases u <;> simp [optEntry] at he <;> rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩

section AdvWalk
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR' : core.convert.AsRef E (Slice assemble.Run)} {eM' : core.convert.AsMut E (Slice assemble.Run)}

/-- **An advancing ACK outside fast recovery that neither cuts on ECN-Echo nor enters recovery
does not lower cwnd** (a cwnd at most `LARGEST_WINDOW`): the ECN-Echo in a reduced window keeps
it (`adv_ece_no_eceCut_congestion`); otherwise `open_ack` or `cubic_new_ack` grows it. -/
theorem adv_noCut_cwnd_ge (lwE : PoolProofs.Lawful eR' eM')
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR' eM' c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (nonFast : c.congestion.recovery ≠ .Fast) (quiet : c2.congestion.recovery ≠ .Fast)
    (cold : ColdMaskSound c) (noCut : ¬ eceCut c seg)
    (hlw : c.congestion.cwnd.val ≤ 1073725440) :
    c.congestion.cwnd.val ≤ c2.congestion.cwnd.val := by
  by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨kept, -⟩ := TcpLayerTopDataGeneralGoAdvCongCc.adv_ece_no_eceCut_congestion lwE hsacked
      hlim hwfc notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle nonFast echo.1 echo.2
      noCut quiet
    rw [kept]
  · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases enabled : c.agreed.ecn
      · exact Or.inl rfl
      · cases ece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · exact Or.inr rfl
        · exact (echo ⟨enabled, ece⟩).elim
    obtain ⟨bytes, cg, hcase, actual, -, -, cubic, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_open_congestion_cc lwE hsacked hlim hwfc.1
        notSynReceived notTimeWait recvLimit shift hgo hlift hadv hle nonFast noEcho cold quiet
    rw [actual]
    rcases hcase with hopen | ⟨hcub, -⟩
    · exact open_ack_cwnd_ge hopen hlw
    · obtain ⟨-, ackv, rtt, now, app, run⟩ := cubic hcub
      rw [← actual] at run
      have := cubic_new_ack_cwnd_ge run nonFast hlw
      rw [actual] at this
      exact this

end AdvWalk

end TcpLayerTopStreamClosedRx
