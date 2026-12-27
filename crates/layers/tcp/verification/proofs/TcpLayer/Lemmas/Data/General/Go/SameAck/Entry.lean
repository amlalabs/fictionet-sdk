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
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.DuplicateEpoch
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard

/-! # The SACK entry on a same ACK: `cong_sync` (`TcpLayerTopDataGeneralGoSameAckEntry`)

On an ACK at SND.UNA the ACK check's SACK step can enter fast recovery (RFC 6675
section 5: `IsLost(SND.UNA + 1)` on the scoreboard, `enter_sack_recovery`). The
record's reaction is then `lossSuffix`: the loss of the octet at SND.UNA, the
congestion record of the processed row's values, and `cwndReduced` when `reduced`.

* `same_ack_entry_cong_sync`: `RowMatchesInc.cong_sync` of the processed row for that
  log, in any of the six open states, for any arrival that is not the third duplicate ACK
  (`DupFirstGuard`, where the duplicate stage itself starts fast recovery). A
  duplicate-shaped arrival (no text, no `<FIN>`, data in flight, the last window heard)
  counts one more duplicate on both sides before the entry. The row facts come from
  `same_ack_congestion`'s duplicate stage and entry disjunct and `same_ack_entry_facts`,
  the new episode's budget against the log's outstanding segments from
  `RowRecovery.flight_cover`; the log side is `same_ack_cong_sync_third`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckEntry

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`cong_sync` after the SACK entry on a same ACK** (RFC 6675 section 5, RFC 5681
section 4.3): the ACK check on the row `c` (any open state) returns `c2` whose recovery
state changed (`hentered`), the arrival is not the third duplicate ACK (`hnothird`), it is
an RFC 5681 duplicate ACK exactly when it is duplicate-shaped (`hdupiff`), and the receive tail keeps the ACK check's
congestion and cold send state and SND.UNA and SND.MAX (`hcong`, `hcold`, `huna`,
`hmax`). Then the record's new log `inc.log ++ .received x m :: (ur ++ lossSuffix)`,
with the optional urgent report `ur`, keeps `cong_sync`. -/
theorem same_ack_entry_cong_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {t : Nat} {reduced : Bool} {ur : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hnothird : ¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = seg.window ∧
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una))
    (hdupiff : isDuplicateAck inc.agreed inc.proto x = true ↔
      (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window))
    (hentered : c2.congestion.recovery ≠ c.congestion.recovery)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hcong : c'.congestion = c2.congestion) (hcold : c'.send_cold = c2.send_cold)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hur : ur = [] ∨ ∃ tu n, ur = [Entry.report tu (.urgent n)]) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (ur ++ TcpLayerTopDataGeneralGoReact.lossSuffix c c' t reduced))) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  -- the ACK check: the duplicate stage keeps the congestion values, then the SACK entry
  obtain ⟨_, lifted, _, same⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at lifted
  obtain ⟨cg, c3, hframe, hround, hdupq, hnod, hentry, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwE env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) env.state hgo
      lifted le_rfl
  have fmss := hframe.mss_kept
  have frec := hframe.recover_kept
  have frecov := hframe.recovery_kept
  have fdup := hframe.duplicate_acks_kept
  -- a duplicate-shaped arrival does not pass `DupFirstGuard` (not the third duplicate)
  have hng : (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = seg.window) →
      ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
    intro hD hg
    obtain ⟨g1, g2, g3⟩ := hg
    exact hnothird ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2,
      by rw [← frecov]; exact g1, by rw [← fdup]; exact g2, by rw [← frec]; exact g3⟩
  -- the duplicate stage keeps every value but cwnd and the duplicate count
  have hc3 : c3.recovery = cg.recovery ∧ c3.recover = cg.recover ∧ c3.mss = cg.mss ∧
      c3.round_end = cg.round_end := by
    by_cases hD : seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window
    · obtain ⟨hq, -⟩ := hdupq rfl hiu hD (hng hD)
      rw [hq]; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨hq, -⟩ := hnod (fun _ _ => hD)
      rw [hq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hr3 : c3.recovery = c.congestion.recovery := hc3.1.trans frecov
  have hv3 : c3.recover = c.congestion.recover := hc3.2.1.trans frec
  have hm3 : c3.mss = c.congestion.mss := hc3.2.2.1.trans fmss
  have hre3 : c3.round_end = cg.round_end := hc3.2.2.2
  rcases hentry with ⟨hsame, -⟩ | ⟨r3, -, pre, sec, r3_pre, d, ece, _adv, ns, dupStep, run, hc2cong, hc2cold, -⟩
  · exact absurd (by rw [hsame, hr3]) hentered
  have pcong : r3.congestion = c3 := pre.2.2.2.1
  obtain ⟨enone, ecover, -, -, efast, emss, erec, -⟩ := id sec
  obtain ⟨_, _, _, hr3eq, _⟩ := dupStep.exists_shape
  have pre_pre : TcpLayerTopDataGeneralGoReactCong.PreEntry c r3_pre c3 c2.sacked := by
    rw [hr3eq] at pre; exact pre
  have hmss3_pre : r3_pre.congestion.mss.val ≤ 65535 := by rw [pre_pre.2.2.2.1, hm3]; exact env.cong.1
  have hne3 : d.congestion.recovery ≠ r3_pre.congestion.recovery := by
    intro same
    have h0 : r3_pre.congestion.recovery = .None := by rw [hr3eq] at enone; exact enone
    rw [hc2cong, same, h0] at efast
    cases efast
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.enter_sack_recovery_entered hmss3_pre run hne3
  obtain ⟨pu, pm, -, pcong_pre, ppls, pple, -, piss, pfin, plfs⟩ := pre_pre
  have k1 : c2.congestion.duplicate_acks = c3.duplicate_acks := by rw [hc2cong, e1, pcong_pre]
  have k2 : c2.congestion.round_end = c3.round_end := by rw [hc2cong, e2, pcong_pre]
  have k3 : c2.send_cold.loss_flight.val = c.send.max.val - c.send.una.val := by rw [hc2cold, e3, pu, pm]
  have k4 : c2.send_cold.ep_seg_sent.val = 0 := by rw [hc2cold]; exact e4
  have k5 : c2.send_cold.prev_loss_start = c.send_cold.prev_loss_start := by rw [hc2cold, e5, ppls]
  have k6 : c2.send_cold.prev_loss_end = c.send_cold.prev_loss_end := by rw [hc2cold, e6, pple]
  have k7 : 1 < c2.send_cold.ep_seg_budget.val →
      0 < c.send_cold.largest_flight_segment.val ∧
      c2.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - c.send.una.val) -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen c c.send.una c.send.max +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen c c.send.una c.send.max) +
        c.send_cold.largest_flight_segment.val - 1) /
          c.send_cold.largest_flight_segment.val) / 2) 1 := by
    intro hgt
    rw [hc2cold] at hgt ⊢
    obtain ⟨hpos, hb⟩ := e7 hgt
    rw [pu, pm, TcpLayerTopCloseArriveCcSpec.recoverySynLen_congr piss,
      TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr pfin, plfs] at hb
    rw [plfs] at hpos
    exact ⟨hpos, hb⟩
  -- the row was outside fast recovery, with no post-RTO recovery point
  have hnf : c.congestion.recovery ≠ .Fast := by
    rw [← hr3, ← pcong, enone]; intro h; cases h
  have hnoRto : rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
    by_contra hne
    have h1 := hrec.rtoStrict hft (Nat.lt_of_lt_of_le hiu env.una_le_max) hne
    have h2 := ecover
    rw [pcong, hv3, pre.1] at h2
    omega
  -- the log after the arrival: nothing new acknowledged, no duplicate counted
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hold : Fld.cong_sync.holds deviceMtu lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨-, -, -, o4, o5, -⟩ := hold hft hestL
  -- the duplicate count: one more on both sides for a duplicate-shaped arrival, else kept
  have hdupS : (c'.congestion.duplicate_acks.val ≥ 3 ↔
        dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) ≥ 3) ∧
      (c'.congestion.duplicate_acks.val < 3 → c'.congestion.duplicate_acks.val =
        dupAcks inc.agreed (entries inc.log ++ [Entry.received x m])) := by
    have hdC : c'.congestion.duplicate_acks = c3.duplicate_acks := by rw [hcong, k1]
    rw [hdC, TcpLayerTopDataProcSnd.dupAcks_snoc_rx,
      show proj (entries inc.log) = inc.proto from rfl, hnew]
    by_cases hD : seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window
    · rw [hdupiff.mpr hD]
      simp only [Bool.false_eq_true, ↓reduceIte, eq_self_iff_true]
      have hq := (hdupq rfl hiu hD (hng hD)).2.1
      rw [hq, fdup]
      have hb : c.congestion.duplicate_acks.val < 2 ^ 64 := c.congestion.duplicate_acks.hBounds
      rcases Nat.lt_or_ge c.congestion.duplicate_acks.val 3 with hlt | hge
      · have e := o5 hlt
        refine ⟨⟨fun _ => by omega, fun _ => by omega⟩, fun _ => by omega⟩
      · have e := o4.mp hge
        refine ⟨⟨fun _ => by omega, fun _ => by omega⟩, fun _ => by omega⟩
    · rw [Bool.eq_false_iff.mpr (fun h => hD (hdupiff.mp h))]
      simp only [Bool.false_eq_true, ↓reduceIte, eq_self_iff_true]
      obtain ⟨hq, -⟩ := hnod (fun _ _ => hD)
      have hd3 : c3.duplicate_acks = c.congestion.duplicate_acks := by rw [hq, fdup]
      rw [hd3]
      exact ⟨o4, o5⟩
  -- the new episode's budget against the log's outstanding segments
  have hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1 := by
    refine TcpLayerTopDataArriveQuietResidual.third_budget_of_gt_one (fun hgt => ?_)
    rw [hcold] at hgt ⊢
    obtain ⟨hpos, hb⟩ := k7 hgt
    have hissSome : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
      change (sndState inc.agreed inc.proto).iss.isSome = true
      simp only [(TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hm hft
        (Nat.lt_of_lt_of_le hiu env.una_le_max)).1, Option.isSome_some]
    have hcov := TcpLayerTopDataArriveQuietResidual.flight_le_outstandingSegments
      (tr := entries inc.log) (u := c.send.una)
      hrec.flight_cover hft ⟨[], (List.append_nil _).symm⟩ hissSome env.snd_una env.snd_nxt le_rfl
      (by have := env.flight_le; omega) env.iss_le_una
    rw [TcpLayerTopDataArriveQuietResidual.outstandingSegments_snoc_received_at_una inc.agreed
      (entries inc.log) x m hack_una]
    exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)
  exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_third env hm hft hestL hiu hact
    hack hnew hnf hnoRto huna hmax hagreed hends (by rw [hcong, emss, pcong, hm3])
    (by rw [hcong]; exact efast) (by rw [hcong, erec, pre.2.1])
    hdupS
    (by rw [hcong, k2, hre3]; exact hround)
    (by rw [hcold]; exact k3) (by rw [hcold]; exact k4) (by rw [hcold]; exact k5)
    (by rw [hcold]; exact k6) hwin hlast hbudget hak hur

#print axioms same_ack_entry_cong_sync

end TcpLayerTopDataGeneralGoSameAckEntry
