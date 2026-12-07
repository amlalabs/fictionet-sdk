import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.NewAckTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Recovery.FinishFastRecoveryTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Scoreboard
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Totals
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Lemmas.Congestion.HyStartOnly

/-! # TcpLayerTopCloseArriveUnaSpec: advance_una_cubic, advance_una_cold and the Karn sample -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## 3. `advance_una_cubic`, `advance_una_cold`, `advance_una_inner` -/

theorem advance_una_cubic_total_spec (c : conn.Conn B E) (ack acked next : U64)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cg : congestion.Congestion) (cb : congestion.Cubic),
      arrive.Conn.advance_una_cubic iR iM eR eM c ack acked next =
        ok { c with incarnation.congestion := cg, incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧ cg.repair = c.congestion.repair ∧ cg.recover = c.congestion.recover ∧
      cg.mss = c.congestion.mss := by
  unfold arrive.Conn.advance_una_cubic
  obtain ⟨o, ho⟩ := smoothed_rtt_total c.incarnation.rtt
  rw [ho, bind_ok]
  have hfinish : ∀ rtt_ms : U64,
      ∃ (cg : congestion.Congestion) (cb : congestion.Cubic),
        (do
          let flight ← congestion.flight ack next
          let i ← conn.Conn.unsent iR iM eR eM c
          let (c1, cb) ← congestion.cubic_new_ack c.incarnation.congestion c.incarnation.cc.cubic acked ack rtt_ms c.now
            ((i = 0#u64) && (flight < c.incarnation.congestion.cwnd))
          ok { c with incarnation.congestion := c1, incarnation.cc := { c.incarnation.cc with cubic := cb } }) =
        ok { c with incarnation.congestion := cg, incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
        CongestionWf cg cb ∧ cg.repair = c.congestion.repair ∧ cg.recover = c.congestion.recover ∧
        cg.mss = c.congestion.mss := by
    intro rtt_ms
    obtain ⟨fl, hfl, _⟩ := seq_sub0_spec next ack
    have hflight : congestion.flight ack next = ok fl := by rw [TcpEffect.Congestion.flight_eq]; exact hfl
    obtain ⟨uns, huns, _⟩ := conn_unsent_spec iR iM eR eM c
    obtain ⟨cg, cb, hcub, hm, hrec, repair, _⟩ :=
      cubic_new_ack_total_spec c.incarnation.congestion c.incarnation.cc.cubic acked ack rtt_ms c.now
        ((uns = 0#u64) && (fl < c.incarnation.congestion.cwnd)) hwf.1
    exact ⟨cg, cb, by simp only [hflight, bind_ok, huns, hcub, uncurry_apply_pair],
      ⟨by rw [hm]; exact hwf.1, by rw [hrec]; exact hwf.2.1, by rw [hrec]; exact hwf.2.2⟩, repair, hrec, hm⟩
  cases o with
  | none =>
    obtain ⟨rtt_ms, hrtt, -⟩ := TcpEffect.rto_ms_exists iR iM eR eM c
    obtain ⟨cg, cb, hok, hwf', repair, recover, mss⟩ := hfinish rtt_ms
    exact ⟨cg, cb, by simp only [hrtt, bind_ok]; exact hok, hwf', repair, recover, mss⟩
  | some r =>
    obtain ⟨cg, cb, hok, hwf', repair, recover, mss⟩ := hfinish r
    exact ⟨cg, cb, by simp only [bind_ok]; exact hok, hwf', repair, recover, mss⟩

private theorem active_karn_after_sample {c : conn.Conn B E} {ack : U64} {active : Bool}
    (on : c.incarnation.agreed.stamps = .On → active = false)
    (off : c.incarnation.agreed.stamps = .Off →
      (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val → active = false) ∧
      (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) → active = c.incarnation.karn.active))
    (kept : active = true) :
    c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off := by
  cases stamps : c.incarnation.agreed.stamps with
  | On => simp [on stamps] at kept
  | Off =>
    have rules := off stamps
    by_cases covered : c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val
    · simp [rules.1 covered] at kept
    · have wasActive := (rules.2 covered).symm.trans kept
      exact ⟨wasActive, Nat.lt_of_not_ge (fun le => covered ⟨wasActive, le⟩), by simp [stamps]⟩

/-- The Karn marker after `sample_from_ack`, both ways: it stays active exactly when it
was active, this ACK does not cover it and Timestamps are off. -/
theorem active_karn_after_sample_iff {c : conn.Conn B E} {ack : U64} {active : Bool}
    (on : c.incarnation.agreed.stamps = .On → active = false)
    (off : c.incarnation.agreed.stamps = .Off →
      (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val → active = false) ∧
      (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) → active = c.incarnation.karn.active)) :
    active = true ↔
      c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off := by
  refine ⟨active_karn_after_sample on off, ?_⟩
  rintro ⟨wasActive, beyond, stamps⟩
  have notCovered : ¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) :=
    fun covered => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le beyond covered.2)
  exact ((off stamps).2 notCovered).trans wasActive

theorem advance_una_cold_total_keep (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (una ack acked : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (huna_eq : c.incarnation.send.una = ack)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (una.val + 1) c.incarnation.send.max.val)
    (huna_le_ack : una.val ≤ ack.val) (hack_le_max : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (rtt' : fictionet_core.rtt.Tcp)
      (minRtt : Option U64) (ka : Bool) (reop : conn.ReopenState) (sc : conn.SendCold) (sk : assemble.Runs E)
      (cb : congestion.Cubic),
      arrive.Conn.advance_una_cold iR iM eR eM c una ack acked stamps ece_block =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.min_rtt_sample := minRtt,
          incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (RttProofs.tcp rtt').Bounded ∧
      TcpLayerSackInv.RunsInv lwE sk (ack.val + 1) c.incarnation.send.max.val ∧
      (lwE.view sk.rows).length = (lwE.view c.sacked.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      reop.from_tw = false ∧
      c.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      reop.saved.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧
      sc.urgent_active = (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false else c.incarnation.send_cold.urgent_active) ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.min_rtt_sample := minRtt,
          incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      (ka = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off) ∧
      AckRttObservation iR iM eR eM c stamps ack rtt' hvalid ∧
      cg.repair = c.congestion.repair ∧ cg.recover = c.congestion.recover ∧
      cg.mss = c.congestion.mss ∧
      assemble.Runs.prune_below eR eM c.sacked ack = ok sk := by
  unfold arrive.Conn.advance_una_cold
  let limited := (c.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8
  let mask := if limited then c.incarnation.cold_mask &&& ~~~conn.COLD_LIMITED
    else c.incarnation.cold_mask
  let cold := if limited then
    { c.incarnation.send_cold with limited_sent := 0#u64, limited_credit := 0#u8 }
    else c.incarnation.send_cold
  let cleared := { c with incarnation.cold_mask := mask, incarnation.send_cold := cold }
  have clearedRun : conn.Conn.clear_limited_transmit iR iM eR eM c = ok cleared := by
    rewrite [conn.Conn.clear_limited_transmit_eq]
    simp only [lift, bind_ok]
    split <;> rename_i h <;>
      simp only [cleared, mask, cold, limited, h, Bool.false_eq_true, ↓reduceIte]
  have coldFrame :
      cold.urgent = c.incarnation.send_cold.urgent ∧
      cold.urgent_active = c.incarnation.send_cold.urgent_active ∧
      cold.rxt = c.incarnation.send_cold.rxt ∧
      cold.path_mss = c.incarnation.send_cold.path_mss ∧
      cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      cold.ep_seg_sent = c.incarnation.send_cold.ep_seg_sent := by
    unfold cold
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have clearedDeferred :
      (mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    unfold mask
    split
    · rw [UScalar.val_and, Nat.and_assoc]
      have separate : (~~~conn.COLD_LIMITED : U8).val &&& conn.COLD_DEFERRED.val =
          conn.COLD_DEFERRED.val := by rewrite [conn.COLD_LIMITED_eq, conn.COLD_DEFERRED_eq]; decide
      rw [separate]
    · rfl
  rw [clearedRun, bind_ok]
  set uact : Bool := if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false else c.incarnation.send_cold.urgent_active
  have huact : (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then ok false else ok c.incarnation.send_cold.urgent_active) =
      ok uact := by dsimp only [uact]; split <;> rfl
  obtain ⟨sk, hsk_ok, hsk_inv, hsk_cap⟩ :=
    runs_prune_below_total lwE c.sacked ack (una.val + 1) c.incarnation.send.max.val hsacked (by omega) hack_le_max
  have hreop : ∃ (tws : Option conn.Incarnation) (ftw : Bool),
      (if c.reopen.from_tw then ok (none, false)
       else ok (c.reopen.saved, c.reopen.from_tw)) = ok (tws, ftw) ∧
      ftw = false ∧ tws.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) := by
    cases hftw : c.reopen.from_tw with
    | false => exact ⟨c.reopen.saved, false, by simp [hftw], rfl, rfl⟩
    | true => exact ⟨none, false, by simp [hftw], rfl, rfl⟩
  obtain ⟨tws, ftw, hreop_ok, hftw_f, htws_act⟩ := hreop
  let c0 : conn.Conn B E := { cleared with
    incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
    reopen := { c.reopen with saved := tws, from_tw := ftw },
    incarnation.send_cold := { cold with urgent_active := uact },
    sacked := sk }
  obtain ⟨rtt', minRtt, ka1, r, hsamp, hbound', on, off, observed⟩ :=
    sample_from_ack_observation_spec iR iM eR eM c0 stamps ack hvalid hbound
  obtain ⟨cgS, hcgS⟩ : ∃ cgS : congestion.Congestion,
      TcpEffect.hyAcked c0.incarnation.congestion ack c0.incarnation.send.max r = cgS := ⟨_, rfl⟩
  rw [hcgS] at hsamp
  have hS : TcpLayerCongestionHyStartOnly.HyStartOnly c.incarnation.congestion cgS := by
    rw [← hcgS]; exact TcpLayerCongestionHyStartOnly.hyAcked _ _ _ r
  have hrecovS : cgS.recovery = c.incarnation.congestion.recovery := by rw [hS]
  have hrepS : cgS.repair = c.congestion.repair := by rw [hS]
  have hrecoverS : cgS.recover = c.congestion.recover := by rw [hS]
  have hmssS : cgS.mss = c.congestion.mss := by rw [hS]
  have hwfS : CongestionWf cgS c.incarnation.cc.cubic :=
    ⟨by rw [hmssS]; exact hwf.1, by rw [hrecoverS]; exact hwf.2.1, by rw [hrecoverS]; exact hwf.2.2⟩
  have sampleKeeps : ka1 = true ↔ c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off :=
    active_karn_after_sample_iff (c := c0) (ack := ack) (fun h => (on h).1)
      (fun h => ⟨fun covered => ((off h).1 covered).1, fun later => ((off h).2 later).1⟩)
  let self1 : conn.Conn B E := { c0 with
    incarnation.rtt := rtt'
    incarnation.min_rtt_sample := minRtt
    incarnation.karn := { c.incarnation.karn with active := ka1 }
    incarnation.congestion := { cgS with recovery := c.incarnation.congestion.recovery } }
  have hs1_sk : TcpLayerSackInv.RunsInv lwE self1.sacked (self1.incarnation.send.una.val + 1) self1.incarnation.send.max.val := by
    simpa [self1, c0, cleared, huna_eq] using hsk_inv
  have hs1_um : self1.incarnation.send.una.val ≤ self1.incarnation.send.max.val := by simpa [self1, c0, cleared, huna_eq] using hack_le_max
  have hs1_ml : self1.incarnation.send.max.val ≤ seq.LIMIT.val := hmax_lim
  set was_fast : Bool := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
  have hrec_m : (match self1.incarnation.congestion.recovery with
      | .None => ok (congestion.Recovery.None, false)
      | .Fast => ok (congestion.Recovery.Fast, true)
      | .Timeout => ok (congestion.Recovery.Timeout, false)) = ok (c.incarnation.congestion.recovery, was_fast) := by
    dsimp only [self1, c0, was_fast]; cases c.incarnation.congestion.recovery <;> rfl
  have hep : ∃ ep_s : U64,
      (if was_fast then arrive.Conn.ep_round_ack iR iM eR eM self1 ack else ok self1) =
        ok { self1 with incarnation.send_cold.ep_seg_sent := ep_s } := by
    cases was_fast with
    | false => exact ⟨self1.incarnation.send_cold.ep_seg_sent, rfl⟩
    | true => exact ep_round_ack_total iR iM eR eM self1 ack
  obtain ⟨ep_s, hep_m⟩ := hep
  have hmid : ∃ (rs2 : conn.Resend) (cg2 : congestion.Congestion) (ka2 : Bool)
      (sc2 : conn.SendCold) (cb2 : congestion.Cubic),
      (if ece_block then
        if was_fast then
          if ack > self1.incarnation.congestion.recover then do
            let i ← seq.max64 self1.incarnation.congestion.cwnd self1.incarnation.congestion.mss
            let capped ← seq.min64 i self1.incarnation.congestion.ssthresh
            ok { self1 with
              incarnation.resend := conn.Resend.No,
              incarnation.congestion := { self1.incarnation.congestion with
                cwnd := capped, ssthresh := capped, duplicate_acks := 0#u64,
                recovery := congestion.Recovery.None, round_end := self1.incarnation.send.max },
              incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s },
              incarnation.cc := { self1.incarnation.cc with cubic := { self1.incarnation.cc.cubic with epoch_active := false } } }
          else do
            let advanced ← congestion.recovery_ack
              { self1.incarnation.congestion with duplicate_acks := 0#u64 } acked ack
            let window ← seq.min64 self1.incarnation.congestion.cwnd advanced.cwnd
            arrive.Conn.recovery_acked iR iM eR eM
              { self1 with
                incarnation.congestion := { self1.incarnation.congestion with cwnd := window, duplicate_acks := 0#u64 },
                incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
        else
          ok { self1 with
            incarnation.congestion := { self1.incarnation.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
            incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
       else do
        let self3 ← match self1.settings.algorithm with
          | congestion.Algorithm.Reno => do
              let cg ← congestion.new_ack { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
                acked una ack self1.incarnation.send.max
              ok { self1 with incarnation.congestion := cg, incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
          | congestion.Algorithm.Cubic =>
              arrive.Conn.advance_una_cubic iR iM eR eM
                { self1 with
                  incarnation.congestion := { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery },
                  incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
                ack acked self1.incarnation.send.max
        if was_fast then arrive.Conn.recovery_acked iR iM eR eM self3 else ok self3) =
      ok { self1 with
        incarnation.resend := rs2, incarnation.congestion := cg2, incarnation.karn := { self1.incarnation.karn with active := ka2 },
        incarnation.send_cold := sc2, incarnation.cc := { self1.incarnation.cc with cubic := cb2 } } ∧
      CongestionWf cg2 cb2 ∧
      sc2.urgent = cold.urgent ∧ sc2.urgent_active = uact ∧
      sc2.rxt = cold.rxt ∧ sc2.path_mss = cold.path_mss ∧
      sc2.ts_bytes_at = cold.ts_bytes_at ∧ sc2.ts_bytes = cold.ts_bytes ∧
      sc2.ts_offset = cold.ts_offset ∧
      ka2 = ka1 ∧ cg2.repair = c.congestion.repair ∧ cg2.recover = c.congestion.recover ∧
      cg2.mss = c.congestion.mss := by
    cases hece : ece_block with
    | true =>
      simp only [↓reduceIte]
      cases hwf_b : was_fast with
      | false =>
        exact ⟨self1.incarnation.resend, { self1.incarnation.congestion with duplicate_acks := 0#u64, recovery := .None },
          ka1, { self1.incarnation.send_cold with ep_seg_sent := ep_s }, c.incarnation.cc.cubic,
          by simp only [Bool.false_eq_true, ↓reduceIte]; rfl, hwfS, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrepS, hrecoverS, hmssS⟩
      | true =>
        simp only [↓reduceIte]
        by_cases hgt : ack > self1.incarnation.congestion.recover
        · obtain ⟨cap0, hcap0, _⟩ := TcpEffect.max64_exists self1.incarnation.congestion.cwnd self1.incarnation.congestion.mss
          obtain ⟨cap, hcap, _⟩ := TcpEffect.min64_exists cap0 self1.incarnation.congestion.ssthresh
          refine ⟨conn.Resend.No, { self1.incarnation.congestion with
              cwnd := cap, ssthresh := cap, duplicate_acks := 0#u64,
              recovery := .None, round_end := self1.incarnation.send.max },
            ka1, { self1.incarnation.send_cold with ep_seg_sent := ep_s }, { c.incarnation.cc.cubic with epoch_active := false },
            ?_, hwfS, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrepS, hrecoverS, hmssS⟩
          simp only [hgt, ↓reduceIte, hcap0, hcap, bind_ok]; rfl
        · obtain ⟨advanced, advancedRun, _, _, _⟩ :=
            TcpLayerTopCloseArriveCcSpec.recovery_ack_total_spec
              { self1.incarnation.congestion with duplicate_acks := 0#u64 } acked ack
          obtain ⟨window, windowRun, _⟩ :=
            TcpEffect.min64_exists self1.incarnation.congestion.cwnd advanced.cwnd
          let c_in : conn.Conn B E := { self1 with
            incarnation.congestion := { self1.incarnation.congestion with cwnd := window, duplicate_acks := 0#u64 },
            incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
          obtain ⟨rs2, cw2, ka2, sc2, hra, h1, h2, h3, h4, h5, h6, h7, hactive⟩ :=
            recovery_acked_total_keep iR iM eR eM lwE c_in hs1_sk hs1_um hs1_ml hwfS
          refine ⟨rs2, { c_in.incarnation.congestion with cwnd := cw2 }, ka2, sc2, c.incarnation.cc.cubic, ?_,
            hwfS, h1, h2, h3, h4, h5, h6, h7, hactive, hrepS, hrecoverS, hmssS⟩
          simp only [hgt, ↓reduceIte, advancedRun, bind_ok, windowRun]
          change arrive.Conn.recovery_acked iR iM eR eM c_in = _
          rw [hra]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hself3 : ∃ (cg3 : congestion.Congestion) (cb3 : congestion.Cubic),
          (match self1.settings.algorithm with
           | congestion.Algorithm.Reno => do
               let cg ← congestion.new_ack { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
                 acked una ack self1.incarnation.send.max
               ok { self1 with incarnation.congestion := cg, incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
           | congestion.Algorithm.Cubic =>
               arrive.Conn.advance_una_cubic iR iM eR eM
                 { self1 with
                   incarnation.congestion := { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery },
                   incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
                 ack acked self1.incarnation.send.max) =
          ok { self1 with
            incarnation.congestion := cg3,
            incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s },
            incarnation.cc := { self1.incarnation.cc with cubic := cb3 } } ∧ CongestionWf cg3 cb3 ∧
            cg3.repair = c.congestion.repair ∧ cg3.recover = c.congestion.recover ∧
            cg3.mss = c.congestion.mss := by
        cases halg : c.settings.algorithm with
        | Reno =>
          obtain ⟨cg3, hcg3, hm3, hrec3, repair, _⟩ :=
            new_ack_total_spec { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery } acked una ack self1.incarnation.send.max
          refine ⟨cg3, c.incarnation.cc.cubic, ?_,
            ⟨by rw [hm3]; exact hwfS.1, by rw [hrec3]; exact hwfS.2.1, by rw [hrec3]; exact hwfS.2.2⟩,
            repair.trans hrepS, hrec3.trans hrecoverS, hm3.trans hmssS⟩
          simp only [hcg3, bind_ok]; rfl
        | Cubic =>
          let c_in : conn.Conn B E := { self1 with
            incarnation.congestion := { self1.incarnation.congestion with recovery := c.incarnation.congestion.recovery },
            incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s } }
          obtain ⟨cg3, cb3, hcub, hwf3, repair, recover, mss⟩ := advance_una_cubic_total_spec iR iM eR eM c_in ack acked self1.incarnation.send.max hwfS
          refine ⟨cg3, cb3, ?_, hwf3, repair.trans hrepS, recover.trans hrecoverS, mss.trans hmssS⟩
          change arrive.Conn.advance_una_cubic iR iM eR eM c_in ack acked self1.incarnation.send.max = _
          rw [hcub]
      obtain ⟨cg3, cb3, hs3_ok, hwf3, repair, recover, mss3⟩ := hself3
      rw [hs3_ok, bind_ok]
      cases hwf_b : was_fast with
      | false =>
        exact ⟨self1.incarnation.resend, cg3, ka1, { self1.incarnation.send_cold with ep_seg_sent := ep_s }, cb3,
          by simp only [Bool.false_eq_true, ↓reduceIte]; rfl, hwf3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, repair, recover, mss3⟩
      | true =>
        let s3 : conn.Conn B E := { self1 with
          incarnation.congestion := cg3, incarnation.send_cold := { self1.incarnation.send_cold with ep_seg_sent := ep_s },
          incarnation.cc := { self1.incarnation.cc with cubic := cb3 } }
        obtain ⟨rs2, cw2, ka2, sc2, hra, h1, h2, h3, h4, h5, h6, h7, hactive⟩ :=
          recovery_acked_total_keep iR iM eR eM lwE s3 hs1_sk hs1_um hs1_ml hwf3
        refine ⟨rs2, { cg3 with cwnd := cw2 }, ka2, sc2, cb3, ?_,
          hwf3, h1, h2, h3, h4, h5, h6, h7, hactive, repair, recover, mss3⟩
        simp only [↓reduceIte]
        change arrive.Conn.recovery_acked iR iM eR eM s3 = _
        rw [hra]
  obtain ⟨rs2, cg2, ka2, sc2, cb2, hmid_ok, hwf2, hu2, hua2, hrxt2, hpm2, htba2, htb2, hto2, recoveryKeeps, repairMid, recoverMid, mssMid⟩ := hmid
  let self2 : conn.Conn B E := { self1 with
    incarnation.resend := rs2, incarnation.congestion := cg2, incarnation.karn := { self1.incarnation.karn with active := ka2 },
    incarnation.send_cold := sc2, incarnation.cc := { self1.incarnation.cc with cubic := cb2 } }
  have htail : ∃ (cg3 : congestion.Congestion) (sc3 : conn.SendCold),
      (if was_fast && (ack > self1.incarnation.congestion.recover) then
        arrive.Conn.finish_fast_recovery iR iM eR eM self2 ack
       else do
        let window ← if ((¬ was_fast) && (self2.incarnation.send_cold.prev_loss_end != 0#u64)) &&
            ((ack >= self2.incarnation.send_cold.prev_loss_end) || (ack >= self2.incarnation.send.max))
          then ok 0#u64 else ok self2.incarnation.send_cold.prev_loss_end
        ok { self2 with incarnation.send_cold.prev_loss_end := window }) =
      ok { self2 with incarnation.congestion := cg3, incarnation.send_cold := sc3 } ∧
      CongestionWf cg3 cb2 ∧
      sc3.urgent = sc2.urgent ∧ sc3.urgent_active = sc2.urgent_active ∧
      sc3.rxt = sc2.rxt ∧ sc3.path_mss = sc2.path_mss ∧
      sc3.ts_bytes_at = sc2.ts_bytes_at ∧ sc3.ts_bytes = sc2.ts_bytes ∧
      sc3.ts_offset = sc2.ts_offset ∧ cg3.repair = cg2.repair ∧ cg3.recover = cg2.recover ∧
      cg3.mss = cg2.mss := by
    split
    · obtain ⟨window, run⟩ := finish_fast_recovery_total iR iM eR eM self2 ack
      exact ⟨{ cg2 with round_end := self2.incarnation.send.max },
        { sc2 with
          prev_loss_start := ack, prev_loss_end := window, sack_resent := 0#u64,
          ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 },
        run, hwf2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · refine ⟨cg2, { sc2 with prev_loss_end := 0#u64 }, ?_, hwf2,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        change Std.bind (ok (0#u64)) (fun window =>
          ok { self2 with incarnation.send_cold.prev_loss_end := window }) = _
        rw [bind_ok]
      · refine ⟨cg2, sc2, ?_, hwf2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        change Std.bind (ok self2.incarnation.send_cold.prev_loss_end) (fun window =>
          ok { self2 with incarnation.send_cold.prev_loss_end := window }) = _
        rw [bind_ok]
  obtain ⟨cg3, sc3, htail_ok, hwf3, hu3, hua3, hrxt3, hpm3, htba3, htb3, hto3, repairTail, recoverTail, mssTail⟩ := htail
  let c_pre : conn.Conn B E := { self2 with
    incarnation.congestion := cg3, incarnation.send_cold := sc3 }
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c_pre
  have observation : AckRttObservation iR iM eR eM c stamps ack rtt' hvalid := by
    intro tv run
    have replay : conn.Conn.tx_tsval iR iM eR eM c0 = ok tv := by
      rewrite [conn.Conn.tx_tsval_eq] at run ⊢
      dsimp only [c0, cleared]
      rw [coldFrame.2.2.2.2.2.2.1]
      exact run
    simpa only [ackRttSample, c0, cleared] using observed tv replay
  refine ⟨cm, rs2, cg3, rtt', minRtt, ka2, { c.reopen with saved := tws, from_tw := ftw }, sc3, sk, cb2,
    ?_, hwf3, hbound', hsk_inv, hsk_cap, hdef.trans clearedDeferred, hftw_f, rfl, htws_act,
    hu3.trans (hu2.trans coldFrame.1), hua3.trans hua2,
    hrxt3.trans (hrxt2.trans coldFrame.2.2.1), hpm3.trans (hpm2.trans coldFrame.2.2.2.1),
    htba3.trans (htba2.trans coldFrame.2.2.2.2.1), htb3.trans (htb2.trans coldFrame.2.2.2.2.2.1),
    hto3.trans (hto2.trans coldFrame.2.2.2.2.2.2.1), hsound, (by rw [recoveryKeeps]; exact sampleKeeps),
    observation, repairTail.trans repairMid, recoverTail.trans recoverMid, mssTail.trans mssMid, hsk_ok⟩
  have urgentRun :
      (if cold.urgent_active && (ack >= cold.urgent) then ok false else ok cold.urgent_active) =
        ok uact := by simpa only [coldFrame.1, coldFrame.2.1] using huact
  dsimp only [cleared]
  simp only [urgentRun, bind_ok, hsk_ok, hreop_ok, uncurry_apply_pair]
  change Std.bind (arrive.Conn.sample_from_ack iR iM eR eM c0 stamps ack) _ = _
  rw [hsamp, bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.congestion.recovery, was_fast))).trans ?_
  · dsimp only [was_fast]; rw [hrecovS]; cases c.incarnation.congestion.recovery <;> rfl
  simp only [bind_ok, uncurry_apply_pair]
  rw [hep_m, bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self2)).trans ?_
  · exact hmid_ok
  rw [bind_ok]
  rw [htail_ok, bind_ok]
  change conn.Conn.refresh_cold_mask iR iM eR eM c_pre = _
  exact hcm

theorem advance_una_cold_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (una ack acked : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (huna_eq : c.incarnation.send.una = ack)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (una.val + 1) c.incarnation.send.max.val)
    (huna_le_ack : una.val ≤ ack.val) (hack_le_max : ack.val ≤ c.incarnation.send.max.val)
    (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (rtt' : fictionet_core.rtt.Tcp)
      (minRtt : Option U64) (ka : Bool) (reop : conn.ReopenState) (sc : conn.SendCold) (sk : assemble.Runs E)
      (cb : congestion.Cubic),
      arrive.Conn.advance_una_cold iR iM eR eM c una ack acked stamps ece_block =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.min_rtt_sample := minRtt,
          incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (RttProofs.tcp rtt').Bounded ∧
      TcpLayerSackInv.RunsInv lwE sk (ack.val + 1) c.incarnation.send.max.val ∧
      (lwE.view sk.rows).length = (lwE.view c.sacked.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      reop.from_tw = false ∧
      c.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
      reop.saved.isSome = (if c.reopen.from_tw then false else c.reopen.saved.isSome) ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧
      sc.urgent_active = (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false else c.incarnation.send_cold.urgent_active) ∧
      sc.rxt = c.incarnation.send_cold.rxt ∧ sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg, incarnation.rtt := rtt',
          incarnation.min_rtt_sample := minRtt,
          incarnation.retrans := { c.incarnation.retrans with r1_advised := false, retransmissions := 0#u8 },
          incarnation.karn := { c.incarnation.karn with active := ka },
          reopen := reop, incarnation.send_cold := sc, sacked := sk,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      (ka = true → c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val ∧ c.incarnation.agreed.stamps = .Off) ∧
      AckRttObservation iR iM eR eM c stamps ack rtt' hvalid ∧
      assemble.Runs.prune_below eR eM c.sacked ack = ok sk := by
  obtain ⟨cm, rs, cg, rtt', minRtt, ka, reop, sc, sk, cb, run, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, kept, observed, -, -, -, pruned⟩ :=
    advance_una_cold_total_keep iR iM eR eM lwE c una ack acked stamps ece_block huna_eq hsacked
      huna_le_ack hack_le_max hmax_lim hwf hvalid hbound
  exact ⟨cm, rs, cg, rtt', minRtt, ka, reop, sc, sk, cb, run, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, kept.mp, observed, pruned⟩

end ConnUna

end TcpLayerTopCloseArriveUnaSpec
