import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Conn.Constants

/-! # Phase 1 per-function `*_spec` lemmas for `SYN-SENT` arrival and `reset`

Invariant-independent Aeneas `*_spec` lemmas (named projections only) for:
* `sample_spec`, `sample_karn_spec`, `sample_from_ack_spec`
* `rto_ms_spec`, `set_retransmit_spec`, `syn_acked_spec`
* `note_urgent_spec`
* `close_row_spec`, `reset_non_syn_recv_spec`
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeConnSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentSpecs

private theorem cold_mask_val_and_eq {m1 m2 : U8}
    (h : (m1 &&& conn.COLD_DEFERRED) = (m2 &&& conn.COLD_DEFERRED)) :
    (m1.val &&& conn.COLD_DEFERRED.val) = (m2.val &&& conn.COLD_DEFERRED.val) := by
  have hv := congrArg UScalar.val h
  simpa [UScalar.val_and] using hv

private theorem or_iw_and_deferred (x : U8) :
    ((x ||| conn.COLD_IW) &&& conn.COLD_DEFERRED) = (x &&& conn.COLD_DEFERRED) := by
  apply UScalar.eq_of_val_eq
  have h8 : conn.COLD_IW.val = 8 := conn.COLD_IW_val
  have h4 : conn.COLD_DEFERRED.val = 4 := conn.COLD_DEFERRED_val
  simp only [UScalar.val_and, UScalar.val_or, h8, h4]
  rw [Nat.and_or_distrib_right, show (8 : Nat) &&& 4 = 0 by decide, Nat.or_zero]

private theorem sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

/-! ## RTT sampling helpers (`tx_tsval`, `sample`, `sample_karn`, `sample_from_ack`) -/

theorem tx_tsval_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ tv : U32, conn.Conn.tx_tsval bR bM eR eM c = ok tv := by
  unfold conn.Conn.tx_tsval seq.wire
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem sample_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (echo : U32)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64),
      arrive.Conn.sample bR bM eR eM c echo =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m } ∧
      (RttProofs.tcp rtt').Bounded := by
  obtain ⟨rtt, m, run, bounded, _⟩ :=
    TcpLayerTopCloseArriveAckSpec.sample_total_spec bR bM eR eM c echo hvalid hbnd
  exact ⟨rtt, m, run, bounded⟩

theorem sample_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64),
      arrive.Conn.sample_karn bR bM eR eM c =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } } ∧
      (RttProofs.tcp rtt').Bounded := by
  obtain ⟨rtt, m, run, bounded, _⟩ :=
    TcpLayerTopCloseArriveAckSpec.sample_karn_total_spec bR bM eR eM c hvalid hbnd
  exact ⟨rtt, m, run, bounded⟩

theorem sample_from_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (karn' : conn.KarnRtt),
      arrive.Conn.sample_from_ack bR bM eR eM c stamps ack =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := karn' } ∧
      (RttProofs.tcp rtt').Bounded := by
  obtain ⟨rtt, m, active, run, bounded, _⟩ :=
    TcpLayerTopCloseArriveAckSpec.sample_from_ack_total_spec bR bM eR eM c stamps ack hvalid hbnd
  exact ⟨rtt, m, { c.incarnation.karn with active := active }, run, bounded⟩

/-! ## `rto_ms`, `set_retransmit`, and `syn_acked` -/

theorem rto_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ rto : U64,
      conn.Conn.rto_ms bR bM eR eM c = ok rto ∧
      rto.val = min (RttProofs.tcp c.rtt).rto seq.FAR.val := by
  unfold conn.Conn.rto_ms
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (RttProofs.tcp_rto_spec c.rtt)
  rw [hr, bind_ok]
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]
    have : seq.FAR.val < 2 ^ UScalarTy.U128.numBits := by scalar_tac
    exact Nat.mod_eq_of_lt this
  by_cases hgt : r > UScalar.cast .U128 seq.FAR
  · simp only [hgt, ↓reduceIte]
    refine ⟨seq.FAR, rfl, ?_⟩
    have : r.val > seq.FAR.val := by
      have : r.val > (UScalar.cast .U128 seq.FAR).val := by scalar_tac
      omega
    omega
  · simp only [hgt, ↓reduceIte]
    refine ⟨UScalar.cast .U64 r, rfl, ?_⟩
    have hle : r.val ≤ seq.FAR.val := by
      have : r.val ≤ (UScalar.cast .U128 seq.FAR).val := by scalar_tac
      omega
    have hlt64 : r.val < 2 ^ UScalarTy.U64.numBits := by
      have : seq.FAR.val < 2 ^ UScalarTy.U64.numBits := by scalar_tac
      omega
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt64]
    omega

theorem set_retransmit_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at' : U64) :
    ∃ w : U64,
      conn.Conn.set_retransmit bR bM eR eM c at' =
        ok { c with incarnation.timers := { c.timers with retransmit := at', wake := w } } ∧
      w.val =
        min at'.val (min c.timers.persist.val
          (min c.timers.time_wait.val (min c.timers.ack.val c.timers.idle.val))) := by
  unfold conn.Conn.set_retransmit
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { c.timers with retransmit := at' }
  rw [hw, bind_ok]
  exact ⟨w, rfl, hwv⟩

theorem syn_acked_initial_count_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ c' : conn.Conn B E,
      (arrive.Conn.syn_acked bR bM eR eM c seg = ok c' ∧
      c'.state = c.state ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.opened = c.opened ∧
      c'.reopen = c.reopen ∧
      c'.send = c.send ∧
      c'.recv = c.recv ∧
      c'.agreed = c.agreed ∧
      c'.congestion = c.congestion ∧
      c'.rtt_config = c.rtt_config ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      c'.sacked = c.sacked ∧
      c'.isn = c.isn ∧
      c'.reset = c.reset ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.ack_owed = c.ack_owed ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.tx_base_sum = c.tx_base_sum ∧
      c'.tx_max_len = c.tx_max_len ∧
      c'.reports = c.reports ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.ack = c.timers.ack ∧
      (c.send.una.val ≥ c.send.max.val → c'.timers.retransmit = seq.FAR) ∧
      (c.send.una.val < c.send.max.val →
        c'.timers.retransmit.val = min (c.now.val + min (RttProofs.tcp c'.rtt).rto seq.FAR.val) U64.max) ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val)))) ∧
      (c'.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val ∧
      c'.send_cold.iw_sent = c.send_cold.iw_sent ∧
      ∃ (dataRtt : fictionet_core.rtt.Tcp) (sampledKarn : conn.KarnRtt),
        fictionet_core.rtt.Tcp.begin_data c.rtt = ok dataRtt ∧
        RttProofs.tcp dataRtt = RttSpec.FiniteTcp.beginData (RttProofs.tcp c.rtt) ∧
        (RttProofs.tcp dataRtt).estimate = (RttProofs.tcp c.rtt).estimate ∧
        (RttProofs.tcp dataRtt).Bounded ∧
        arrive.Conn.sample_from_ack bR bM eR eM { c with incarnation.rtt := dataRtt } seg.stamps c.send.una =
          ok { c with
            incarnation.rtt := c'.rtt
            incarnation.min_rtt_sample := c'.incarnation.min_rtt_sample
            incarnation.karn := sampledKarn } := by
  unfold arrive.Conn.syn_acked
  obtain ⟨rtt1, hbd, hbdv⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec c.rtt)
  rw [hbd, bind_ok]
  have hrb1 : (RttProofs.tcp rtt1).Bounded := by
    rw [hbdv]
    exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp c.rtt) hbnd
  obtain ⟨rtt2, minRtt, karn2, hs1, hrb2⟩ := sample_from_ack_spec bR bM eR eM { c with incarnation.rtt := rtt1 } seg.stamps c.send.una hvalid hrb1
  rw [hs1, bind_ok]
  rw [show ∀ x : U8, lift x = ok x from fun _ => rfl, bind_ok]
  let pre : conn.Conn B E :=
    { c with
      incarnation.rtt := rtt2
      incarnation.min_rtt_sample := minRtt
      incarnation.karn := karn2
      incarnation.cold_mask := c.cold_mask ||| conn.COLD_IW
      incarnation.retrans := { c.retrans with probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false } }
  obtain ⟨m, hm, hcd_m, hiw_m⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_stored_bits bR bM eR eM pre
  have iwSet : (m.val &&& conn.COLD_IW.val) = conn.COLD_IW.val := by
    rw [hiw_m]
    change (c.cold_mask ||| conn.COLD_IW).val &&& conn.COLD_IW.val = conn.COLD_IW.val
    rw [UScalar.val_or]
    apply Nat.eq_of_testBit_eq
    intro bit
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases conn.COLD_IW.val.testBit bit <;> simp
  dsimp only [pre] at hm
  rw [hm, bind_ok]
  let c1 : conn.Conn B E := { pre with incarnation.cold_mask := m }
  have hstep2 : ∃ c2 : conn.Conn B E,
      (if c1.send.una >= c1.send.max then
        conn.Conn.set_retransmit bR bM eR eM c1 seq.FAR
      else do
        let i ← conn.Conn.rto_ms bR bM eR eM
          { c1 with incarnation.retrans := { c1.retrans with una_since := c1.now, retry_since := c1.now } }
        let at' ← lift (core.num.U64.saturating_add c1.now i)
        conn.Conn.set_retransmit bR bM eR eM
          { c1 with incarnation.retrans := { c1.retrans with una_since := c1.now, retry_since := c1.now } } at')
      = ok c2 ∧
      c2.state = c.state ∧ c2.generation = c.generation ∧ c2.ends = c.ends ∧ c2.bound = c.bound ∧
      c2.opened = c.opened ∧ c2.reopen = c.reopen ∧ c2.send = c.send ∧ c2.recv = c.recv ∧
      c2.agreed = c.agreed ∧ c2.congestion = c.congestion ∧ c2.rtt_config = c.rtt_config ∧
      c2.rtt = rtt2 ∧ c2.sacked = c.sacked ∧ c2.isn = c.isn ∧ c2.reset = c.reset ∧
      c2.now = c.now ∧ c2.owes = c.owes ∧ c2.ack_owed = c.ack_owed ∧
      (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c2.tx_base_sum = c.tx_base_sum ∧ c2.tx_max_len = c.tx_max_len ∧ c2.reports = c.reports ∧
      c2.timers.persist = c.timers.persist ∧ c2.timers.time_wait = c.timers.time_wait ∧
      c2.timers.ack = c.timers.ack ∧
      (c.send.una.val ≥ c.send.max.val → c2.timers.retransmit = seq.FAR) ∧
      (c.send.una.val < c.send.max.val →
        c2.timers.retransmit.val = min (c.now.val + min (RttProofs.tcp rtt2).rto seq.FAR.val) U64.max) ∧
      c2.timers.wake.val =
        min c2.timers.retransmit.val (min c2.timers.persist.val
          (min c2.timers.time_wait.val (min c2.timers.ack.val c2.timers.idle.val))) ∧
      (c2.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val ∧
      c2.send_cold.iw_sent = c.send_cold.iw_sent ∧
      c2.incarnation.min_rtt_sample = minRtt := by
    by_cases hge : c1.send.una >= c1.send.max
    · simp only [hge, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := set_retransmit_spec bR bM eR eM c1 seq.FAR
      rw [hw]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, hcd_m.trans (cold_mask_val_and_eq (or_iw_and_deferred c.cold_mask)), rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
        fun hlt => by
          change c.send.max.val ≤ c.send.una.val at hge
          exact (Nat.not_le_of_gt hlt hge).elim, hwv, iwSet, rfl, rfl⟩
    · simp only [hge, ↓reduceIte]
      obtain ⟨rto, hrto, hrtov⟩ := rto_ms_spec bR bM eR eM
        { c1 with incarnation.retrans := { c1.retrans with una_since := c1.now, retry_since := c1.now } }
      rw [hrto, bind_ok]
      simp only [lift, bind_ok]
      let at' := core.num.U64.saturating_add c1.now rto
      have hatv : at'.val = min (c.now.val + rto.val) U64.max := sat_add_val c.now rto
      obtain ⟨w, hw, hwv⟩ := set_retransmit_spec bR bM eR eM
        { c1 with incarnation.retrans := { c1.retrans with una_since := c1.now, retry_since := c1.now } } at'
      rw [hw]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, hcd_m.trans (cold_mask_val_and_eq (or_iw_and_deferred c.cold_mask)), rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => by
          change ¬ c.send.max.val ≤ c.send.una.val at hge
          exact (hge h).elim, fun _ => by rw [hatv, hrtov], hwv, iwSet, rfl, rfl⟩
  obtain ⟨c2, hc2, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
    h2_rc, h2_rtt, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm, h2_txb, h2_txm,
    h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge, h2_rlt, h2_tw, h2_iw, h2_count, h2_min⟩ := hstep2
  rw [hc2, bind_ok]
  simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn]
  cases c2.incarnation.idle with
  | Off =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c2, ⟨rfl, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
      h2_rc, by rw [h2_rtt]; exact hrb2, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm,
      h2_txb, h2_txm, h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge, by rw [h2_rtt]; exact h2_rlt, h2_tw⟩, h2_iw, h2_count, rtt1, karn2, rfl, hbdv, ?_, hrb1, ?_⟩
    · rw [hbdv]; rfl
    · rw [h2_rtt, h2_min]; exact hs1
  | On =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨ka, ut, idle1, w, harm, -, htw, -, -, -⟩ := arm_idle_spec bR bM eR eM c2
    rw [harm]
    refine ⟨_, ⟨rfl, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
      h2_rc, by rw [h2_rtt]; exact hrb2, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm,
      h2_txb, h2_txm, h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge,
      fun h => by rw [h2_rtt]; exact h2_rlt h, htw⟩, h2_iw, h2_count, rtt1, karn2, rfl, hbdv, ?_, hrb1, ?_⟩
    · rw [hbdv]; rfl
    · change arrive.Conn.sample_from_ack bR bM eR eM { c with incarnation.rtt := rtt1 } seg.stamps c.send.una =
        ok { c with
          incarnation.rtt := c2.rtt
          incarnation.min_rtt_sample := c2.incarnation.min_rtt_sample
          incarnation.karn := karn2 }
      rw [h2_rtt, h2_min]
      exact hs1

theorem syn_acked_with_estimator_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ c' : conn.Conn B E,
      (arrive.Conn.syn_acked bR bM eR eM c seg = ok c' ∧
      c'.state = c.state ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.opened = c.opened ∧
      c'.reopen = c.reopen ∧
      c'.send = c.send ∧
      c'.recv = c.recv ∧
      c'.agreed = c.agreed ∧
      c'.congestion = c.congestion ∧
      c'.rtt_config = c.rtt_config ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      c'.sacked = c.sacked ∧
      c'.isn = c.isn ∧
      c'.reset = c.reset ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.ack_owed = c.ack_owed ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.tx_base_sum = c.tx_base_sum ∧
      c'.tx_max_len = c.tx_max_len ∧
      c'.reports = c.reports ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.ack = c.timers.ack ∧
      (c.send.una.val ≥ c.send.max.val → c'.timers.retransmit = seq.FAR) ∧
      (c.send.una.val < c.send.max.val →
        c'.timers.retransmit.val = min (c.now.val + min (RttProofs.tcp c'.rtt).rto seq.FAR.val) U64.max) ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val)))) ∧
      ∃ (dataRtt : fictionet_core.rtt.Tcp) (sampledKarn : conn.KarnRtt),
        fictionet_core.rtt.Tcp.begin_data c.rtt = ok dataRtt ∧
        RttProofs.tcp dataRtt = RttSpec.FiniteTcp.beginData (RttProofs.tcp c.rtt) ∧
        (RttProofs.tcp dataRtt).estimate = (RttProofs.tcp c.rtt).estimate ∧
        (RttProofs.tcp dataRtt).Bounded ∧
        arrive.Conn.sample_from_ack bR bM eR eM { c with incarnation.rtt := dataRtt } seg.stamps c.send.una =
          ok { c with
            incarnation.rtt := c'.rtt
            incarnation.min_rtt_sample := c'.incarnation.min_rtt_sample
            incarnation.karn := sampledKarn } := by
  obtain ⟨row, facts, _, _, estimator⟩ :=
    syn_acked_initial_count_spec bR bM eR eM c seg hvalid hbnd
  exact ⟨row, facts, estimator⟩

#print axioms syn_acked_initial_count_spec

theorem syn_acked_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.syn_acked bR bM eR eM c seg = ok c' ∧
      c'.state = c.state ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.opened = c.opened ∧
      c'.reopen = c.reopen ∧
      c'.send = c.send ∧
      c'.recv = c.recv ∧
      c'.agreed = c.agreed ∧
      c'.congestion = c.congestion ∧
      c'.rtt_config = c.rtt_config ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      c'.sacked = c.sacked ∧
      c'.isn = c.isn ∧
      c'.reset = c.reset ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.ack_owed = c.ack_owed ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.tx_base_sum = c.tx_base_sum ∧
      c'.tx_max_len = c.tx_max_len ∧
      c'.reports = c.reports ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.ack = c.timers.ack ∧
      (c.send.una.val ≥ c.send.max.val → c'.timers.retransmit = seq.FAR) ∧
      (c.send.una.val < c.send.max.val →
        c'.timers.retransmit.val = min (c.now.val + min (RttProofs.tcp c'.rtt).rto seq.FAR.val) U64.max) ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) := by
  obtain ⟨row, facts, _⟩ := syn_acked_with_estimator_spec bR bM eR eM c seg hvalid hbnd
  exact ⟨row, facts⟩

#print axioms syn_acked_with_estimator_spec

abbrev close_row_spec := @TcpLayerTopTimersTickRow.close_row_spec
abbrev listen_again_spec := @TcpLayerTopTimersTickRto.listen_again_spec
abbrev restore_time_wait_spec := @TcpLayerTopTimersTickRto.restore_time_wait_spec
abbrev time_wait_due_spec := @TcpLayerTopTimersTickRow.time_wait_due_spec

private theorem has_ok (flags bit : U8) :
    ∃ b : Bool, arrive.has flags bit = ok b ∧
      (b = true ↔ (flags &&& bit) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& bit) = 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [bne_iff_ne, ne_eq]
  · simp only [bne_eq_false_iff_eq]

variable {M Bf Rn Rw Ow : Type}

/-- Total specification of `Tcp.row_would_owe_reset` (post-tick pure state check,
with `SynReceived` checking the RFC 5961 / H1 `[una - max_window, una]` duplicate-ACK range). -/
theorem row_would_owe_reset_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (at' : Usize) (seg : arrive.Seg)
    (huna : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at' = ok (some row) →
      row.send.una.val < 2 ^ 62)
    (hrow : ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at' = ok o) :
    ∃ b : Bool, Tcp.row_would_owe_reset mem s at' seg = ok b ∧
      (∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at' = ok (some row) →
        b = true →
        (seg.flags &&& arrive.RST) = 0#u8 ∧
        (row.incarnation.state = .Closed ∨
         (row.incarnation.state = .Listen ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8) ∨
         (row.incarnation.state = .SynSent ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8) ∨
         (row.incarnation.state = .SynReceived ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8))) ∧
      (∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at' = ok (some row) →
        b = false →
        (seg.flags &&& arrive.RST) ≠ 0#u8 ∨
        (row.incarnation.state ≠ .Closed ∧
         (row.incarnation.state = .Listen → (seg.flags &&& arrive.ACK) = 0#u8) ∧
         (row.incarnation.state = .SynSent → (seg.flags &&& arrive.ACK) ≠ 0#u8 →
           ∃ ack, seq.lift_seq row.send.una seg.ack = ok ack ∧
             ¬ (ack.val ≤ row.send.iss.val ∨ row.send.max.val < ack.val)) ∧
         (row.incarnation.state = .SynReceived → (seg.flags &&& arrive.ACK) ≠ 0#u8 →
           ∃ ack, seq.lift_seq row.send.una seg.ack = ok ack ∧
             ¬ (row.send.una.val - row.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.send.una.val)))) := by
  unfold Tcp.row_would_owe_reset
  obtain ⟨o, ho⟩ := hrow
  rw [ho, bind_ok]
  cases o with
  | none =>
    exact ⟨false, rfl,
      fun _ h => absurd (TcpLayerScoreboard.ok_inj h) (by simp),
      fun _ h => absurd (TcpLayerScoreboard.ok_inj h) (by simp)⟩
  | some row =>
    dsimp only
    obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok seg.flags arrive.RST
    rw [hbr, bind_ok]
    cases br with
    | true =>
      simp only [↓reduceIte]
      refine ⟨false, rfl, (fun _ _ h => absurd h (by decide)), fun row' h _ => ?_⟩
      obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
      exact Or.inl (hbr_t.mp rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrst0 : (seg.flags &&& arrive.RST) = 0#u8 := hbr_f.mp rfl
      cases hst : row.incarnation.state with
      | Closed =>
        refine ⟨true, rfl, fun row' h _ => ?_, fun _ _ h => absurd h (by decide)⟩
        obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
        exact ⟨hrst0, Or.inl hst⟩
      | Listen =>
        dsimp only
        obtain ⟨ba, hba, hba_t, hba_f⟩ := has_ok seg.flags arrive.ACK
        rw [hba]
        refine ⟨ba, rfl, fun row' h hbt => ?_, fun row' h hbf => ?_⟩
        · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
          exact ⟨hrst0, Or.inr (Or.inl ⟨hst, hba_t.mp hbt⟩)⟩
        · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
          exact Or.inr ⟨(by rw [hst]; intro hc; cases hc), fun _ => hba_f.mp hbf,
            (fun hc => by rw [hst] at hc; cases hc), (fun hc => by rw [hst] at hc; cases hc)⟩
      | SynSent =>
        dsimp only
        obtain ⟨ba, hba, hba_t, hba_f⟩ := has_ok seg.flags arrive.ACK
        rw [hba, bind_ok]
        cases ba with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨false, rfl, (fun _ _ h => absurd h (by decide)), fun row' h _ => ?_⟩
          obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
          have ha0 : (seg.flags &&& arrive.ACK) = 0#u8 := hba_f.mp rfl
          exact Or.inr ⟨(by rw [hst]; intro hc; cases hc),
            (fun hc => by rw [hst] at hc; cases hc),
            (fun _ hne => False.elim (hne ha0)), (fun hc => by rw [hst] at hc; cases hc)⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec row.send.una seg.ack (huna row ho))
          rw [hack, bind_ok]
          refine ⟨(ack <= row.send.iss) || (ack > row.send.max), rfl, fun row' h _ => ?_, fun row' h hbf => ?_⟩
          · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
            exact ⟨hrst0, Or.inr (Or.inr (Or.inl ⟨hst, hba_t.mp rfl⟩))⟩
          · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
            refine Or.inr ⟨(by rw [hst]; intro hc; cases hc),
              (fun hc => by rw [hst] at hc; cases hc), (fun _ _ => ⟨ack, hack, ?_⟩),
              (fun hc => by rw [hst] at hc; cases hc)⟩
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbf
            intro hbad
            rcases hbad with h1 | h2
            · exact hbf.1 (by scalar_tac)
            · exact hbf.2 (by scalar_tac)
      | SynReceived =>
        dsimp only
        obtain ⟨ba, hba, hba_t, hba_f⟩ := has_ok seg.flags arrive.ACK
        rw [hba, bind_ok]
        cases ba with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨false, rfl, (fun _ _ h => absurd h (by decide)), fun row' h _ => ?_⟩
          obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
          have ha0 : (seg.flags &&& arrive.ACK) = 0#u8 := hba_f.mp rfl
          exact Or.inr ⟨(by rw [hst]; intro hc; cases hc),
            (fun hc => by rw [hst] at hc; cases hc), (fun hc => by rw [hst] at hc; cases hc),
            (fun _ hne => False.elim (hne ha0))⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec row.send.una seg.ack (huna row ho))
          rw [hack, bind_ok]
          unfold seq.sub0
          simp only [bind_ok]
          let low := core.num.U64.saturating_sub row.send.una row.send.max_window
          have hlow_v : low.val = row.send.una.val - row.send.max_window.val :=
            TcpLayerScoreboard.sat_val row.send.una row.send.max_window
          refine ⟨(low <= ack) && (ack <= row.send.una), rfl, fun row' h _ => ?_, fun row' h hbf => ?_⟩
          · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
            exact ⟨hrst0, Or.inr (Or.inr (Or.inr ⟨hst, hba_t.mp rfl⟩))⟩
          · obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
            refine Or.inr ⟨(by rw [hst]; intro hc; cases hc),
              (fun hc => by rw [hst] at hc; cases hc), (fun hc => by rw [hst] at hc; cases hc),
              (fun _ _ => ⟨ack, hack, ?_⟩)⟩
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hbf
            rintro ⟨h1, h2⟩
            rcases hbf with hf1 | hf2
            · exact hf1 (by change low.val ≤ ack.val; rw [hlow_v]; exact h1)
            · exact hf2 (by change ack.val ≤ row.send.una.val; exact h2)
      | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        refine ⟨false, rfl, (fun _ _ h => absurd h (by decide)), fun row' h _ => ?_⟩
        obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj h)
        exact Or.inr ⟨(by rw [hst]; intro hc; cases hc),
          (fun hc => by rw [hst] at hc; cases hc), (fun hc => by rw [hst] at hc; cases hc),
          (fun hc => by rw [hst] at hc; cases hc)⟩

end TcpLayerTopHandshakeSynSentSpecs
