import TcpLayerTopHandshakeConnOps
import TcpLayerDispatch
import RttProofs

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
open TcpLayerTopHandshakeConnOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentSpecs

private theorem bind_eq_ok {α β : Type} {x : Result α} {k : α → Result β} {v : α}
    (h : x = ok v) : (do let a ← x; k a) = k v := by
  rw [h, bind_ok]

private theorem agreed_with_stamps (a : conn.Agreed) : { a with stamps := a.stamps } = a := rfl

private theorem sample_repr (s : fictionet_core.rtt.TcpSample) :
    RttSpec.Tcp.Sample.Representable (RttProofs.sample s) := by
  simp only [RttSpec.Tcp.Sample.Representable, RttProofs.sample, RttSpec.clockLimit]
  constructor <;> scalar_tac

private theorem cold_mask_val_and_eq {m1 m2 : U8}
    (h : (m1 &&& conn.COLD_DEFERRED) = (m2 &&& conn.COLD_DEFERRED)) :
    (m1.val &&& conn.COLD_DEFERRED.val) = (m2.val &&& conn.COLD_DEFERRED.val) := by
  have hv := congrArg UScalar.val h
  simpa [UScalar.val_and] using hv

private theorem or_iw_and_deferred (x : U8) :
    ((x ||| conn.COLD_IW) &&& conn.COLD_DEFERRED) = (x &&& conn.COLD_DEFERRED) := by
  apply UScalar.eq_of_val_eq
  have h8 : conn.COLD_IW.val = 8 := by unfold conn.COLD_IW; decide
  have h4 : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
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
    ∃ rtt' : fictionet_core.rtt.Tcp,
      arrive.Conn.sample bR bM eR eM c echo = ok { c with rtt := rtt' } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample
  obtain ⟨tv, htv⟩ := tx_tsval_spec bR bM eR eM c
  rw [htv, bind_ok]
  simp only [lift, bind_ok]
  split
  · exact ⟨c.rtt, rfl, hbnd⟩
  · obtain ⟨t, ht, htv⟩ := ok_of_spec (RttProofs.tcp_observe_spec c.rtt_config c.rtt _ hvalid hbnd)
    rw [ht, bind_ok]
    refine ⟨t, rfl, ?_⟩
    rw [htv]
    exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config c.rtt_config, hvalid⟩
      (RttProofs.tcp c.rtt) _ hbnd (sample_repr _)

theorem sample_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ rtt' : fictionet_core.rtt.Tcp,
      arrive.Conn.sample_karn bR bM eR eM c =
        ok { c with rtt := rtt', karn := { c.karn with active := false } } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample_karn
  split
  · exact ⟨c.rtt, rfl, hbnd⟩
  · obtain ⟨t, ht, htv⟩ := ok_of_spec (RttProofs.tcp_observe_spec c.rtt_config c.rtt _ hvalid hbnd)
    rw [ht, bind_ok]
    refine ⟨t, rfl, ?_⟩
    rw [htv]
    exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config c.rtt_config, hvalid⟩
      (RttProofs.tcp c.rtt) _ hbnd (sample_repr _)

theorem sample_from_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (karn' : conn.KarnRtt),
      arrive.Conn.sample_from_ack bR bM eR eM c stamps ack =
        ok { c with rtt := rtt', karn := karn' } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample_from_ack
  cases hst : c.agreed.stamps with
  | On =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    have hag : { c.agreed with stamps := conn.Stamps.On } = c.agreed := by rw [← hst]
    cases stamps with
    | none =>
      refine ⟨c.rtt, { c.karn with active := false }, ?_, hbnd⟩
      simp [hag]
    | some p =>
      rcases p with ⟨fst, echo⟩
      obtain ⟨rtt', hrtt, hrb⟩ := sample_spec bR bM eR eM
        { c with agreed := { c.agreed with stamps := .On }, karn := { c.karn with active := false } }
        echo hvalid hbnd
      refine ⟨rtt', { c.karn with active := false }, ?_, hrb⟩
      change arrive.Conn.sample bR bM eR eM
        { c with agreed := { c.agreed with stamps := .On }, karn := { c.karn with active := false } }
        echo = ok { c with rtt := rtt', karn := { c.karn with active := false } }
      rw [hrtt]
      simp [hag]
  | Off =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hag : { c.agreed with stamps := conn.Stamps.Off } = c.agreed := by rw [← hst]
    by_cases hk : (c.karn.active && (ack >= c.karn.seq)) = true
    · simp only [hk, ↓reduceIte]
      obtain ⟨rtt', hrtt, hrb⟩ := sample_karn_spec bR bM eR eM
        { c with agreed := { c.agreed with stamps := .Off } } hvalid hbnd
      dsimp only at hrtt
      rw [hrtt]
      exact ⟨rtt', { c.karn with active := false }, by simp [hag], hrb⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨c.rtt, c.karn, by simp [hag], hbnd⟩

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
        ok { c with timers := { c.timers with retransmit := at', wake := w } } ∧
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
        arrive.Conn.sample_from_ack bR bM eR eM { c with rtt := dataRtt } seg.stamps c.send.una =
          ok { c with rtt := c'.rtt, karn := sampledKarn } := by
  unfold arrive.Conn.syn_acked
  obtain ⟨rtt1, hbd, hbdv⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec c.rtt)
  rw [hbd, bind_ok]
  have hrb1 : (RttProofs.tcp rtt1).Bounded := by
    rw [hbdv]
    exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp c.rtt) hbnd
  obtain ⟨rtt2, karn2, hs1, hrb2⟩ := sample_from_ack_spec bR bM eR eM { c with rtt := rtt1 } seg.stamps c.send.una hvalid hrb1
  rw [hs1, bind_ok]
  rw [show ∀ x : U8, lift x = ok x from fun _ => rfl, bind_ok]
  let pre : conn.Conn B E :=
    { c with
      rtt := rtt2
      karn := karn2
      cold_mask := c.cold_mask ||| conn.COLD_IW
      retrans := { c.retrans with probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false } }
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
  let c1 : conn.Conn B E := { pre with cold_mask := m }
  have hstep2 : ∃ c2 : conn.Conn B E,
      (if c1.send.una >= c1.send.max then
        conn.Conn.set_retransmit bR bM eR eM c1 seq.FAR
      else do
        let i ← conn.Conn.rto_ms bR bM eR eM
          { c1 with retrans := { c1.retrans with una_since := c1.now } }
        let at' ← lift (core.num.U64.saturating_add c1.now i)
        conn.Conn.set_retransmit bR bM eR eM
          { c1 with retrans := { c1.retrans with una_since := c1.now } } at')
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
      c2.send_cold.iw_sent = c.send_cold.iw_sent := by
    by_cases hge : c1.send.una >= c1.send.max
    · simp only [hge, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := set_retransmit_spec bR bM eR eM c1 seq.FAR
      rw [hw]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, hcd_m.trans (cold_mask_val_and_eq (or_iw_and_deferred c.cold_mask)), rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
        fun hlt => by
          change c.send.max.val ≤ c.send.una.val at hge
          exact (Nat.not_le_of_gt hlt hge).elim, hwv, iwSet, rfl⟩
    · simp only [hge, ↓reduceIte]
      obtain ⟨rto, hrto, hrtov⟩ := rto_ms_spec bR bM eR eM
        { c1 with retrans := { c1.retrans with una_since := c1.now } }
      rw [hrto, bind_ok]
      simp only [lift, bind_ok]
      let at' := core.num.U64.saturating_add c1.now rto
      have hatv : at'.val = min (c.now.val + rto.val) U64.max := sat_add_val c.now rto
      obtain ⟨w, hw, hwv⟩ := set_retransmit_spec bR bM eR eM
        { c1 with retrans := { c1.retrans with una_since := c1.now } } at'
      rw [hw]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, hcd_m.trans (cold_mask_val_and_eq (or_iw_and_deferred c.cold_mask)), rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => by
          change ¬ c.send.max.val ≤ c.send.una.val at hge
          exact (hge h).elim, fun _ => by rw [hatv, hrtov], hwv, iwSet, rfl⟩
  obtain ⟨c2, hc2, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
    h2_rc, h2_rtt, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm, h2_txb, h2_txm,
    h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge, h2_rlt, h2_tw, h2_iw, h2_count⟩ := hstep2
  rw [hc2, bind_ok]
  unfold alive.Conn.idle_on
  cases c2.idle with
  | Off =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c2, ⟨rfl, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
      h2_rc, by rw [h2_rtt]; exact hrb2, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm,
      h2_txb, h2_txm, h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge, by rw [h2_rtt]; exact h2_rlt, h2_tw⟩, h2_iw, h2_count, rtt1, karn2, rfl, hbdv, ?_, hrb1, ?_⟩
    · rw [hbdv]; rfl
    · rw [h2_rtt]; exact hs1
  | On =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨ka, ut, idle1, w, harm, -, htw, -, -, -⟩ := arm_idle_spec bR bM eR eM c2
    rw [harm]
    refine ⟨_, ⟨rfl, h2_st, h2_gen, h2_ends, h2_bnd, h2_op, h2_reop, h2_snd, h2_rcv, h2_ag, h2_cg,
      h2_rc, by rw [h2_rtt]; exact hrb2, h2_sck, h2_isn, h2_rst, h2_now, h2_owes, h2_ack, h2_cm,
      h2_txb, h2_txm, h2_rep, h2_tp, h2_ttw, h2_ta, h2_rge,
      fun h => by rw [h2_rtt]; exact h2_rlt h, htw⟩, h2_iw, h2_count, rtt1, karn2, rfl, hbdv, ?_, hrb1, ?_⟩
    · rw [hbdv]; rfl
    · change arrive.Conn.sample_from_ack bR bM eR eM { c with rtt := rtt1 } seg.stamps c.send.una =
        ok { c with rtt := c2.rtt, karn := karn2 }
      rw [h2_rtt]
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
        arrive.Conn.sample_from_ack bR bM eR eM { c with rtt := dataRtt } seg.stamps c.send.una =
          ok { c with rtt := c'.rtt, karn := sampledKarn } := by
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

/-! ## `note_urgent` and `close_row` / `reset` -/

theorem note_urgent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hbuf : c.recv.buffer.len.val + 1 ≤ U64.max)
    (hbase_hi : base.val < 2 ^ 62) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.note_urgent bR bM eR eM c seg base = ok c' ∧
      c'.state = c.state ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.opened = c.opened ∧
      c'.reopen = c.reopen ∧
      c'.send = c.send ∧
      c'.recv.irs = c.recv.irs ∧
      c'.recv.next = c.recv.next ∧
      c'.recv.edge = c.recv.edge ∧
      c'.recv.buffer = c.recv.buffer ∧
      c'.recv.early = c.recv.early ∧
      c'.recv.fin = c.recv.fin ∧
      c'.agreed = c.agreed ∧
      c'.congestion = c.congestion ∧
      c'.rtt = c.rtt ∧
      c'.rtt_config = c.rtt_config ∧
      c'.sacked = c.sacked ∧
      c'.isn = c.isn ∧
      c'.reset = c.reset ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.ack_owed = c.ack_owed ∧
      c'.tx_base_sum = c.tx_base_sum ∧
      c'.tx_max_len = c.tx_max_len ∧
      c'.timers = c.timers ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold arrive.Conn.note_urgent
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U64 c.recv.buffer.len).val = c.recv.buffer.len.val := by
    rw [UScalar.cast_val_eq]
    have hlt : c.recv.buffer.len.val < 2 ^ UScalarTy.U64.numBits := by scalar_tac
    exact Nat.mod_eq_of_lt hlt
  have hb1 : (UScalar.cast_fromBool .U64 c.recv.fin).val ≤ 1 := by
    cases c.recv.fin <;> decide
  obtain ⟨held, hheld, -⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 c.recv.buffer.len)
      (y := UScalar.cast_fromBool .U64 c.recv.fin) (by scalar_tac))
  rw [hheld, bind_ok]
  unfold seq.sub0
  simp only [bind_ok]
  obtain ⟨up, hup, -⟩ := ok_of_spec
    (lift_seq_spec base (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) hbase_hi)
  rw [hup, bind_ok]
  let i2 := core.num.U64.saturating_sub c.recv.next held
  let i5 : U64 := if up > c.recv.urgent then up else c.recv.urgent
  have hi5 : (if up > c.recv.urgent then ok up else ok c.recv.urgent) = ok i5 := by
    dsimp only [i5]; split <;> rfl
  have hi5_ge : up.val ≤ i5.val := by
    dsimp only [i5]; split <;> scalar_tac
  rw [hi5, bind_ok]
  by_cases hgt : up > core.num.U64.saturating_sub c.recv.next held
  · simp only [hgt, ↓reduceIte]
    by_cases hsig : ((¬ c.recv_cold.urgent_signaled) || (up > c.recv.urgent)) = true
    · simp only [hsig, ↓reduceIte]
      have hge : i2.val ≤ i5.val := by
        have : i2.val < up.val := by scalar_tac
        omega
      obtain ⟨i6, hi6, -⟩ := ok_of_spec (UScalar.sub_spec (x := i5) (y := i2) hge)
      rw [hi6, bind_ok]
      obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM _
      rw [hm]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cold_mask_val_and_eq hcd⟩
    · simp only [hsig, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hgt, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem close_row_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ (m : U8) (rs : conn.ReopenState),
      arrive.Conn.close_row bR bM eR eM c =
        ok { c with
             state := .Closed,
             owes := match c.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true,
             ack_owed := false, changed := true,
             keep_alive_owed := conn.KeepAlive.No,
             cold_mask := m, timers := conn.Timers.NONE,
             send := { c.send with fin := .None },
             keep_alive_at := seq.FAR,
             user_timeout_at := seq.FAR,
             reopen := rs } ∧
      (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false := by
  unfold arrive.Conn.close_row
  obtain ⟨rs, hrs, hft, htw, hact⟩ := reopenState_none_full_spec
  rw [hrs, bind_ok]
  refine ⟨c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW), rs, ?_, ?_, hft, htw, hact⟩
  · cases h : c.reset <;> simp [h, lift, bind_ok]
  · have h1 : (c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val =
        (c.cold_mask.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)).toNat := rfl
    have h2 : conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.bv.toNat := rfl
    rw [h1, h2, ← BitVec.toNat_and, BitVec.and_assoc]
    have hzero : (~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_DEFERRED.bv) = 0#8 := by
      ext i; simp
      intro h _
      exact h
    rw [hzero, BitVec.and_zero]
    rfl

theorem reset_non_syn_recv_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (hns : c.state ≠ .SynReceived) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.reset bR bM eR eM c = ok c' ∧
      c'.state = .Closed ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.now = c.now ∧
      c'.owes = (match c.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) ∧
      c'.ack_owed = false ∧
      c'.reset = c.reset ∧
      c'.reports.pending = true ∧
      c'.reports.close = .Aborted ∧
      c'.timers = conn.Timers.NONE ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.start = 0#usize ∧
      c'.send.buffer.len = 0#usize ∧
      c'.send.fin = .None ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.recv.early.len = 0#usize ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold arrive.Conn.reset
  rw [bind_eq_ok (v := (c.state, false)) (by cases h : c.state <;> simp_all)]
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [bind_eq_ok (v := false) (by cases h : c.state <;> simp_all)]
  rw [bind_eq_ok (v := (c.opened, match c.opened with | .Active => false | .Passive => true))
    (by cases c.opened <;> rfl)]
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [bind_eq_ok (v := false) (by cases h : c.state <;> simp_all)]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  obtain ⟨m, rs, hcr, hcd, -, -, -⟩ := close_row_spec bR bM eR eM
    { c with reports := { c.reports with close := .Aborted, pending := true } }
  rw [hcr, bind_ok]
  unfold ring.Ring.clear assemble.Runs.clear
  simp only [bind_ok]
  obtain ⟨m2, hm2, hcd2⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm2, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, (cold_mask_val_and_eq hcd2).trans hcd⟩

theorem listen_again_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ (m : U8) (rs : conn.ReopenState),
      arrive.Conn.listen_again bR bM eR eM c =
        ok { c with
             state := .Listen, ack_owed := false,
             keep_alive_owed := conn.KeepAlive.No,
             cold_mask := m, timers := conn.Timers.NONE,
             send := { c.send with
               buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
               fin := .None },
             recv := { c.recv with
               buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
               fin := false,
               early := { c.recv.early with len := 0#usize } },
             keep_alive_at := seq.FAR,
             user_timeout_at := seq.FAR,
             reopen := rs } ∧
      (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false := by
  unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear
  obtain ⟨rs, hrs, hft, htw, hact⟩ := reopenState_none_full_spec
  simp only [hrs, lift, bind_ok]
  refine ⟨c.cold_mask &&& ~~~conn.COLD_DEFERRED, rs, rfl, ?_, hft, htw, hact⟩
  have h1 : (c.cold_mask &&& ~~~conn.COLD_DEFERRED).val =
      (c.cold_mask.bv &&& ~~~conn.COLD_DEFERRED.bv).toNat := rfl
  have h2 : conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.bv.toNat := rfl
  rw [h1, h2, ← BitVec.toNat_and, BitVec.and_assoc]
  have hzero : (~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv) = 0#8 := by
    ext i; simp
  rw [hzero, BitVec.and_zero]
  rfl

private theorem and_eq_far_iff (a b : U64) :
    (a &&& b) = seq.FAR ↔ a = seq.FAR ∧ b = seq.FAR := by
  constructor
  · intro h
    have hbv : (a.bv &&& b.bv) = seq.FAR.bv := congrArg UScalar.bv h
    have hfar : seq.FAR.bv = BitVec.allOnes 64 := by
      simp [seq.FAR, core.num.U64.MAX]; decide
    rw [hfar] at hbv
    have ha : a.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.1
    have hb : b.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.2
    exact ⟨UScalar.eq_of_val_eq (by change a.bv.toNat = seq.FAR.bv.toNat; rw [ha, hfar]),
           UScalar.eq_of_val_eq (by change b.bv.toNat = seq.FAR.bv.toNat; rw [hb, hfar])⟩
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    change (seq.FAR.bv &&& seq.FAR.bv).toNat = seq.FAR.bv.toNat
    simp

theorem restore_time_wait_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ (m : U8) (tws : conn.TimeWaitSaved),
      tws.active = false ∧
      let sv := c.reopen.saved
      let idle1 : conn.Idle :=
        if (sv.keep_alive_ms &&& sv.user_timeout_ms) = seq.FAR then .Off else .On
      let c_out : conn.Conn B E :=
        { c with
          state := .TimeWait,
          ack_owed := false,
          changed := true,
          nagle := sv.nagle,
          idle := idle1,
          ts_recent := sv.ts_recent,
          cold_mask := m,
          has_rx_ack_window := sv.has_rx_ack_window,
          last_rx_ack_window := sv.last_rx_ack_window,
          last_ack_sent := sv.last_ack_sent,
          agreed := sv.agreed,
          timers := { conn.Timers.NONE with time_wait := sv.time_wait_at, wake := sv.time_wait_at },
          send :=
            { iss := sv.send_iss,
              una := sv.send_max, next := sv.send_max, max := sv.send_max,
              window := sv.send_window, wl1 := sv.send_wl1, wl2 := sv.send_wl2,
              max_window := sv.send_max_window,
              buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
              fin := sv.send_fin },
          recv := { c.recv with
            next := sv.recv_next, edge := sv.recv_edge,
            buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
            irs := sv.recv_irs, urgent := sv.recv_urgent,
            fin := true, unacknowledged := 0#u8,
            early := { c.recv.early with len := 0#usize } },
          congestion := sv.cc_state,
          rtt := sv.rtt,
          opened := sv.opened,
          probe_answered := sv.probe_answered,
          keep_alive_ms := sv.keep_alive_ms,
          user_timeout_ms := sv.user_timeout_ms,
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          keep_alive_owed := conn.KeepAlive.No, probes_unanswered := 0#u8,
          last_heard := c.now, keep_alive_from := c.now,
          sacked := { c.sacked with len := 0#usize },
          retrans := { c.retrans with r2_ms := sv.r2_ms },
          tos := sv.tos,
          hop_limit := sv.hop_limit,
          reports := { c.reports with enabled := sv.reports_enabled },
          reopen := { c.reopen with saved := tws, from_tw := false, tw_at_far := sv.tw_at_far },
          karn := conn.KarnRtt.OFF,
          ecn := sv.ecn,
          send_cold := sv.send_cold,
          recv_cold := { c.recv_cold with ts_recent_at := sv.ts_recent_at },
          cc := { c.cc with algorithm := sv.algorithm } }
      arrive.Conn.restore_time_wait bR bM eR eM c = ok c_out ∧
      (m &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
      TcpLayerTopInv.ColdMaskSound c_out ∧
      (idle1 = .Off ↔ sv.keep_alive_ms = seq.FAR ∧ sv.user_timeout_ms = seq.FAR) := by
  obtain ⟨tws, htws, htws_act⟩ := timeWaitSaved_none_spec
  let sv := c.reopen.saved
  let idle1 : conn.Idle :=
    if (sv.keep_alive_ms &&& sv.user_timeout_ms) = seq.FAR then .Off else .On
  let pre : conn.Conn B E :=
    { c with
      state := .TimeWait,
      ack_owed := false,
      nagle := sv.nagle,
      idle := idle1,
      ts_recent := sv.ts_recent,
      has_rx_ack_window := sv.has_rx_ack_window,
      last_rx_ack_window := sv.last_rx_ack_window,
      last_ack_sent := sv.last_ack_sent,
      agreed := sv.agreed,
      timers := { conn.Timers.NONE with time_wait := sv.time_wait_at, wake := sv.time_wait_at },
      send :=
        { iss := sv.send_iss,
          una := sv.send_max, next := sv.send_max, max := sv.send_max,
          window := sv.send_window, wl1 := sv.send_wl1, wl2 := sv.send_wl2,
          max_window := sv.send_max_window,
          buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
          fin := sv.send_fin },
      recv := { c.recv with
        next := sv.recv_next, edge := sv.recv_edge,
        buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
        irs := sv.recv_irs, urgent := sv.recv_urgent,
        fin := true, unacknowledged := 0#u8,
        early := { c.recv.early with len := 0#usize } },
      congestion := sv.cc_state,
      rtt := sv.rtt,
      opened := sv.opened,
      probe_answered := sv.probe_answered,
      keep_alive_ms := sv.keep_alive_ms,
      user_timeout_ms := sv.user_timeout_ms,
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
          keep_alive_owed := conn.KeepAlive.No, probes_unanswered := 0#u8,
          last_heard := c.now, keep_alive_from := c.now,
          sacked := { c.sacked with len := 0#usize },
      retrans := { c.retrans with r2_ms := sv.r2_ms },
      tos := sv.tos,
      hop_limit := sv.hop_limit,
      reports := { c.reports with enabled := sv.reports_enabled },
      reopen := { c.reopen with saved := tws, from_tw := false, tw_at_far := sv.tw_at_far },
      karn := conn.KarnRtt.OFF,
      ecn := sv.ecn,
      send_cold := sv.send_cold,
      recv_cold := { c.recv_cold with ts_recent_at := sv.ts_recent_at },
      cc := { c.cc with algorithm := sv.algorithm } }
  obtain ⟨w, hw, hw_v⟩ := timers_settle_spec { conn.Timers.NONE with time_wait := sv.time_wait_at }
  have hw_eq : w = sv.time_wait_at := by
    apply UScalar.eq_of_val_eq
    rw [hw_v]
    have hnone : conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
        conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.idle = seq.FAR := by
      simp [conn.Timers.NONE]
    have hfar : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
    have hle : sv.time_wait_at.val ≤ U64.max := by scalar_tac
    simp only [hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2, hfar]
    omega
  subst hw_eq
  obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM pre
  have hcms := refresh_cold_mask_sound bR bM eR eM pre m hm
  have hrun : arrive.Conn.restore_time_wait bR bM eR eM c = ok { pre with cold_mask := m, changed := true } := by
    unfold arrive.Conn.restore_time_wait
    rw [htws, bind_ok]
    simp only [lift, bind_ok]
    rw [bind_eq_ok (v := idle1) (by dsimp only [idle1, sv]; split <;> rfl)]
    rw [bind_eq_ok (v := match sv.offer with | .On => true | .Off => false) (by cases sv.offer <;> rfl)]
    rw [hw, bind_ok]
    unfold ring.Ring.clear assemble.Runs.clear
    simp only [bind_ok]
    change (Std.bind (conn.Conn.refresh_cold_mask bR bM eR eM pre) _) = _
    rw [hm, bind_ok]
  refine ⟨m, tws, htws_act, hrun, hcd, hcms, ?_⟩
  rw [← and_eq_far_iff]
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨(fun hc => by cases hc), fun he => absurd he h⟩

/-! ## `arrive_syn_sent_spec` and `row_would_owe_reset_spec` -/

private theorem has_ok (flags bit : U8) :
    ∃ b : Bool, arrive.has flags bit = ok b ∧
      (b = true ↔ (flags &&& bit) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& bit) = 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [bne_iff_ne, ne_eq]
  · simp only [bne_eq_false_iff_eq]

private theorem segment_length_ok (sg : arrive.Seg) (ht : sg.text.val < 4294967296) :
    ∃ L : U64, arrive.segment_length sg = ok L ∧ L.val ≤ sg.text.val + 2 := by
  unfold arrive.segment_length
  obtain ⟨bs, hbs, -, -⟩ := has_ok sg.flags arrive.SYN
  obtain ⟨bf, hbf, -, -⟩ := has_ok sg.flags arrive.FIN
  rw [hbs, bind_ok]
  let syn : U64 := if bs then 1#u64 else 0#u64
  have hsyn : (if bs then ok 1#u64 else ok 0#u64) = ok syn := by dsimp only [syn]; cases bs <;> rfl
  have hsyn_le : syn.val ≤ 1 := by dsimp only [syn]; cases bs <;> decide
  rw [hsyn, bind_ok, hbf, bind_ok]
  let fin : U64 := if bf then 1#u64 else 0#u64
  have hfin : (if bf then ok 1#u64 else ok 0#u64) = ok fin := by dsimp only [fin]; cases bf <;> rfl
  have hfin_le : fin.val ≤ 1 := by dsimp only [fin]; cases bf <;> decide
  rw [hfin, bind_ok]
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U64 sg.text).val = sg.text.val := by
    rw [UScalar.cast_val_eq]
    have hlt : sg.text.val < 2 ^ UScalarTy.U64.numBits := by
      have : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by decide
      omega
    exact Nat.mod_eq_of_lt hlt
  have hmax : UScalar.max .U64 = 18446744073709551615 := by scalar_tac
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 sg.text) (y := syn) (by omega))
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := fin) (by omega))
  rw [hi2]
  exact ⟨i2, rfl, by omega⟩

private theorem reset_for_ok (sg : arrive.Seg) (ht : sg.text.val < 4294967296) :
    ∃ rep : arrive.Reply, arrive.reset_for sg = ok rep ∧
      ((sg.flags &&& arrive.RST) ≠ 0#u8 → rep = .None) ∧
      ((sg.flags &&& arrive.RST) = 0#u8 → (sg.flags &&& arrive.ACK) ≠ 0#u8 → rep = .Reset sg.ack) := by
  unfold arrive.reset_for
  obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok sg.flags arrive.RST
  rw [hbr, bind_ok]
  cases br with
  | true =>
    simp only [↓reduceIte]
    exact ⟨.None, rfl, fun _ => rfl, fun h0 _ => False.elim ((hbr_t.mp rfl) h0)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hr0 : (sg.flags &&& arrive.RST) = 0#u8 := hbr_f.mp rfl
    obtain ⟨ba, hba, -, hba_f⟩ := has_ok sg.flags arrive.ACK
    rw [hba, bind_ok]
    cases ba with
    | true =>
      simp only [↓reduceIte]
      exact ⟨.Reset sg.ack, rfl, fun h => False.elim (h hr0), fun _ _ => rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      have ha0 : (sg.flags &&& arrive.ACK) = 0#u8 := hba_f.mp rfl
      obtain ⟨L, hL, hLv⟩ := segment_length_ok sg ht
      rw [hL, bind_ok]
      have hcast : (UScalar.cast UScalarTy.U64 sg.seq).val = sg.seq.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simp at this; omega)
      have hmax : UScalar.max .U64 = 18446744073709551615 := by scalar_tac
      have hadd_le : (UScalar.cast UScalarTy.U64 sg.seq).val + L.val ≤ UScalar.max .U64 := by
        have hs := sg.seq.hBounds; simp at hs; omega
      obtain ⟨sum, hsum, -⟩ := ok_of_spec (UScalar.add_spec hadd_le)
      rw [hsum, bind_ok]
      unfold seq.wire
      simp only [lift, bind_ok]
      exact ⟨.ResetAck (UScalar.cast .U32 (sum &&& 4294967295#u64)), rfl,
        fun h => False.elim (h hr0), fun _ h => False.elim (h ha0)⟩

private theorem heard_preserves_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ c' : conn.Conn B E,
      alive.Conn.heard bR bM eR eM c now = ok c' ∧
      c'.state = c.state ∧ c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.bound = c.bound ∧
      c'.opened = c.opened ∧ c'.reopen = c.reopen ∧ c'.now = c.now ∧ c'.owes = c.owes ∧
      c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
      c'.send = c.send ∧ c'.recv = c.recv ∧ c'.rtt = c.rtt ∧ c'.rtt_config = c.rtt_config ∧
      c'.sacked = c.sacked ∧ c'.reports = c.reports ∧ c'.cold_mask = c.cold_mask ∧
      c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.persist = c.timers.persist ∧
      c'.timers.time_wait = c.timers.time_wait ∧ c'.timers.ack = c.timers.ack ∧
      (c.timers.wake.val = min c.timers.retransmit.val (min c.timers.persist.val
        (min c.timers.time_wait.val (min c.timers.ack.val c.timers.idle.val))) →
       c'.timers.wake.val = min c'.timers.retransmit.val (min c'.timers.persist.val
        (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val)))) := by
  unfold alive.Conn.heard alive.Conn.idle_on
  cases hidle : c.idle with
  | Off =>
    exact ⟨c, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  | On =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨ka, ut, idle1, w, harm, -, hw, -, -, -⟩ := arm_idle_spec bR bM eR eM
      { c with
          idle := .On,
          keep_alive_owed := conn.KeepAlive.No,
          probes_unanswered := 0#u8,
          last_heard := now,
          keep_alive_from := now }
    exact ⟨_, harm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ => hw⟩

private theorem arrive_syn_sent_setup {B E α : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8) (hshift : shift.val ≤ 14)
    (ecnCond : Bool → Bool → Bool)
    (k : conn.Conn B E → U64 → Result α) :
    ∃ (self3 : conn.Conn B E) (i3 : U64),
      (do
        let self1 ← alive.Conn.heard bR bM eR eM { c with owes := true } c.now
        let i ← lift (core.convert.num.FromU64U32.from seg.seq)
        let i1 ← seq.CYCLE + i
        let i2 ← i1 + 1#u64
        let self2 ← arrive.Conn.agree bR bM eR eM
          { self1 with
            last_ack_sent := i2,
            recv := { self1.recv with next := i2, edge := i2, irs := i1, urgent := i2 },
            recv_cold := { self1.recv_cold with consumed := i2 } }
          mss ws seg.stamps sack_perm shift
        let (e, ecn_enabled) ← match self2.ecn.enabled with
          | conn.Ecn.Off => ok (conn.Ecn.Off, false)
          | conn.Ecn.On => ok (conn.Ecn.On, true)
        let b3 ← arrive.has seg.flags arrive.ECE
        let b4 ← arrive.has seg.flags arrive.CWR
        let a ← if ecn_enabled && ecnCond b3 b4
          then ok { self2.agreed with ecn := conn.Ecn.On }
          else ok self2.agreed
        let self3 ← conn.Conn.refresh_cold_mask bR bM eR eM
          { self2 with agreed := a, ecn := { self2.ecn with enabled := e } }
        let i3 ← lift (core.convert.num.FromU64U16.from seg.window)
        k self3 i3) = k self3 i3 ∧
      i3 = core.convert.num.FromU64U16.from seg.window ∧
      self3.generation = c.generation ∧ self3.ends = c.ends ∧ self3.bound = c.bound ∧
      self3.opened = c.opened ∧ self3.reopen = c.reopen ∧ self3.now = c.now ∧
      self3.owes = true ∧ self3.tx_base_sum = c.tx_base_sum ∧ self3.tx_max_len = c.tx_max_len ∧
      self3.send = c.send ∧ self3.rtt = c.rtt ∧ self3.rtt_config = c.rtt_config ∧
      self3.sacked = c.sacked ∧
      self3.timers.retransmit = c.timers.retransmit ∧ self3.timers.persist = c.timers.persist ∧
      self3.timers.time_wait = c.timers.time_wait ∧ self3.timers.ack = c.timers.ack ∧
      self3.reports = c.reports ∧
      self3.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      self3.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      self3.recv.edge = self3.recv.next ∧ self3.recv.buffer = c.recv.buffer ∧
      self3.recv.early = c.recv.early ∧ self3.recv.fin = c.recv.fin ∧
      self3.agreed.send_mss.val ≤ 1460 ∧
      self3.agreed.send_shift.val ≤ 14 ∧ self3.agreed.receive_shift.val ≤ 14 ∧
      self3.congestion.mss = self3.agreed.send_mss ∧ self3.congestion.recover = c.send.iss ∧
      self3.congestion.recovery = .None ∧
      (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have h1u64 : (1#u64).val = 1 := rfl
  have hsq : (core.convert.num.FromU64U32.from seg.seq).val = seg.seq.val := fromU64U32_val seg.seq
  obtain ⟨s0, hs0, -, h0_gen, h0_ends, h0_bnd, h0_op, h0_reop, h0_now, h0_owes, h0_txb, h0_txm,
      h0_snd, h0_rcv, h0_rtt, h0_rc, h0_sck, h0_rep, h0_cm, h0_tr, h0_tp, h0_ttw, h0_ta, -⟩ :=
    heard_preserves_spec bR bM eR eM { c with owes := true } c.now
  rw [hs0, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 1#u64) (by scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨s1, hs1, -, h1_gen, h1_ends, h1_bnd, h1_op, h1_reop, h1_now, h1_owes, h1_txb, h1_txm,
      -, -, -, h1_snd, h1_rcv, h1_sck, h1_tm, h1_rep, -, h1_smss, -, h1_ss, h1_rs,
      h1_cgm, h1_cgr, h1_cgry, h1_cd, -, -, -⟩ :=
    agree_spec bR bM eR eM
      { s0 with
        last_ack_sent := i2,
        recv := { s0.recv with next := i2, edge := i2, irs := i1, urgent := i2 },
        recv_cold := { s0.recv_cold with consumed := i2 } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hs1, bind_ok]
  have h1_rtt : s1.rtt = c.rtt ∧ s1.rtt_config = c.rtt_config := by
    unfold arrive.Conn.agree at hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨⟨_, _, _⟩, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨⟨_, _, _, _, _⟩, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨⟨_, _⟩, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨_, _, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
    obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hm] at hs1
    obtain rfl := TcpLayerScoreboard.ok_inj hs1
    exact ⟨h0_rtt, h0_rc⟩
  let eb : conn.Ecn × Bool := match s1.ecn.enabled with | .Off => (.Off, false) | .On => (.On, true)
  rw [bind_eq_ok (v := (eb.1, eb.2)) (by dsimp only [eb]; cases s1.ecn.enabled <;> rfl)]
  simp only [uncurry_apply_pair]
  obtain ⟨b3, hb3, -, -⟩ := has_ok seg.flags arrive.ECE
  obtain ⟨b4, hb4, -, -⟩ := has_ok seg.flags arrive.CWR
  rw [hb3, bind_ok, hb4, bind_ok]
  let a : conn.Agreed :=
    if eb.2 && ecnCond b3 b4
    then { s1.agreed with ecn := conn.Ecn.On } else s1.agreed
  have ha_mss : a.send_mss = s1.agreed.send_mss := by dsimp only [a]; split <;> rfl
  have ha_ss : a.send_shift = s1.agreed.send_shift := by dsimp only [a]; split <;> rfl
  have ha_rs : a.receive_shift = s1.agreed.receive_shift := by dsimp only [a]; split <;> rfl
  rw [bind_eq_ok (v := a) (by dsimp only [a]; split <;> rfl)]
  obtain ⟨m, hm, hcd2⟩ := refresh_cold_mask_spec bR bM eR eM
    { s1 with agreed := a, ecn := { s1.ecn with enabled := eb.1 } }
  rw [hm, bind_ok]
  refine ⟨_, core.convert.num.FromU64U16.from seg.window, rfl, rfl,
    h1_gen.trans h0_gen, h1_ends.trans h0_ends, h1_bnd.trans h0_bnd,
    h1_op.trans h0_op, h1_reop.trans h0_reop, h1_now.trans h0_now, h1_owes.trans h0_owes,
    h1_txb.trans h0_txb, h1_txm.trans h0_txm,
    h1_snd.trans h0_snd, h1_rtt.1, h1_rtt.2, h1_sck.trans h0_sck,
    by rw [h1_tm, h0_tr], by rw [h1_tm, h0_tp], by rw [h1_tm, h0_ttw], by rw [h1_tm, h0_ta],
    h1_rep.trans h0_rep,
    by rw [h1_rcv]; dsimp only; omega, by rw [h1_rcv]; dsimp only; omega,
    by rw [h1_rcv], by rw [h1_rcv]; exact h0_rcv ▸ rfl, by rw [h1_rcv]; exact h0_rcv ▸ rfl,
    by rw [h1_rcv]; exact h0_rcv ▸ rfl,
    by rw [ha_mss]; exact h1_smss, by rw [ha_ss]; exact h1_ss, by rw [ha_rs]; exact h1_rs,
    by rw [ha_mss]; exact h1_cgm, h1_cgr.trans (by rw [h0_snd]), h1_cgry,
    (cold_mask_val_and_eq hcd2).trans (h1_cd.trans (by rw [h0_cm]))⟩

private theorem arrive_syn_sent_reset_extra {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c s1 : conn.Conn B E) (hst : c.state = .SynSent)
    (hs1 : arrive.Conn.reset bR bM eR eM { c with owes := true } = ok s1) :
    s1.opened = c.opened ∧ s1.tx_base_sum = c.tx_base_sum ∧ s1.tx_max_len = c.tx_max_len ∧
    s1.rtt_config = c.rtt_config ∧ s1.rtt = c.rtt := by
  unfold arrive.Conn.reset at hs1
  obtain ⟨⟨s0, b0⟩, hb0, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
  have hb0' : s0 = c.state ∧ b0 = false := by cases h : c.state <;> simp_all [hst]
  rcases hb0' with ⟨rfl, rfl⟩
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1
  obtain ⟨b1, hb1, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
  have hb1' : b1 = false := by cases h : c.state <;> simp_all [hst]
  subst hb1'
  obtain ⟨⟨o0, b2⟩, ho0, hs1⟩ := TcpLayerScoreboard.bind_ok_inv hs1
  have ho0' : o0 = c.opened := by cases h : c.opened <;> simp_all
  subst ho0'
  simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1
  simp only [hst, bind_ok, Bool.false_eq_true, ↓reduceIte] at hs1
  obtain ⟨m0, rs0, hcr, -, -, -, -⟩ := close_row_spec bR bM eR eM _
  rw [hcr, bind_ok] at hs1
  unfold ring.Ring.clear assemble.Runs.clear at hs1
  simp only [bind_ok] at hs1
  obtain ⟨m2, hm2, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm2, bind_ok] at hs1
  obtain rfl := TcpLayerScoreboard.ok_inj hs1
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def crossingOffer {B E : Type} (c : conn.Conn B E) : Bool :=
  c.offer_timestamps && decide (c.send.iss < c.send.max) &&
    (match c.agreed.stamps with | .Off => true | .On => false)

private def crossingOfferCheck {B E : Type} (c : conn.Conn B E) : Result (conn.Agreed × Bool) :=
  if c.offer_timestamps then
    if c.send.iss < c.send.max then do
      let (stamps, pending) ← match c.agreed.stamps with
        | .Off => ok (conn.Stamps.Off, true)
        | .On => ok (conn.Stamps.On, false)
      ok ({ c.agreed with stamps := stamps }, pending)
    else ok (c.agreed, false)
  else ok (c.agreed, false)

private theorem crossing_offer_check {B E : Type} (c : conn.Conn B E) :
    crossingOfferCheck c = ok (c.agreed, crossingOffer c) := by
  unfold crossingOfferCheck crossingOffer
  split
  · rename_i enabled
    split
    · rename_i sent
      cases stamps : c.agreed.stamps <;>
        simp only [stamps, bind_ok, uncurry_apply_pair, enabled, sent, decide_true, Bool.true_and]
      all_goals rw [← stamps]
    · rename_i unsent
      simp [enabled, unsent]
  · rename_i disabled
    have off : c.offer_timestamps = false := Bool.eq_false_iff.mpr disabled
    simp [off]

/-- An admitted SYN with zero effective send MSS cannot establish the
connection. A corresponding acknowledgment closes the opening before the
reset reply is returned. -/
theorem arrive_syn_sent_zero_mss_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
    {bytes : Slice U8} {shift : U8} {ack : U64}
    (hrst : arrive.has seg.flags arrive.RST = ok false)
    (hsyn : arrive.has seg.flags arrive.SYN = ok true)
    (hmss : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true }
      mss (core.option.Option.is_some seg.stamps) = ok 0#u64)
    (reply : arrive.Reply) (replyRun : arrive.reset_for seg = ok reply) :
    (arrive.has seg.flags arrive.ACK = ok false →
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack seg bytes shift =
        ok (reply, { c with owes := true })) ∧
    (arrive.has seg.flags arrive.ACK = ok true →
      seq.lift_seq c.send.una seg.ack = ok ack →
      c.send.iss < ack → ack ≤ c.send.max →
      ∀ row, (if c.send.una < ack then
        arrive.Conn.reset bR bM eR eM { c with owes := true } else ok { c with owes := true }) = ok row →
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack seg bytes shift = ok (reply, row)) := by
  constructor
  · intro hack
    unfold arrive.Conn.arrive_syn_sent
    simp only [hack, hrst, hsyn, hmss, replyRun, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · intro hack hlift low high row reset
    unfold arrive.Conn.arrive_syn_sent
    have above : ¬ ack ≤ c.send.iss := not_le_of_gt low
    have below : ¬ ack > c.send.max := not_lt_of_ge high
    simp only [hack, hlift, above, below, hrst, hsyn, hmss, replyRun, bind_ok,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, high, decide_true, Bool.and_true]
    simp only [decide_eq_true_eq, reset, bind_ok]

#print axioms arrive_syn_sent_zero_mss_spec

/-- Named projections for SYN-SENT arrival when the outgoing MSS allows text
(leaving any trailing `arrive_text` call on `Established` parameterized by `htext`). -/
theorem arrive_syn_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8)
    (hst : c.state = .SynSent)
    (hshift : shift.val ≤ 14)
    (huna_lt : c.send.una.val < 2 ^ 62)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
    (hbuf_le : c.recv.buffer.len.val ≤ (lw.view c.recv.buffer.storage).length)
    (htext_lt : seg.text.val < 4294967296)
    {outgoingMss : U64}
    (hmss : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true }
      mss (core.option.Option.is_some seg.stamps) = ok outgoingMss)
    (hroom : outgoingMss ≠ 0#u64)
    (htext : ((((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
        ((seg.flags &&& arrive.FIN) != 0#u8)) = true →
      ∀ s5 : conn.Conn B E, s5.state = .Established →
        ∃ s6, arrive.Conn.arrive_text bR bM eR eM s5 seg bytes = ok s6) :
    ∃ (rep : arrive.Reply) (c' : conn.Conn B E),
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift = ok (rep, c') ∧
      ((c' = { c with owes := true }) ∨
       (rep = .None ∧ c'.state = .Closed ∧
        c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.bound = c.bound ∧
        c'.opened = c.opened ∧ c'.now = c.now ∧
        c'.owes = (match c.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) ∧
        c'.ack_owed = false ∧
        c'.reports.pending = true ∧ c'.reports.close = .Aborted ∧
        c'.timers = conn.Timers.NONE ∧
        c'.send.buffer.storage = c.send.buffer.storage ∧
        c'.send.buffer.start = 0#usize ∧ c'.send.buffer.len = 0#usize ∧ c'.send.fin = .None ∧
        c'.recv.buffer.storage = c.recv.buffer.storage ∧
        c'.recv.buffer.start = 0#usize ∧ c'.recv.buffer.len = 0#usize ∧
        c'.recv.early.rows = c.recv.early.rows ∧ c'.recv.early.len = 0#usize ∧
        c'.sacked.rows = c.sacked.rows ∧ c'.sacked.len = 0#usize ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∨
       (rep = .None ∧
        ∃ s5 : conn.Conn B E,
          (if ((((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
              ((seg.flags &&& arrive.FIN) != 0#u8)) = true
           then arrive.Conn.arrive_text bR bM eR eM s5 seg bytes else ok s5) = ok c' ∧
          s5.state = .Established ∧ s5.ack_owed = true ∧ s5.owes = true ∧
          s5.generation = c.generation ∧ s5.ends = c.ends ∧ s5.bound = c.bound ∧
          s5.opened = c.opened ∧ s5.reopen = c.reopen ∧ s5.now = c.now ∧
          s5.tx_base_sum = c.tx_base_sum ∧ s5.tx_max_len = c.tx_max_len ∧
          s5.rtt_config = c.rtt_config ∧ (RttProofs.tcp s5.rtt).Bounded ∧
          s5.send.iss = c.send.iss ∧ s5.send.max = c.send.max ∧
          s5.send.window.val = seg.window.val ∧ s5.send.fin = c.send.fin ∧
          s5.send.buffer = c.send.buffer ∧
          s5.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
          s5.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
          s5.recv.next.val ≤ s5.recv.edge.val ∧
          s5.recv.buffer = c.recv.buffer ∧ s5.recv.early = c.recv.early ∧
          s5.recv.fin = c.recv.fin ∧ s5.sacked = c.sacked ∧
          s5.agreed.send_mss.val ≤ 1460 ∧
          s5.agreed.send_shift.val ≤ 14 ∧ s5.agreed.receive_shift.val ≤ 14 ∧
          s5.congestion.mss = s5.agreed.send_mss ∧ s5.congestion.recover = c.send.iss ∧
          s5.congestion.recovery = .None ∧
          s5.timers.persist = c.timers.persist ∧ s5.timers.time_wait = c.timers.time_wait ∧
          s5.timers.ack = c.timers.ack ∧
          s5.timers.wake.val =
            min s5.timers.retransmit.val (min s5.timers.persist.val
              (min s5.timers.time_wait.val (min s5.timers.ack.val s5.timers.idle.val))) ∧
          (s5.cold_mask.val &&& conn.COLD_DEFERRED.val) =
            (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∨
       (rep = .None ∧ c'.state = .SynReceived ∧ c'.ack_owed = true ∧ c'.owes = true ∧
        c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.bound = c.bound ∧
        c'.opened = c.opened ∧ c'.reopen = c.reopen ∧ c'.now = c.now ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.rtt_config = c.rtt_config ∧ (RttProofs.tcp c'.rtt).Bounded ∧
        c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧
        c'.send.next = c.send.iss ∧ c'.send.max = c.send.max ∧
        c'.send.window.val = seg.window.val ∧ c'.send.fin = c.send.fin ∧
        c'.send.buffer = c.send.buffer ∧
        c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
        c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
        c'.recv.edge = c'.recv.next ∧
        c'.recv.buffer = c.recv.buffer ∧ c'.recv.early = c.recv.early ∧
        c'.recv.fin = c.recv.fin ∧ c'.sacked = c.sacked ∧
        c'.agreed.send_mss.val ≤ 1460 ∧
        c'.agreed.send_shift.val ≤ 14 ∧ c'.agreed.receive_shift.val ≤ 14 ∧
        c'.congestion.mss = c'.agreed.send_mss ∧ c'.congestion.recover = c.send.iss ∧
        c'.congestion.recovery = .None ∧
        c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.persist = c.timers.persist ∧
        c'.timers.time_wait = c.timers.time_wait ∧ c'.timers.ack = c.timers.ack ∧
        c'.reports = c.reports ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val))) := by
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have hwn : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val :=
    fromU64U16_val seg.window
  have hack32 : (core.convert.num.FromU64U32.from seg.ack).val = seg.ack.val :=
    fromU64U32_val seg.ack
  unfold arrive.Conn.arrive_syn_sent
  obtain ⟨ba, hba, -, -⟩ := has_ok seg.flags arrive.ACK
  rw [hba, bind_ok]
  cases ba with
  | true =>
    simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
    obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack huna_lt)
    rw [hack, bind_ok]
    by_cases hbad : ((ack <= c.send.iss) || (ack > c.send.max)) = true
    · simp only [hbad, ↓reduceIte]
      obtain ⟨r, hr, -, -⟩ := reset_for_ok seg htext_lt
      rw [hr, bind_ok]
      exact ⟨r, { c with owes := true }, rfl, Or.inl rfl⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨br, hbr, -, -⟩ := has_ok seg.flags arrive.RST
      rw [hbr, bind_ok]
      cases br with
      | true =>
        simp only [↓reduceIte]
        by_cases hrg : ((c.send.una < ack) && (ack <= c.send.max)) = true
        · simp only [hrg, ↓reduceIte]
          obtain ⟨s1, hs1, h1_st, h1_gen, h1_ends, h1_bnd, h1_now, h1_owes, h1_ack, -, h1_rp,
              h1_rc, h1_tm, h1_sbs, h1_sbst, h1_sbl, h1_fin, h1_rbs, h1_rbst, h1_rbl,
              h1_er, h1_el, h1_sr, h1_sl, h1_cd⟩ :=
            reset_non_syn_recv_spec bR bM eR eM { c with owes := true } (by simp [hst])
          rw [hs1, bind_ok]
          have h1_extra := arrive_syn_sent_reset_extra bR bM eR eM c s1 hst hs1
          exact ⟨.None, s1, rfl,
            Or.inr (Or.inl ⟨rfl, h1_st, h1_gen, h1_ends, h1_bnd, h1_extra.1, h1_now,
              h1_owes, h1_ack, h1_rp, h1_rc, h1_tm, h1_sbs, h1_sbst, h1_sbl, h1_fin,
              h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_sr, h1_sl, h1_cd⟩)⟩
        · simp only [hrg, Bool.false_eq_true, ↓reduceIte]
          exact ⟨.None, { c with owes := true }, rfl, Or.inl rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨bs, hbs, -, -⟩ := has_ok seg.flags arrive.SYN
        rw [hbs, bind_ok]
        cases bs with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨.None, { c with owes := true }, rfl, Or.inl rfl⟩
        | true =>
          simp only [↓reduceIte, hmss, bind_ok, hroom]
          let k : conn.Conn B E → U64 → Result (arrive.Reply × conn.Conn B E) := fun self3 i3 =>
            if (c.send.una < ack) && (ack <= c.send.max) then do
              let ack1 ← seq.lift_seq self3.send.una seg.ack
              let i4 ← if self3.send.next < ack1 then ok ack1 else ok self3.send.next
              let self4 ← arrive.Conn.syn_acked bR bM eR eM
                { self3 with
                  state := conn.State.Established,
                  has_rx_ack_window := true,
                  last_rx_ack_window := seg.window,
                  send := { self3.send with
                    una := ack1, next := i4, window := i3,
                    wl1 := self3.recv.irs, wl2 := ack1, max_window := i3 } } seg
              let self5 ← arrive.Conn.offer_window bR bM eR eM { self4 with ack_owed := true, changed := true }
              let b5 ← arrive.has seg.flags arrive.URG
              let b6 ← arrive.has seg.flags arrive.FIN
              if (b5 || (seg.text > 0#usize)) || b6 then do
                let self6 ← arrive.Conn.arrive_text bR bM eR eM self5 seg bytes
                ok (arrive.Reply.None, self6)
              else ok (arrive.Reply.None, self5)
            else do
              let (agreed, pending) ← crossingOfferCheck self3
              let self4 ← conn.Conn.refresh_cold_mask bR bM eR eM
                { self3 with
                  state := conn.State.SynReceived, agreed := agreed,
                  send := { self3.send with
                    window := i3, wl1 := self3.recv.irs, max_window := i3 },
                  send_cold := { self3.send_cold with crossing_ts_offer := pending } }
              let i4 ← lift (core.convert.num.FromU64U32.from seg.ack)
              let i5 ← seq.CYCLE + i4
              ok (arrive.Reply.None,
                { self4 with
                  ack_owed := true,
                  send := { self4.send with next := self4.send.iss, wl2 := i5 } })
          obtain ⟨s3, i3, hs3_eq, hi3_eq, h3_gen, h3_ends, h3_bnd, h3_op, h3_reop, h3_now, h3_owes,
              h3_txb, h3_txm, h3_snd, h3_rtt, h3_rc, h3_sck, h3_tr, h3_tp, h3_ttw, h3_ta, h3_rep,
              h3_irs, h3_nxt, h3_ed, h3_rb, h3_re, h3_rf, h3_smss, h3_ss, h3_rs, h3_cgm, h3_cgr,
              h3_cgry, h3_cd⟩ :=
            arrive_syn_sent_setup bR bM eR eM c mss ws sack_perm seg shift hshift (fun b3 b4 =>
              ((b3 && (¬ b4)) && ((c.send.una < ack) && (ack <= c.send.max))) ||
              ((b3 && b4) && (¬ ((c.send.una < ack) && (ack <= c.send.max))))) k
          by_cases hrg : ((c.send.una < ack) && (ack <= c.send.max)) = true
          · obtain ⟨ack1, hack1, -⟩ := ok_of_spec (lift_seq_spec s3.send.una seg.ack (by rw [h3_snd]; exact huna_lt))
            let i4 : U64 := if s3.send.next < ack1 then ack1 else s3.send.next
            obtain ⟨s4, hs4, h4_st, h4_gen, h4_ends, h4_bnd, h4_op, h4_reop, h4_snd, h4_rcv, h4_ag,
                h4_cg, h4_rc, h4_rb, h4_sck, -, -, h4_now, h4_owes, -, h4_cm, h4_txb, h4_txm, -,
                h4_tp, h4_ttw, h4_ta, -, -, h4_tw⟩ :=
              syn_acked_spec bR bM eR eM
                { s3 with
                  state := .Established,
                  has_rx_ack_window := true,
                  last_rx_ack_window := seg.window,
                  send := { s3.send with
                    una := ack1, next := i4, window := i3,
                    wl1 := s3.recv.irs, wl2 := ack1, max_window := i3 } }
                seg (by rw [h3_rc]; exact hvalid) (by rw [h3_rtt]; exact hbnd)
            have hkept4 : (s4.recv.edge.val - s4.recv.next.val) + s4.agreed.send_mss.val ≤ U64.max := by
              rw [h4_rcv, h4_ag]; dsimp only
              rw [h3_ed]
              have hmax : U64.max = 18446744073709551615 := by rw [U64.max_eq]
              omega
            have hnxt4 : s4.recv.next.val + 65535 * 2 ^ 14 ≤ U64.max := by
              rw [h4_rcv]; dsimp only
              have hmax : U64.max = 18446744073709551615 := by rw [U64.max_eq]
              have : seg.seq.val < 2 ^ 32 := by scalar_tac
              omega
            obtain ⟨edge', hoff, -, hnxt_le_ed, -⟩ :=
              offer_window_spec bR bM eR eM lw { s4 with ack_owed := true, changed := true }
                (by rw [h4_rcv]; dsimp only; rw [h3_rb]; exact hbuf_le)
                (by rw [h4_ag]; exact h3_rs) hkept4 hnxt4
            let s5 : conn.Conn B E :=
              { s4 with ack_owed := true, changed := true, recv := { s4.recv with edge := edge' } }
            have hs5_props :
                s5.state = .Established ∧ s5.ack_owed = true ∧ s5.owes = true ∧
                s5.generation = c.generation ∧ s5.ends = c.ends ∧ s5.bound = c.bound ∧
                s5.opened = c.opened ∧ s5.reopen = c.reopen ∧ s5.now = c.now ∧
                s5.tx_base_sum = c.tx_base_sum ∧ s5.tx_max_len = c.tx_max_len ∧
                s5.rtt_config = c.rtt_config ∧ (RttProofs.tcp s5.rtt).Bounded ∧
                s5.send.iss = c.send.iss ∧ s5.send.max = c.send.max ∧
                s5.send.window.val = seg.window.val ∧ s5.send.fin = c.send.fin ∧
                s5.send.buffer = c.send.buffer ∧
                s5.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
                s5.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
                s5.recv.next.val ≤ s5.recv.edge.val ∧
                s5.recv.buffer = c.recv.buffer ∧ s5.recv.early = c.recv.early ∧
                s5.recv.fin = c.recv.fin ∧ s5.sacked = c.sacked ∧
                s5.agreed.send_mss.val ≤ 1460 ∧
                s5.agreed.send_shift.val ≤ 14 ∧ s5.agreed.receive_shift.val ≤ 14 ∧
                s5.congestion.mss = s5.agreed.send_mss ∧ s5.congestion.recover = c.send.iss ∧
                s5.congestion.recovery = .None ∧
                s5.timers.persist = c.timers.persist ∧ s5.timers.time_wait = c.timers.time_wait ∧
                s5.timers.ack = c.timers.ack ∧
                s5.timers.wake.val =
                  min s5.timers.retransmit.val (min s5.timers.persist.val
                    (min s5.timers.time_wait.val (min s5.timers.ack.val s5.timers.idle.val))) ∧
                (s5.cold_mask.val &&& conn.COLD_DEFERRED.val) =
                  (c.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
              ⟨h4_st, rfl, h4_owes.trans h3_owes, h4_gen.trans h3_gen, h4_ends.trans h3_ends,
                h4_bnd.trans h3_bnd, h4_op.trans h3_op, h4_reop.trans h3_reop, h4_now.trans h3_now,
                h4_txb.trans h3_txb, h4_txm.trans h3_txm, h4_rc.trans h3_rc, h4_rb,
                by rw [h4_snd]; dsimp only; rw [h3_snd], by rw [h4_snd]; dsimp only; rw [h3_snd],
                by rw [h4_snd]; dsimp only; rw [hi3_eq, hwn], by rw [h4_snd]; dsimp only; rw [h3_snd],
                by rw [h4_snd]; dsimp only; rw [h3_snd],
                by dsimp only [s5]; rw [h4_rcv]; exact h3_irs,
                by dsimp only [s5]; rw [h4_rcv]; exact h3_nxt,
                hnxt_le_ed,
                by dsimp only [s5]; rw [h4_rcv]; exact h3_rb,
                by dsimp only [s5]; rw [h4_rcv]; exact h3_re,
                by dsimp only [s5]; rw [h4_rcv]; exact h3_rf,
                h4_sck.trans h3_sck, by rw [h4_ag]; exact h3_smss, by rw [h4_ag]; exact h3_ss,
                by rw [h4_ag]; exact h3_rs, by rw [h4_cg, h4_ag]; exact h3_cgm,
                by rw [h4_cg]; exact h3_cgr, by rw [h4_cg]; exact h3_cgry,
                h4_tp.trans h3_tp, h4_ttw.trans h3_ttw, h4_ta.trans h3_ta, h4_tw, h4_cm.trans h3_cd⟩
            obtain ⟨b5, hb5, hb5_t, hb5_f⟩ := has_ok seg.flags arrive.URG
            obtain ⟨b6, hb6, hb6_t, hb6_f⟩ := has_ok seg.flags arrive.FIN
            have hb5_eq : b5 = ((seg.flags &&& arrive.URG) != 0#u8) := by
              unfold arrive.has at hb5; simp only [lift, bind_ok] at hb5
              exact (TcpLayerScoreboard.ok_inj hb5).symm
            have hb6_eq : b6 = ((seg.flags &&& arrive.FIN) != 0#u8) := by
              unfold arrive.has at hb6; simp only [lift, bind_ok] at hb6
              exact (TcpLayerScoreboard.ok_inj hb6).symm
            by_cases hcond : ((((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
                ((seg.flags &&& arrive.FIN) != 0#u8)) = true
            · obtain ⟨s6, hs6⟩ := htext hcond s5 h4_st
              have hk_eq : k s3 i3 = ok (.None, s6) := by
                dsimp only [k]; simp only [hrg, ↓reduceIte]
                rw [hack1, bind_ok, bind_eq_ok (v := i4) (by dsimp only [i4]; split <;> rfl)]
                rw [hs4, bind_ok, hoff, bind_ok, hb5, bind_ok, hb6, bind_ok]
                rw [hb5_eq, hb6_eq]; simp only [hcond, ↓reduceIte]
                change Std.bind (arrive.Conn.arrive_text bR bM eR eM s5 seg bytes) _ = ok (arrive.Reply.None, s6)
                rw [hs6, bind_ok]
              refine ⟨.None, s6, hs3_eq.trans hk_eq, Or.inr (Or.inr (Or.inl ⟨rfl, s5, ?_, hs5_props⟩))⟩
              simp only [hcond, ↓reduceIte]; exact hs6
            · have hk_eq : k s3 i3 = ok (.None, s5) := by
                dsimp only [k]; simp only [hrg, ↓reduceIte]
                rw [hack1, bind_ok, bind_eq_ok (v := i4) (by dsimp only [i4]; split <;> rfl)]
                rw [hs4, bind_ok, hoff, bind_ok, hb5, bind_ok, hb6, bind_ok]
                rw [hb5_eq, hb6_eq]; simp only [hcond, ↓reduceIte]; rfl
              refine ⟨.None, s5, hs3_eq.trans hk_eq, Or.inr (Or.inr (Or.inl ⟨rfl, s5, ?_, hs5_props⟩))⟩
              simp only [hcond, ↓reduceIte]; rfl
          · obtain ⟨m4, hm4, hcd4⟩ := refresh_cold_mask_spec bR bM eR eM
              { s3 with
                state := conn.State.SynReceived,
                send := { s3.send with window := i3, wl1 := s3.recv.irs, max_window := i3 },
                send_cold := { s3.send_cold with crossing_ts_offer := crossingOffer s3 } }
            obtain ⟨i5, hi5, -⟩ := ok_of_spec
              (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.ack) (by scalar_tac))
            have hcd4_v : (m4.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
              have h1 := congrArg UScalar.val hcd4
              simp only [UScalar.val_and] at h1
              exact h1.trans h3_cd
            have hk_eq : k s3 i3 = ok (.None,
                { s3 with
                  state := conn.State.SynReceived, ack_owed := true, cold_mask := m4,
                  send := { s3.send with
                    next := s3.send.iss, window := i3,
                    wl1 := s3.recv.irs, wl2 := i5, max_window := i3 },
                  send_cold := { s3.send_cold with crossing_ts_offer := crossingOffer s3 } }) := by
              dsimp only [k]
              simp only [hrg, Bool.false_eq_true, ↓reduceIte, crossing_offer_check,
                uncurry_apply_pair, hm4, lift, bind_ok, hi5]
            refine ⟨.None, _, hs3_eq.trans hk_eq,
              Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h3_owes, h3_gen, h3_ends, h3_bnd, h3_op,
                h3_reop, h3_now, h3_txb, h3_txm, h3_rc, by rw [h3_rtt]; exact hbnd,
                by dsimp only; rw [h3_snd], by dsimp only; rw [h3_snd],
                by dsimp only; rw [h3_snd], by dsimp only; rw [h3_snd],
                by rw [hi3_eq, hwn], by dsimp only; rw [h3_snd], by dsimp only; rw [h3_snd],
                h3_irs, h3_nxt, h3_ed, h3_rb, h3_re, h3_rf, h3_sck,
                h3_smss, h3_ss, h3_rs, h3_cgm, h3_cgr, h3_cgry, h3_tr, h3_tp, h3_ttw, h3_ta,
                h3_rep, hcd4_v⟩))⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    obtain ⟨br, hbr, -, -⟩ := has_ok seg.flags arrive.RST
    rw [hbr, bind_ok]
    cases br with
    | true =>
      simp only [↓reduceIte]
      exact ⟨.None, { c with owes := true }, rfl, Or.inl rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨bs, hbs, -, -⟩ := has_ok seg.flags arrive.SYN
      rw [hbs, bind_ok]
      cases bs with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨.None, { c with owes := true }, rfl, Or.inl rfl⟩
      | true =>
        simp only [↓reduceIte, hmss, bind_ok, hroom]
        let k : conn.Conn B E → U64 → Result (arrive.Reply × conn.Conn B E) := fun self3 i3 => do
          let (agreed, pending) ← crossingOfferCheck self3
          let self4 ← conn.Conn.refresh_cold_mask bR bM eR eM
            { self3 with
              state := conn.State.SynReceived, agreed := agreed,
              send := { self3.send with
                window := i3, wl1 := self3.recv.irs, max_window := i3 },
              send_cold := { self3.send_cold with crossing_ts_offer := pending } }
          let i4 ← lift (core.convert.num.FromU64U32.from seg.ack)
          let i5 ← seq.CYCLE + i4
          ok (arrive.Reply.None,
            { self4 with
              ack_owed := true,
              send := { self4.send with next := self4.send.iss, wl2 := i5 } })
        obtain ⟨s3, i3, hs3_eq, hi3_eq, h3_gen, h3_ends, h3_bnd, h3_op, h3_reop, h3_now, h3_owes,
            h3_txb, h3_txm, h3_snd, h3_rtt, h3_rc, h3_sck, h3_tr, h3_tp, h3_ttw, h3_ta, h3_rep,
            h3_irs, h3_nxt, h3_ed, h3_rb, h3_re, h3_rf, h3_smss, h3_ss, h3_rs, h3_cgm, h3_cgr,
            h3_cgry, h3_cd⟩ :=
          arrive_syn_sent_setup bR bM eR eM c mss ws sack_perm seg shift hshift (fun b3 b4 =>
            ((b3 && (¬ b4)) && false) || ((b3 && b4) && decide (¬ False))) k
        obtain ⟨m4, hm4, hcd4⟩ := refresh_cold_mask_spec bR bM eR eM
          { s3 with
            state := conn.State.SynReceived,
            send := { s3.send with window := i3, wl1 := s3.recv.irs, max_window := i3 },
                send_cold := { s3.send_cold with crossing_ts_offer := crossingOffer s3 } }
        obtain ⟨i5, hi5, -⟩ := ok_of_spec
          (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.ack) (by scalar_tac))
        have hcd4_v : (m4.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
          have h1 := congrArg UScalar.val hcd4
          simp only [UScalar.val_and] at h1
          exact h1.trans h3_cd
        have hk_eq : k s3 i3 = ok (.None,
            { s3 with
              state := conn.State.SynReceived, ack_owed := true, cold_mask := m4,
              send := { s3.send with
                next := s3.send.iss, window := i3,
                wl1 := s3.recv.irs, wl2 := i5, max_window := i3 },
                  send_cold := { s3.send_cold with crossing_ts_offer := crossingOffer s3 } }) := by
          dsimp only [k]
          simp only [crossing_offer_check, uncurry_apply_pair, hm4, lift, bind_ok, hi5]
        refine ⟨.None, _, hs3_eq.trans hk_eq,
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h3_owes, h3_gen, h3_ends, h3_bnd, h3_op,
            h3_reop, h3_now, h3_txb, h3_txm, h3_rc, by rw [h3_rtt]; exact hbnd,
            by dsimp only; rw [h3_snd], by dsimp only; rw [h3_snd],
            by dsimp only; rw [h3_snd], by dsimp only; rw [h3_snd],
            by rw [hi3_eq, hwn], by dsimp only; rw [h3_snd], by dsimp only; rw [h3_snd],
            h3_irs, h3_nxt, h3_ed, h3_rb, h3_re, h3_rf, h3_sck,
            h3_smss, h3_ss, h3_rs, h3_cgm, h3_cgr, h3_cgry, h3_tr, h3_tp, h3_ttw, h3_ta,
            h3_rep, hcd4_v⟩))⟩

theorem time_wait_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ b : Bool, conn.Conn.time_wait_due bR bM eR eM c now = ok b ∧
      (b = true ↔ c.state = .TimeWait ∧
        (seq.reached c.timers.time_wait now = ok true ∨
         (now = seq.FAR ∧ c.reopen.tw_at_far = true))) := by
  unfold conn.Conn.time_wait_due
  cases hst : c.state with
  | TimeWait =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨b1, hb1⟩ : ∃ b1 : Bool, seq.reached c.timers.time_wait now = ok b1 := by
      unfold seq.reached; exact ⟨_, rfl⟩
    rw [hb1, bind_ok]
    cases b1 with
    | true =>
      exact ⟨true, by simp, by simp [hb1]⟩
    | false =>
      refine ⟨(now = seq.FAR) && c.reopen.tw_at_far, by simp, ?_⟩
      simp [hb1]
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    exact ⟨false, by simp, by simp⟩

/-- Total specification of `Tcp.row_would_owe_reset` (2H: post-tick pure state check,
with `SynReceived` checking the RFC 5961 / H1 `[una - max_window, una]` duplicate-ACK range). -/
theorem row_would_owe_reset_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (at' : Usize) (seg : arrive.Seg)
    (huna : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok (some row) →
      row.send.una.val < 2 ^ 62)
    (hrow : ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok o) :
    ∃ b : Bool, Tcp.row_would_owe_reset mem s at' seg = ok b ∧
      (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok (some row) →
        b = true →
        (seg.flags &&& arrive.RST) = 0#u8 ∧
        (row.state = .Closed ∨
         (row.state = .Listen ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8) ∨
         (row.state = .SynSent ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8) ∨
         (row.state = .SynReceived ∧ (seg.flags &&& arrive.ACK) ≠ 0#u8))) ∧
      (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at' = ok (some row) →
        b = false →
        (seg.flags &&& arrive.RST) ≠ 0#u8 ∨
        (row.state ≠ .Closed ∧
         (row.state = .Listen → (seg.flags &&& arrive.ACK) = 0#u8) ∧
         (row.state = .SynSent → (seg.flags &&& arrive.ACK) ≠ 0#u8 →
           ∃ ack, seq.lift_seq row.send.una seg.ack = ok ack ∧
             ¬ (ack.val ≤ row.send.iss.val ∨ row.send.max.val < ack.val)) ∧
         (row.state = .SynReceived → (seg.flags &&& arrive.ACK) ≠ 0#u8 →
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
      cases hst : row.state with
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
