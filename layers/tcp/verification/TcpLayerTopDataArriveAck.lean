import TcpLayerTopDataArriveText
import RttProofs

/-! # Per-function `*_spec` lemmas for synchronized ACK, RTT, idle, and PAWS helpers

Total, invariant-independent per-function specifications for:
* `conn.Conn.rto_ms`, `conn.Conn.set_retransmit`, `conn.Conn.owe_challenge_ack`,
  `conn.Conn.enter_time_wait`
* `alive.Conn.idle_on`, `alive.Conn.user_timeout_deadline`, `alive.Conn.arm_idle`,
  `alive.Conn.idle_acked`, `alive.Conn.heard`
* `arrive.Conn.sample`, `arrive.Conn.sample_karn`, `arrive.Conn.sample_from_ack`
* `seq.lt32`, `arrive.Conn.paws_rejects_fields`, `arrive.Conn.paws_rejects`
* `arrive.Conn.time_wait_syn_freshness` (returns `none` when `state ≠ .TimeWait`)
* `arrive.Conn.after_ack` (all states)
* `arrive.Conn.arrive_reset` (synchronized states, `state ≠ .SynReceived`)

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveAck

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)

/-! ## Small named-projection eta helpers -/

private theorem conn_eta_stamps {B E : Type} (c : conn.Conn B E) (s : conn.Stamps)
    (h : c.agreed.stamps = s) : { c with agreed := { c.agreed with stamps := s } } = c := by
  subst h; rfl

private theorem u32_max_eq : UScalar.max .U32 = 2 ^ 32 - 1 := by
  simp only [UScalar.max, UScalar.size, UScalarTy.numBits]

private theorem u128_cast_u64_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hlt : x.val < 2 ^ 64 := x.bv.isLt
  have hsz : UScalarTy.U128.numBits = 128 := rfl
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_cast_u128_val (x : U128) (hx : x.val ≤ U64.max) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hm : U64.max = 2 ^ 64 - 1 := by simp only [U64.max_def, U64.numBits, UScalarTy.numBits]
  have hsz : UScalarTy.U64.numBits = 64 := rfl
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## `conn.Conn.{rto_ms, set_retransmit, owe_challenge_ack, enter_time_wait}` -/

theorem conn_rto_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ r : U64, conn.Conn.rto_ms bR bM eR eM c = ok r ∧
      r.val = min c.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms fictionet_core.rtt.Tcp.impl.rto
  simp only [lift, bind_ok]
  have hfar : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := u128_cast_u64_val seq.FAR
  have hfar_le : seq.FAR.val ≤ U64.max := by
    have hlt : seq.FAR.val < 2 ^ 64 := seq.FAR.bv.isLt
    have hm : U64.max = 2 ^ 64 - 1 := by simp only [U64.max_def, U64.numBits, UScalarTy.numBits]
    omega
  by_cases hgt : c.rtt.rto > UScalar.cast .U128 seq.FAR
  · have hgtv : seq.FAR.val < c.rtt.rto.val := by
      have : (UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val := hgt
      omega
    simp only [hgt, ↓reduceIte]
    exact ⟨seq.FAR, rfl, by omega⟩
  · have hlev : c.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ (UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val := hgt
      omega
    simp only [hgt, ↓reduceIte]
    exact ⟨UScalar.cast .U64 c.rtt.rto, rfl, by rw [u64_cast_u128_val c.rtt.rto (by omega)]; omega⟩

theorem conn_set_retransmit_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∃ t, conn.Conn.set_retransmit bR bM eR eM c at_ = ok { c with timers := t } ∧
      t.retransmit = at_ ∧
      t.ack = c.timers.ack ∧
      t.time_wait = c.timers.time_wait ∧
      t.persist = c.timers.persist ∧
      t.idle = c.timers.idle ∧
      t.wake.val =
        min at_.val (min c.timers.ack.val (min c.timers.time_wait.val (min c.timers.persist.val c.timers.idle.val))) := by
  unfold conn.Conn.set_retransmit
  obtain ⟨t, ht, hteq, hwake⟩ := timers_settle_spec { c.timers with retransmit := at_ }
  rw [ht, bind_ok]
  exact ⟨t, rfl, by rw [hteq], by rw [hteq], by rw [hteq], by rw [hteq], by rw [hteq], hwake⟩

theorem conn_owe_challenge_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', conn.Conn.owe_challenge_ack bR bM eR eM c = ok c' ∧
      c' = { c with ack_owed := c'.ack_owed, challenge := c'.challenge } ∧
      (c.ack_owed = true → c'.ack_owed = true) := by
  unfold conn.Conn.owe_challenge_ack
  obtain ⟨diff, hdiff, -⟩ := ok_of_spec (sub0_spec c.now c.challenge.window_ms)
  rw [hdiff, bind_ok]
  have hpair : ∃ p : U64 × U32,
      (if (c.challenge.count = 0#u32) || (diff >= c.challenge.interval_ms)
       then ok (c.now, 0#u32)
       else ok (c.challenge.window_ms, c.challenge.count)) = ok p := by
    by_cases hc : (c.challenge.count = 0#u32) || (diff >= c.challenge.interval_ms)
    · simp only [hc, ↓reduceIte]; exact ⟨(c.now, 0#u32), rfl⟩
    · simp only [hc, ↓reduceIte]; exact ⟨(c.challenge.window_ms, c.challenge.count), rfl⟩
  obtain ⟨⟨i1, i2⟩, hpair_eq⟩ := hpair
  simp only [hpair_eq, bind_ok, uncurry_apply_pair]
  by_cases hlt : i2 < c.challenge.limit
  · have hltv : i2.val < c.challenge.limit.val := hlt
    have hlim : c.challenge.limit.val < 2 ^ 32 := c.challenge.limit.bv.isLt
    have h1v : (1#u32).val = 1 := rfl
    obtain ⟨i3, hi3, -⟩ := ok_of_spec (UScalar.add_spec (x := i2) (y := 1#u32) (by rw [u32_max_eq]; omega))
    simp only [hlt, hi3, ↓reduceIte, bind_ok]
    exact ⟨{ c with ack_owed := true, challenge := { c.challenge with window_ms := i1, count := i3 } },
      rfl, rfl, fun _ => rfl⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨{ c with challenge := { c.challenge with window_ms := i1, count := i2 } },
      rfl, rfl, fun h => h⟩

theorem conn_enter_time_wait_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ t, conn.Conn.enter_time_wait bR bM eR eM c now =
        ok { c with
          state := .TimeWait, changed := true, timers := t,
          keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
          reopen := { c.reopen with tw_at_far := decide (now.val + 240000 = seq.FAR.val) } } ∧
      t.retransmit = seq.FAR ∧
      t.ack = seq.FAR ∧
      t.persist = seq.FAR ∧
      t.idle = seq.FAR ∧
      t.time_wait.val = min (now.val + 240000) U64.max ∧
      t.wake = t.time_wait := by
  unfold conn.Conn.enter_time_wait
  have hmsl : conn.MSL_MS.val = 120000 := by unfold conn.MSL_MS; decide
  have h2 : (2#u64).val = 2 := rfl
  have hmax64 : U64.max = 2 ^ 64 - 1 := by simp only [U64.max_def, U64.numBits, UScalarTy.numBits]
  have hfar_max : seq.FAR.val = U64.max := by
    unfold seq.FAR; simp only [U64.max_def, U64.numBits, UScalarTy.numBits]; decide
  obtain ⟨m2, hm2, hm2v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := conn.MSL_MS) (by
    rw [h2, hmsl, u64_max_eq]; omega))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := m2) (by
    rw [hfar_max, hmax64, hm2v, h2, hmsl]; omega))
  rw [hm2, bind_ok]
  simp only [lift, bind_ok]
  rw [hi2, bind_ok]
  set tw := core.num.U64.saturating_add now m2
  obtain ⟨t, ht, hteq, hwake⟩ := timers_settle_spec { conn.Timers.NONE with time_wait := tw }
  dsimp only at hwake
  rw [ht, bind_ok]
  have hnone_ret : conn.Timers.NONE.retransmit = seq.FAR := by unfold conn.Timers.NONE; rfl
  have hnone_ack : conn.Timers.NONE.ack = seq.FAR := by unfold conn.Timers.NONE; rfl
  have hnone_pers : conn.Timers.NONE.persist = seq.FAR := by unfold conn.Timers.NONE; rfl
  have hnone_idle : conn.Timers.NONE.idle = seq.FAR := by unfold conn.Timers.NONE; rfl
  have htw_le : tw.val ≤ U64.max := by
    have hlt : tw.val < 2 ^ 64 := tw.bv.isLt
    rw [hmax64]; omega
  have htw_val : tw.val = min (now.val + 240000) U64.max := by
    show (core.num.U64.saturating_add now m2).val = min (now.val + 240000) U64.max
    rw [core.num.U64.saturating_add_val_eq]
    have hm : UScalar.max .U64 = U64.max := by rw [u64_max_eq, hmax64]
    rw [hm, hm2v, h2, hmsl]; omega
  have htw_far : (decide (now = i2)) = decide (now.val + 240000 = seq.FAR.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hi2_eq : i2.val = seq.FAR.val - 240000 := by rw [hi2v.1, hm2v, h2, hmsl]
    have hfar_ge : 240000 ≤ seq.FAR.val := by rw [hfar_max, hmax64]; omega
    constructor
    · intro heq; subst heq; omega
    · intro hval; exact UScalar.eq_of_val_eq (by omega)
  have ht_tw : t.time_wait = tw := by rw [hteq]
  refine ⟨t, by simp [htw_far], by rw [hteq]; exact hnone_ret, by rw [hteq]; exact hnone_ack,
    by rw [hteq]; exact hnone_pers, by rw [hteq]; exact hnone_idle,
    by rw [ht_tw]; exact htw_val, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [hwake, hnone_ret, hnone_ack, hnone_pers, hnone_idle, hfar_max, ht_tw]
  omega

/-! ## `alive.Conn.{idle_on, user_timeout_deadline, arm_idle, idle_acked, heard}` -/

theorem alive_idle_on_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    alive.Conn.idle_on bR bM eR eM c =
      ok (match c.idle with | .Off => false | .On => true) := by
  unfold alive.Conn.idle_on
  cases c.idle <;> rfl

private theorem max64_ok (a b : U64) : ∃ m : U64, seq.max64 a b = ok m := by
  unfold seq.max64; split <;> exact ⟨_, rfl⟩

theorem alive_user_timeout_deadline_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ d : U64, alive.Conn.user_timeout_deadline bR bM eR eM c = ok d ∧
      (c.user_timeout_ms = seq.FAR → d = seq.FAR) := by
  unfold alive.Conn.user_timeout_deadline
  by_cases hfar : c.user_timeout_ms = seq.FAR
  · simp only [hfar, ↓reduceIte]
    exact ⟨seq.FAR, rfl, fun _ => rfl⟩
  · simp only [hfar, ↓reduceIte]
    cases hst : c.state <;> simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
    case Closed | Listen | TimeWait => exact ⟨seq.FAR, rfl, False.elim⟩
    all_goals
      cases c.probe_answered <;> simp only [bind_ok]
      all_goals
        split
        · exact ⟨seq.FAR, rfl, False.elim⟩
        · split
          · exact ⟨_, rfl, False.elim⟩
          · split
            · simp only [lift, bind_ok]
              obtain ⟨r, hr, -⟩ := conn_rto_ms_spec bR bM eR eM c
              rw [hr, bind_ok]
              obtain ⟨m, hm⟩ := max64_ok _ _
              exact ⟨m, hm, False.elim⟩
            · exact ⟨seq.FAR, rfl, False.elim⟩

theorem alive_arm_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ t ka ut, alive.Conn.arm_idle bR bM eR eM c =
        ok { c with timers := t, keep_alive_at := ka, user_timeout_at := ut } ∧
      t.retransmit = c.timers.retransmit ∧
      t.ack = c.timers.ack ∧
      t.time_wait = c.timers.time_wait ∧
      t.persist = c.timers.persist ∧
      t.idle.val = min ka.val ut.val ∧
      t.wake.val =
        min c.timers.retransmit.val
          (min c.timers.ack.val (min c.timers.time_wait.val (min c.timers.persist.val t.idle.val))) ∧
      (c.keep_alive_ms = seq.FAR → ka = seq.FAR) ∧
      (c.user_timeout_ms = seq.FAR → ut = seq.FAR) := by
  unfold alive.Conn.arm_idle
  have hbody : ∀ (s : conn.State) (elig : Bool), c.state = s →
      ∃ t ka ut, (do
        let keep_alive ←
          if ((c.keep_alive_ms = seq.FAR) || (¬ elig)) || (c.send.max != c.send.una)
          then ok seq.FAR
          else do
            let by_idle ← lift (core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms)
            if c.probes_unanswered > 0#u8 then
              let i ← conn.Conn.rto_ms bR bM eR eM { c with state := s }
              let i1 ← lift (core.num.U64.saturating_add c.keep_alive_from i)
              seq.max64 by_idle i1
            else ok by_idle
        let b ← match c.keep_alive_owed with | .No => ok false | .Owed => ok true
        let keep_alive1 ← if b then ok seq.FAR else ok keep_alive
        let i ← alive.Conn.user_timeout_deadline bR bM eR eM
          { c with state := s, keep_alive_at := keep_alive1 }
        let i1 ← seq.min64 keep_alive1 i
        let t ← conn.Timers.settle { c.timers with idle := i1 }
        ok { c with state := s, timers := t, keep_alive_at := keep_alive1, user_timeout_at := i }) =
        ok { c with state := s, timers := t, keep_alive_at := ka, user_timeout_at := ut } ∧
      t.retransmit = c.timers.retransmit ∧
      t.ack = c.timers.ack ∧
      t.time_wait = c.timers.time_wait ∧
      t.persist = c.timers.persist ∧
      t.idle.val = min ka.val ut.val ∧
      t.wake.val =
        min c.timers.retransmit.val
          (min c.timers.ack.val (min c.timers.time_wait.val (min c.timers.persist.val t.idle.val))) ∧
      (c.keep_alive_ms = seq.FAR → ka = seq.FAR) ∧
      (c.user_timeout_ms = seq.FAR → ut = seq.FAR) := by
    intro s elig _hs
    have hka0 : ∃ ka0 : U64,
        (if ((c.keep_alive_ms = seq.FAR) || (¬ elig)) || (c.send.max != c.send.una)
         then ok seq.FAR
         else do
           let by_idle ← lift (core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms)
           if c.probes_unanswered > 0#u8 then
             let i ← conn.Conn.rto_ms bR bM eR eM { c with state := s }
             let i1 ← lift (core.num.U64.saturating_add c.keep_alive_from i)
             seq.max64 by_idle i1
           else ok by_idle) = ok ka0 ∧
        (c.keep_alive_ms = seq.FAR → ka0 = seq.FAR) := by
      by_cases hc : ((c.keep_alive_ms = seq.FAR) || (¬ elig)) || (c.send.max != c.send.una)
      · simp only [hc, ↓reduceIte]; exact ⟨seq.FAR, rfl, fun _ => rfl⟩
      · simp only [hc, ↓reduceIte, lift, bind_ok]
        have hne_far : c.keep_alive_ms ≠ seq.FAR := fun hfar => by
          simp only [hfar, decide_true, Bool.true_or] at hc; exact hc trivial
        by_cases hp : c.probes_unanswered > 0#u8
        · simp only [hp, ↓reduceIte]
          obtain ⟨r, hr, -⟩ := conn_rto_ms_spec bR bM eR eM { c with state := s }
          rw [hr, bind_ok]
          obtain ⟨m, hm⟩ := max64_ok _ _
          exact ⟨m, hm, fun hfar => absurd hfar hne_far⟩
        · simp only [hp, ↓reduceIte]
          exact ⟨_, rfl, fun hfar => absurd hfar hne_far⟩
    obtain ⟨ka0, hka0_eq, hka0_far⟩ := hka0
    have hka1 : ∃ ka1 : U64,
        (do let b ← match c.keep_alive_owed with | .No => ok false | .Owed => ok true
            if b then ok seq.FAR else ok ka0) = ok ka1 ∧
        (c.keep_alive_ms = seq.FAR → ka1 = seq.FAR) := by
      cases c.keep_alive_owed
      · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨ka0, rfl, hka0_far⟩
      · simp only [bind_ok, ↓reduceIte]; exact ⟨seq.FAR, rfl, fun _ => rfl⟩
    obtain ⟨ka1, hka1_eq, hka1_far⟩ := hka1
    obtain ⟨ut, hut, hut_far⟩ := alive_user_timeout_deadline_spec bR bM eR eM
      { c with state := s, keep_alive_at := ka1 }
    obtain ⟨i1, hi1, hi1v⟩ := min64_spec ka1 ut
    obtain ⟨t, ht, hteq, hwake⟩ := timers_settle_spec { c.timers with idle := i1 }
    have htidle : t.idle = i1 := by rw [hteq]
    refine ⟨t, ka1, ut, ?_, by rw [hteq], by rw [hteq], by rw [hteq], by rw [hteq],
      by rw [htidle]; exact hi1v, by rw [hwake, htidle], hka1_far, hut_far⟩
    rw [hka0_eq, bind_ok]
    cases hk : c.keep_alive_owed <;>
      simp only [hk, bind_ok, Bool.false_eq_true, ↓reduceIte] at hka1_eq hut ⊢
    · obtain rfl := ok_inj hka1_eq
      rw [hut, bind_ok, hi1, bind_ok, ht, bind_ok]
    · obtain rfl := ok_inj hka1_eq
      rw [hut, bind_ok, hi1, bind_ok, ht, bind_ok]
  cases hst : c.state <;> simp only [bind_ok, uncurry_apply_pair] <;> exact hbody _ _ hst

/-- A zero-window ACK restarts the stall and clears the probe clock, the
retransmission count, and the advice marker. Pending advice stays queued. -/
theorem alive_zwp_acked_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', alive.Conn.zwp_acked bR bM eR eM c = ok c' ∧
      c' = { c with
        cold_mask := c'.cold_mask
        probe_answered := if c.retrans.probe_seen then .Yes else c.probe_answered
        outstanding_since := c.now
        retrans := { c.retrans with
          una_since := c.now
          probe_since := seq.FAR
          retransmissions := 0#u8
          r1_advised := false } } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' := by
  unfold alive.Conn.zwp_acked
  let a : conn.Answered := if c.retrans.probe_seen then .Yes else c.probe_answered
  have ha : (if c.retrans.probe_seen = true then ok conn.Answered.Yes else ok c.probe_answered) = ok a := by
    cases h : c.retrans.probe_seen <;> simp [a, h]
  obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM
    { c with
      probe_answered := a
      outstanding_since := c.now
      retrans := { c.retrans with
        una_since := c.now
        probe_since := seq.FAR
        retransmissions := 0#u8
        r1_advised := false } }
  rw [ha, bind_ok]
  exact ⟨c', hc', hc'eq, hdef, refresh_cold_mask_sound bR bM eR eM _ c' hc'⟩

theorem alive_zwp_acked_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', alive.Conn.zwp_acked bR bM eR eM c = ok c' ∧
      c' = { c with
        cold_mask := c'.cold_mask
        probe_answered := c'.probe_answered
        outstanding_since := c'.outstanding_since
        retrans := c'.retrans } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      ColdMaskSound c' := by
  obtain ⟨c', hc', heq, hdef, hs⟩ := alive_zwp_acked_readback bR bM eR eM c
  refine ⟨c', hc', ?_, hdef, ?_, hs⟩
  · rw [heq]
  · rw [heq]

theorem alive_heard_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ c', alive.Conn.heard bR bM eR eM c now = ok c' ∧
      c' = { c with
        keep_alive_owed := c'.keep_alive_owed
        probes_unanswered := c'.probes_unanswered
        last_heard := c'.last_heard
        keep_alive_from := c'.keep_alive_from
        timers := c'.timers
        keep_alive_at := c'.keep_alive_at
        user_timeout_at := c'.user_timeout_at } ∧
      c'.timers.retransmit = c.timers.retransmit ∧
      c'.timers.ack = c.timers.ack ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist := by
  unfold alive.Conn.heard
  rw [alive_idle_on_spec, bind_ok]
  cases hi : c.idle
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hci : { c with idle := .Off } = c := by rw [← hi]
    exact ⟨c, rfl, hci.symm, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    obtain ⟨t, ka, ut, harm, hret, hack, htw, hper, -, -, -, -⟩ :=
      alive_arm_idle_spec bR bM eR eM
        { c with idle := .On, keep_alive_owed := .No, probes_unanswered := 0#u8, last_heard := now, keep_alive_from := now }
    exact ⟨_, harm, rfl, hret, hack, htw, hper⟩

theorem alive_heard_wake_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ c', alive.Conn.heard bR bM eR eM c now = ok c' ∧
      c' = { c with
        keep_alive_owed := c'.keep_alive_owed
        probes_unanswered := c'.probes_unanswered
        last_heard := c'.last_heard
        keep_alive_from := c'.keep_alive_from
        timers := c'.timers
        keep_alive_at := c'.keep_alive_at
        user_timeout_at := c'.user_timeout_at } ∧
      c'.timers.retransmit = c.timers.retransmit ∧
      c'.timers.ack = c.timers.ack ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧
      (c'.timers.wake.val =
        min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c.timers) := by
  unfold alive.Conn.heard
  rw [alive_idle_on_spec, bind_ok]
  cases hi : c.idle
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hci : { c with idle := .Off } = c := by rw [← hi]
    exact ⟨c, rfl, hci.symm, rfl, rfl, rfl, rfl, Or.inr rfl⟩
  · simp only [↓reduceIte]
    obtain ⟨t, ka, ut, harm, hret, hack, htw, hper, -, hwake, -, -⟩ :=
      alive_arm_idle_spec bR bM eR eM
        { c with idle := .On, keep_alive_owed := .No, probes_unanswered := 0#u8, last_heard := now, keep_alive_from := now }
    exact ⟨_, harm, rfl, hret, hack, htw, hper,
      Or.inl (by show t.wake.val = _; rw [hret, hack, htw, hper]; exact hwake)⟩

/-! ## `arrive.Conn.{sample, sample_karn, sample_from_ack}` -/

theorem conn_tx_tsval_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ ts : U32, conn.Conn.tx_tsval bR bM eR eM c = ok ts := by
  unfold conn.Conn.tx_tsval seq.wire
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem arrive_sample_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (echo : U32)
    (hcfg : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ rtt', arrive.Conn.sample bR bM eR eM c echo = ok { c with rtt := rtt' } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample
  obtain ⟨ts, hts⟩ := conn_tx_tsval_spec bR bM eR eM c
  rw [hts, bind_ok]
  simp only [lift, bind_ok]
  set r := core.num.U32.wrapping_sub ts echo
  by_cases hge : r >= 2147483648#u32
  · simp only [hge, ↓reduceIte]
    exact ⟨c.rtt, rfl, hbnd⟩
  · simp only [hge, ↓reduceIte]
    let obs : fictionet_core.rtt.TcpSample :=
      { sent_at := 0#u64, acknowledged_at := core.convert.num.FromU64U32.from r,
        retransmitted := false, timestamp_disambiguated := true }
    obtain ⟨t, ht, htb⟩ := ok_of_spec ((RttProofs.tcp_bounds c.rtt_config hcfg).2.1 c.rtt obs hbnd)
    rw [ht, bind_ok]
    exact ⟨t, rfl, htb⟩

theorem arrive_sample_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hcfg : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ rtt', arrive.Conn.sample_karn bR bM eR eM c =
        ok { c with rtt := rtt', karn := { c.karn with active := false } } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample_karn
  by_cases hlt : c.now < c.karn.sent_at
  · simp only [hlt, ↓reduceIte]
    exact ⟨c.rtt, rfl, hbnd⟩
  · simp only [hlt, ↓reduceIte]
    let obs : fictionet_core.rtt.TcpSample :=
      { sent_at := c.karn.sent_at, acknowledged_at := c.now, retransmitted := false, timestamp_disambiguated := false }
    obtain ⟨t, ht, htb⟩ := ok_of_spec ((RttProofs.tcp_bounds c.rtt_config hcfg).2.1 c.rtt obs hbnd)
    rw [ht, bind_ok]
    exact ⟨t, rfl, htb⟩

theorem arrive_sample_from_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (hcfg : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded) :
    ∃ rtt' ka, arrive.Conn.sample_from_ack bR bM eR eM c stamps ack =
        ok { c with rtt := rtt', karn := { c.karn with active := ka } } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample_from_ack
  cases hst : c.agreed.stamps with
  | Off =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have heta := conn_eta_stamps c .Off hst
    rw [heta]
    by_cases hk : c.karn.active && decide (ack >= c.karn.seq)
    · simp only [hk, ↓reduceIte]
      obtain ⟨t, ht, htb⟩ := arrive_sample_karn_spec bR bM eR eM c hcfg hbnd
      exact ⟨t, false, ht, htb⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨c.rtt, c.karn.active, rfl, hbnd⟩
  | On =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    have heta := conn_eta_stamps c .On hst
    cases stamps with
    | none =>
      refine ⟨c.rtt, false, ?_, hbnd⟩
      rw [← heta]
    | some p =>
      obtain ⟨t, ht, htb⟩ := arrive_sample_spec bR bM eR eM
        { c with karn := { c.karn with active := false } } p.2 hcfg hbnd
      refine ⟨t, false, ?_, htb⟩
      have harg : { c with agreed := { c.agreed with stamps := .On }, karn := { c.karn with active := false } } =
          { c with karn := { c.karn with active := false } } := by
        have := congrArg (fun x : conn.Conn B E => { x with karn := { c.karn with active := false } }) heta
        exact this
      rw [harg]
      exact ht

/-! ## `seq.lt32`, `paws_rejects_fields`, `paws_rejects`, `time_wait_syn_freshness` -/

theorem seq_lt32_spec (s t : U32) :
    ∃ b : Bool, seq.lt32 s t = ok b := by
  unfold seq.lt32
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem arrive_paws_rejects_fields_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (stamps : Option (U32 × U32)) :
    ∃ b : Bool, arrive.Conn.paws_rejects_fields bR bM eR eM c flags stamps = ok b := by
  unfold arrive.Conn.paws_rejects_fields
  rw [arrive_has_spec, bind_ok]
  by_cases hrst : ((flags &&& arrive.RST) != 0#u8) = true
  · simp only [hrst, ↓reduceIte]; exact ⟨false, rfl⟩
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte]
    cases c.agreed.stamps
    · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨false, rfl⟩
    · simp only [bind_ok, ↓reduceIte]
      cases stamps with
      | none => exact ⟨false, rfl⟩
      | some p =>
        rcases p with ⟨val, echo⟩
        change ∃ b, (do
          let b2 ← seq.lt32 val c.ts_recent
          if b2 then do
            let i ← seq.sub0 c.now c.recv_cold.ts_recent_at
            let i1 ← arrive.TS_IDLE_LIMIT_MS
            ok (i <= i1)
          else ok false) = ok b
        obtain ⟨b2, hb2⟩ := seq_lt32_spec val c.ts_recent
        rw [hb2, bind_ok]
        cases b2 with
        | false => exact ⟨false, rfl⟩
        | true =>
          obtain ⟨d, hd, -⟩ := ok_of_spec (sub0_spec c.now c.recv_cold.ts_recent_at)
          simp only [↓reduceIte, hd, TcpLayerArrive.ts_idle_limit_ms_eq, bind_ok]
          exact ⟨_, rfl⟩

theorem arrive_paws_rejects_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) :
    ∃ b : Bool, arrive.Conn.paws_rejects bR bM eR eM c seg = ok b :=
  arrive_paws_rejects_fields_spec bR bM eR eM c seg.flags seg.stamps

theorem arrive_time_wait_syn_freshness_ne {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (hne : c.state ≠ .TimeWait) :
    arrive.Conn.time_wait_syn_freshness bR bM eR eM c seg = ok none := by
  unfold arrive.Conn.time_wait_syn_freshness
  cases hst : c.state with
  | TimeWait => exact absurd hst hne
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-! ## `arrive.Conn.after_ack` and `arrive.Conn.arrive_reset` -/

theorem arrive_after_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ st c', arrive.Conn.after_ack bR bM eR eM c = ok (st, c') ∧
      (st = .Go ∨ st = .Drop) ∧
      c'.send.buffer = c.send.buffer ∧
      c'.recv.buffer = c.recv.buffer ∧
      c'.recv.early = c.recv.early ∧
      c'.sacked = c.sacked ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.now = c.now := by
  unfold arrive.Conn.after_ack
  cases hf : c.send.fin with
  | None =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact ⟨.Go, _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Queued =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact ⟨.Go, _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Sent at_ =>
    simp only [bind_ok, uncurry_apply_pair]
    by_cases hgt : c.send.una > at_
    · simp only [hgt, ↓reduceIte]
      cases hst : c.state with
      | FinWait1 =>
        rw [alive_idle_on_spec, bind_ok]
        cases hi : c.idle
        · simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨.Go, _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [decide_true, ↓reduceIte]
          obtain ⟨t, ka, ut, harm, -⟩ :=
            alive_arm_idle_spec bR bM eR eM
              { c with state := .FinWait2, idle := .On, send := { c.send with fin := .Sent at_ } }
          rw [harm, bind_ok]
          exact ⟨.Go, _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Closing =>
        obtain ⟨t, htw, -⟩ := conn_enter_time_wait_spec bR bM eR eM
          { c with state := .Closing, send := { c.send with fin := .Sent at_ } } c.now
        rw [htw, bind_ok]
        exact ⟨.Go, _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | LastAck =>
        obtain ⟨c1, hc1, hc1eq, -⟩ := arrive_close_row_spec bR bM eR eM
          { c with state := .LastAck, send := { c.send with fin := .Sent at_ },
                   reports := { c.reports with close := .Normal, pending := true } }
        rw [hc1, bind_ok]
        exact ⟨.Drop, c1, rfl, Or.inr rfl, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
          by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]⟩
      | Closed | Listen | SynSent | SynReceived | Established | FinWait2 | CloseWait | TimeWait =>
        exact ⟨.Go, _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hgt, ↓reduceIte]
      exact ⟨.Go, _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem arrive_reset_check_sync_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sequence : U32)
    (hne : c.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send.buffer) (hwf_rx : RingWf lwB c.recv.buffer)
    (hnext_lt : c.recv.next.val < 2 ^ 62) :
    ∃ c', arrive.Conn.arrive_reset bR bM eR eM c sequence = ok c' ∧
      RingWf lwB c'.send.buffer ∧
      RingWf lwB c'.recv.buffer ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.now = c.now := by
  unfold arrive.Conn.arrive_reset
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next sequence hnext_lt)
  rw [hpos, bind_ok]
  by_cases heq : pos = c.recv.next
  · simp only [heq, ↓reduceIte]
    obtain ⟨c', hc', -, -, -, -, -, -, -, -, -, -, -, htx_wf, hrx_wf, htx_st, hrx_st, he_r, hs_r, -, hgen, hends, hnow⟩ :=
      arrive_reset_sync_spec lwB lwE c hne hwf_tx hwf_rx
    exact ⟨c', hc', htx_wf, hrx_wf, htx_st, hrx_st, he_r, hs_r, hgen, hends, hnow⟩
  · simp only [heq, ↓reduceIte]
    obtain ⟨win, hwin, -⟩ := receive_window_spec bR bM eR eM c
    rw [hwin, bind_ok]
    have hin : ∃ b : Bool, seq.in_window c.recv.next win pos = ok b := by
      unfold seq.in_window; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hin
    rw [hb, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨c, rfl, hwf_tx, hwf_rx, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, -⟩ := conn_owe_challenge_ack_spec bR bM eR eM c
      rw [hc1, bind_ok]
      by_cases hck : c1.ack_owed = true
      · simp only [hck, ↓reduceIte]
        exact ⟨_, rfl, by rw [hc1eq]; exact hwf_tx, by rw [hc1eq]; exact hwf_rx,
          by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]⟩
      · simp only [hck, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c1, rfl, by rw [hc1eq]; exact hwf_tx, by rw [hc1eq]; exact hwf_rx,
          by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq], by rw [hc1eq]⟩

#print axioms conn_rto_ms_spec
#print axioms conn_set_retransmit_spec
#print axioms conn_owe_challenge_ack_spec
#print axioms conn_enter_time_wait_spec
#print axioms alive_idle_on_spec
#print axioms alive_user_timeout_deadline_spec
#print axioms alive_arm_idle_spec
#print axioms alive_zwp_acked_readback
#print axioms alive_zwp_acked_spec
#print axioms alive_heard_spec
#print axioms conn_tx_tsval_spec
#print axioms arrive_sample_spec
#print axioms arrive_sample_karn_spec
#print axioms arrive_sample_from_ack_spec
#print axioms seq_lt32_spec
#print axioms arrive_paws_rejects_fields_spec
#print axioms arrive_paws_rejects_spec
#print axioms arrive_time_wait_syn_freshness_ne
#print axioms arrive_after_ack_spec
#print axioms arrive_reset_check_sync_spec

end TcpLayerTopDataArriveAck
