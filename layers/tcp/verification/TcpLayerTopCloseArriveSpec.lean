import TcpLayerTopTimersTickCalmMask
import TcpLayerTopCloseSpec
import TcpLayerAcceptable
import TcpLayerTopInv
import TcpLayerTopAssembly
import TcpLayerTopStart

/-! # Per-function `*_spec` lemmas for Phase 3 arrival (`arrive_close_fin`)

Thin, total, named-projection specifications of the Phase-3-exclusive arrival
functions in `arrive.rs`, `conn.rs`, `alive.rs`, and `lib.rs`:

* `arm_idle_general_spec`: `alive.Conn.arm_idle` in every state.
* `enter_time_wait_spec`: `conn.Conn.enter_time_wait` (`timers.time_wait` + `tw_at_far` exact).
* `can_reopen_time_wait_spec`: `arrive.Conn.can_reopen_time_wait` (RFC 6191 §2).
* `time_wait_again_spec`: `arrive.Conn.time_wait_again` (`restartsTimeWait` dup FIN).
* `after_ack_spec`: `arrive.Conn.after_ack` (`FinWait1 → FinWait2`, `Closing → TimeWait`, `LastAck → Closed + Normal`).
* `arrive_fin_spec`: `arrive.Conn.arrive_fin` (`Established → CloseWait`, `FinWait1 → TimeWait/Closing/CloseWait`, `FinWait2 → TimeWait`, dup FIN).
* `row_would_owe_reset_phase3_spec`: `Tcp.row_would_owe_reset` on Phase 3 states.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSpec

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem idle_on_spec (x : conn.Conn B E) :
    alive.Conn.idle_on iR iM eR eM x =
      ok (match x.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) := by
  unfold alive.Conn.idle_on
  cases h : x.incarnation.idle <;> simp [h]

/-! ## `seq.lt32`, `arrive.has`, and general `alive.Conn.arm_idle` -/

theorem arrive_has_spec (flags bit : U8) :
    arrive.has flags bit = ok ((flags &&& bit) != 0#u8) := by
  unfold arrive.has
  simp [lift]

theorem seq_lt32_spec (a b : U32) :
    seq.lt32 a b = ok (TcpProtoSpec.lt32 (UInt32.ofNat a.val) (UInt32.ofNat b.val)) := by
  unfold seq.lt32
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp only [lift, bind_ok]
  have hsub : (core.num.U32.wrapping_sub b a).val =
      (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat := by
    change (b.bv - a.bv).toNat = (BitVec.ofNat 32 b.val - BitVec.ofNat 32 a.val).toNat
    have ha : BitVec.ofNat 32 a.val = a.bv := by apply BitVec.eq_of_toNat_eq; simp [a.hBounds]
    have hb : BitVec.ofNat 32 b.val = b.bv := by apply BitVec.eq_of_toNat_eq; simp [b.hBounds]
    rw [ha, hb]
  congr 1
  have h1 : (0#u32 < core.num.U32.wrapping_sub b a) ↔
      0 < (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat := by
    change 0 < (core.num.U32.wrapping_sub b a).val ↔ _; rw [hsub]
  have h2 : (core.num.U32.wrapping_sub b a < 2147483648#u32) ↔
      (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat < 2 ^ 31 := by
    change (core.num.U32.wrapping_sub b a).val < 2147483648 ↔ _; rw [hsub]; rfl
  by_cases hc1 : 0 < (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat <;>
    by_cases hc2 : (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat < 2 ^ 31
  · have ha1 : 0#u32 < core.num.U32.wrapping_sub b a := h1.mpr hc1
    have ha2 : core.num.U32.wrapping_sub b a < 2147483648#u32 := h2.mpr hc2
    simp only [ha1, ha2, hc1, hc2, decide_true, Bool.and_self]
  · have ha2 : ¬ (core.num.U32.wrapping_sub b a < 2147483648#u32) := mt h2.mp hc2
    simp only [ha2, hc2, decide_false, Bool.and_false]
  · have ha1 : ¬ (0#u32 < core.num.U32.wrapping_sub b a) := mt h1.mp hc1
    simp only [ha1, hc1, decide_false, Bool.false_and]
  · have ha1 : ¬ (0#u32 < core.num.U32.wrapping_sub b a) := mt h1.mp hc1
    simp only [ha1, hc1, decide_false, Bool.false_and]

/-- Pure `U64` value computed by `alive.Conn.user_timeout_deadline` in any state. -/
def userTimeoutVal (c : conn.Conn B E) : U64 :=
  if c.user_timeout_ms = seq.FAR then seq.FAR
  else if match c.state with | .Closed | .Listen | .TimeWait => true | _ => false then seq.FAR
  else if ((c.send.window = 0#u64) && (match c.probe_answered with | .Yes => true | .No => false)) &&
      (c.send.una > c.send.iss) then seq.FAR
  else if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
  else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
    max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
      (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
  else seq.FAR

/-- Pure `U64` keep-alive deadline computed by `alive.Conn.arm_idle` in any state. -/
def keepAliveVal (c : conn.Conn B E) : U64 :=
  match c.keep_alive_owed with
  | .Owed => seq.FAR
  | .No =>
    let eligible := match c.state with | .Established | .FinWait2 | .CloseWait => true | _ => false
    if (c.keep_alive_ms = seq.FAR) || !eligible || (c.send.max != c.send.una) then seq.FAR
    else
      let by_idle := core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms
      if c.probes_unanswered > 0#u8 then
        max64Val by_idle (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
      else by_idle

theorem user_timeout_deadline_general_spec (c : conn.Conn B E) :
    alive.Conn.user_timeout_deadline iR iM eR eM c = ok (userTimeoutVal c) := by
  unfold alive.Conn.user_timeout_deadline userTimeoutVal
  cases hst : c.state <;> cases hp : c.probe_answered <;>
    simp [hst, hp, lift, rto_ms_spec, max64_spec] <;> split_ifs <;> rfl

private theorem connRtoU64_val_local (c : conn.Conn B E) :
    (connRtoU64 c).val = min c.rtt.rto.val seq.FAR.val := by
  unfold connRtoU64
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hcast_far : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits, hfar]
  by_cases hgt : c.rtt.rto > UScalar.cast .U128 seq.FAR
  · have hgtv : seq.FAR.val < c.rtt.rto.val := by
      have : (UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val := hgt; omega
    simp only [hgt, ↓reduceIte]; omega
  · have hlev : c.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ ((UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val) := hgt; omega
    simp only [hgt, ↓reduceIte]
    rw [UScalar.cast_val_eq]
    have h64 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by simp [UScalarTy.numBits]
    rw [h64, Nat.mod_eq_of_lt (by omega)]; omega

theorem keepAliveVal_val_eq_keepAliveDeadline (c : conn.Conn B E) :
    (keepAliveVal c).val = keepAliveDeadline c := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hsat : ∀ a b : U64, (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := fun a b => by
    rw [core.num.U64.saturating_add_val_eq, hmax, hfar]; omega
  have hmax64 : ∀ a b : U64, (max64Val a b).val = max a.val b.val := fun a b => by
    unfold max64Val
    by_cases h : a < b
    · have hv : a.val < b.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (a.val < b.val) := h; simp only [h, ↓reduceIte]; omega
  unfold keepAliveVal keepAliveDeadline
  have hbranch :
      (if (c.keep_alive_ms = seq.FAR) || (c.send.max != c.send.una) then seq.FAR
       else
         let by_idle := core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms
         if c.probes_unanswered > 0#u8 then
           max64Val by_idle (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
         else by_idle).val =
      if c.keep_alive_ms = seq.FAR ∨ c.send.max ≠ c.send.una then seq.FAR.val
      else
        let byIdle := min (c.keep_alive_from.val + c.keep_alive_ms.val) seq.FAR.val
        if 0 < c.probes_unanswered.val then
          max byIdle (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else byIdle := by
    by_cases hms : c.keep_alive_ms = seq.FAR
    · simp [hms]
    · by_cases hmx : c.send.max = c.send.una
      · simp only [hms, hmx, decide_false, Bool.false_or, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, ne_eq, not_true_eq_false, false_or, or_self]
        by_cases hpr : c.probes_unanswered > 0#u8
        · have hprv : 0 < c.probes_unanswered.val := hpr
          simp only [hpr, hprv, ↓reduceIte, hmax64, hsat, connRtoU64_val_local]
        · have hprv : ¬ (0 < c.probes_unanswered.val) := hpr
          simp only [hpr, hprv, ↓reduceIte, hsat]
      · simp [hms, hmx]
  cases hko : c.keep_alive_owed <;> cases hst : c.state <;>
    simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_or, or_true, false_or, or_false]
  all_goals first | rfl | exact hbranch

theorem userTimeoutVal_val_eq_userTimeoutDeadline (c : conn.Conn B E)
    (hiss_le : c.send.iss.val ≤ c.send.una.val) :
    (userTimeoutVal c).val = userTimeoutDeadline c := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hsat : ∀ a b : U64, (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := fun a b => by
    rw [core.num.U64.saturating_add_val_eq, hmax, hfar]; omega
  have hmax64 : ∀ a b : U64, (max64Val a b).val = max a.val b.val := fun a b => by
    unfold max64Val
    by_cases h : a < b
    · have hv : a.val < b.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (a.val < b.val) := h; simp only [h, ↓reduceIte]; omega
  unfold userTimeoutVal userTimeoutDeadline
  by_cases hms : c.user_timeout_ms = seq.FAR
  · simp [hms]
  · simp only [hms, ↓reduceIte, false_or]
    have hbranch :
        (if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
         else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
           max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
             (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
         else seq.FAR).val =
        if c.send.una.val < c.send.max.val then
          min (c.outstanding_since.val + c.user_timeout_ms.val) seq.FAR.val
        else if c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val then
          max (min (c.last_heard.val + c.user_timeout_ms.val) seq.FAR.val)
            (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else seq.FAR.val := by
      by_cases hgt : c.send.max > c.send.una
      · have hgtv : c.send.una.val < c.send.max.val := hgt
        simp only [hgt, hgtv, ↓reduceIte, hsat]
      · have hngtv : ¬ (c.send.una.val < c.send.max.val) := hgt
        simp only [hgt, hngtv, ↓reduceIte]
        by_cases hka : c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨hka.1, hka.2⟩
          simp only [hkab, ↓reduceIte]; split_ifs
          rw [hmax64, hsat, hsat, connRtoU64_val_local]
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = false := by
            cases hb : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8))
            · rfl
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
              exact absurd ⟨hb.1, hb.2⟩ hka
          simp only [hkab, Bool.false_eq_true, ↓reduceIte]; split_ifs; rfl
    cases hst : c.state <;> cases hp : c.probe_answered <;>
      simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false,
        ↓reduceIte, false_and, and_false, and_true]
    all_goals try exact hbranch
    all_goals (
      by_cases hw : c.send.window = 0#u64 <;> by_cases hsy : c.send.una = c.send.iss
      · have hgt : ¬ (c.send.una > c.send.iss) := by
          rw [hsy]; intro h; have : c.send.iss.val < c.send.iss.val := h; omega
        have hbeq : (c.send.una == c.send.iss) = true := beq_iff_eq.mpr hsy
        simp only [hw, hgt, hbeq, decide_true, decide_false, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hbranch
      · by_cases hgt : c.send.una > c.send.iss
        · have hbeq : (c.send.una == c.send.iss) = false := beq_false_of_ne hsy
          simp [hw, hgt, hbeq]
        · exfalso
          have h1 : ¬ (c.send.iss.val < c.send.una.val) := hgt
          have h2 : c.send.una.val ≠ c.send.iss.val := fun h => hsy (UScalar.eq_of_val_eq h)
          omega
      · simp only [hw, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hbranch
      · simp only [hw, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hbranch)

theorem arm_idle_general_spec (c : conn.Conn B E) :
    ∃ idl w : U64,
      alive.Conn.arm_idle iR iM eR eM c =
        ok { c with
          incarnation.timers := { c.incarnation.timers with idle := idl, wake := w },
          incarnation.keep_alive_at := keepAliveVal c,
          incarnation.user_timeout_at := userTimeoutVal c } ∧
      idl.val = min (keepAliveVal c).val (userTimeoutVal c).val ∧
      w.val = min c.incarnation.timers.retransmit.val
        (min c.incarnation.timers.ack.val
          (min c.incarnation.timers.time_wait.val
            (min c.incarnation.timers.persist.val idl.val))) := by
  obtain ⟨idl, hidl, hidlv⟩ := min64_spec (keepAliveVal c) (userTimeoutVal c)
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { c.incarnation.timers with idle := idl }
  refine ⟨idl, w, ?_, hidlv, hwv⟩
  have hst_eta : ∀ st, c.incarnation.state = st → ({ c with incarnation.state := st } : conn.Conn B E) = c := fun _ h => by rw [← h]
  have hst_ka : ∀ st ka, c.incarnation.state = st →
      ({ c with incarnation.state := st, incarnation.keep_alive_at := ka } : conn.Conn B E) = { c with incarnation.keep_alive_at := ka } :=
    fun _ _ h => by rw [← h]
  have hst_end : ∀ st tm ka ut, c.incarnation.state = st →
      ({ c with incarnation.state := st, incarnation.timers := tm, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } : conn.Conn B E) =
      { c with incarnation.timers := tm, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } :=
    fun _ _ _ _ h => by rw [← h]
  have hut_any : ∀ ka, userTimeoutVal { c with incarnation.keep_alive_at := ka } = userTimeoutVal c := fun _ => by
    simp [userTimeoutVal, connRtoU64]
  have htail : ∀ (st : conn.State) (ka : U64), c.incarnation.state = st → ka = keepAliveVal c →
      (do
        let i ← alive.Conn.user_timeout_deadline iR iM eR eM { c with incarnation.state := st, incarnation.keep_alive_at := ka }
        let i1 ← seq.min64 ka i
        let t ← conn.Timers.settle { c.incarnation.timers with idle := i1 }
        ok { c with incarnation.state := st, incarnation.timers := t, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := i }) =
      ok { c with
        incarnation.timers := { c.incarnation.timers with idle := idl, wake := w },
        incarnation.keep_alive_at := keepAliveVal c,
        incarnation.user_timeout_at := userTimeoutVal c } := by
    intro st ka hst hka
    rw [hst_ka st ka hst, user_timeout_deadline_general_spec, hut_any, bind_ok,
      hka, hidl, bind_ok, hw, bind_ok, hst_end st _ _ _ hst]
  have hka_val : ∀ (st : conn.State) (inelig : Bool), c.incarnation.state = st →
      inelig = !(match c.incarnation.state with | .Established | .FinWait2 | .CloseWait => true | _ => false) →
      (if ((c.keep_alive_ms = seq.FAR) || inelig) || (c.incarnation.send.max != c.incarnation.send.una) then ok seq.FAR
       else do
         let by_idle ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from c.keep_alive_ms)
         if c.incarnation.probes_unanswered > 0#u8 then
           let i ← conn.Conn.rto_ms iR iM eR eM { c with incarnation.state := st }
           let i1 ← lift (core.num.U64.saturating_add c.incarnation.keep_alive_from i)
           seq.max64 by_idle i1
         else ok by_idle) =
      ok (if (c.keep_alive_ms = seq.FAR) || inelig || (c.incarnation.send.max != c.incarnation.send.una) then seq.FAR
          else
            let by_idle := core.num.U64.saturating_add c.incarnation.keep_alive_from c.keep_alive_ms
            if c.incarnation.probes_unanswered > 0#u8 then
              max64Val by_idle (core.num.U64.saturating_add c.incarnation.keep_alive_from (connRtoU64 c))
            else by_idle) := by
    intro st inelig hst _
    by_cases hcond : ((c.keep_alive_ms = seq.FAR) || inelig || (c.incarnation.send.max != c.incarnation.send.una)) = true
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      by_cases hp : c.incarnation.probes_unanswered > 0#u8
      · simp only [hp, ↓reduceIte, hst_eta _ hst, rto_ms_spec, bind_ok, lift, max64_spec]
      · simp only [hp, ↓reduceIte]
  unfold alive.Conn.arm_idle
  split <;> (
    rename_i hst
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_true_eq_false,
      not_false_eq_true, decide_true, decide_false]
    rw [hka_val _ _ hst (by simp [hst]), bind_ok]
    split <;> (
      rename_i hko
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
      apply htail _ _ hst
      unfold keepAliveVal
      simp only [hko, hst, Bool.not_true, Bool.not_false]))

/-! ## `enter_time_wait_spec` -/

theorem enter_time_wait_spec (c : conn.Conn B E) (now : U64) :
    ∃ tm : conn.Timers,
      conn.Conn.enter_time_wait iR iM eR eM c now =
        ok { c with
          incarnation.state := conn.State.TimeWait,
          changed := true,
          incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR,
          incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
      tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
      tm.time_wait.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      tm.wake = tm.time_wait := by
  unfold conn.Conn.enter_time_wait
  have h2msl : (2#u64 * conn.MSL_MS) = ok 240000#u64 := by unfold conn.MSL_MS; rfl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hsub : seq.FAR - 240000#u64 = ok 18446744073709311615#u64 := by
    have : seq.FAR = 18446744073709551615#u64 := UScalar.eq_of_val_eq hfar
    rw [this]; rfl
  let i1 := core.num.U64.saturating_add now 240000#u64
  have hi1v : i1.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val := by
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hsat : i1.val = min 18446744073709551615 (now.val + 240000) := by
      dsimp only [i1]; rw [core.num.U64.saturating_add_val_eq, hmax]; rfl
    have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
    rw [hsat, hmsl, hfar]; omega
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { conn.Timers.NONE with time_wait := i1 }
  have hw_eq : w = i1 := by
    apply UScalar.eq_of_val_eq
    have hi1_le : i1.val ≤ seq.FAR.val := by
      have hb := i1.hBounds; change i1.val < 2 ^ 64 at hb; omega
    simp only [conn.Timers.NONE] at hwv
    omega
  subst hw_eq
  have htw_far : decide (now = 18446744073709311615#u64) =
      decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
    simp only [decide_eq_decide]
    constructor
    · intro h; subst h; rw [hmsl, hfar]; rfl
    · intro h; apply UScalar.eq_of_val_eq; rw [hmsl, hfar] at h; change now.val = 18446744073709311615; omega
  refine ⟨{ conn.Timers.NONE with time_wait := i1, wake := i1 }, ?_,
    by simp [conn.Timers.NONE], by simp [conn.Timers.NONE], by simp [conn.Timers.NONE],
    by simp [conn.Timers.NONE], hi1v, rfl⟩
  simp only [h2msl, bind_ok, lift, hsub, hw, htw_far, i1]

/-! ## `can_reopen_time_wait_spec` -/

/-- Structural eligibility for a bare SYN to replace a TIME-WAIT row. -/
def reopenTwScope (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  TcpLayerTier1.timeWaitSynScope c seg

/-- An eligible TIME-WAIT row reopens only for a fresh bare SYN. -/
def canReopenTw (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  reopenTwScope c seg && TcpLayerTier1.timeWaitSynFresh c seg

theorem reopenTwScope_eq (c : conn.Conn B E) (seg : arrive.Seg) :
    reopenTwScope c seg = TcpLayerTier1.timeWaitSynScope c seg := rfl

theorem canReopenTw_recv_empty (c : conn.Conn B E) (seg : arrive.Seg)
    (h : canReopenTw c seg = true) : c.recv_buffer.len = 0#usize := by
  have scope := (Bool.and_eq_true_iff.mp h).1
  simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
    decide_eq_true_eq] at scope
  exact scope.1.1.1.1.1.2

theorem time_wait_syn_freshness_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.time_wait_syn_freshness iR iM eR eM c seg =
      ok (if reopenTwScope c seg then some (TcpLayerTier1.timeWaitSynFresh c seg) else none) := by
  rw [reopenTwScope_eq]
  exact TcpLayerTier1.time_wait_syn_freshness_rfc iR iM eR eM c seg

theorem can_reopen_time_wait_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM c seg = ok (canReopenTw c seg) := by
  unfold canReopenTw
  rw [reopenTwScope_eq]
  exact TcpLayerTier1.can_reopen_time_wait_rfc iR iM eR eM c seg

theorem reopenTwScope_false_of_state (c : conn.Conn B E) (seg : arrive.Seg)
    (h : c.state ≠ .TimeWait) : reopenTwScope c seg = false := by
  cases hState : c.incarnation.state <;> simp [reopenTwScope, TcpLayerTier1.timeWaitSynScope, hState] at h ⊢

theorem arrive_open_with_reopen_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (h : canReopenTw c seg = true) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now = (do
      let reopened ← arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now
      if reopened.incarnation.agreed.send_mss = 0#u64 then
        let cleared ← arrive.Conn.reset iR iM eR eM reopened
        let reply ← arrive.reset_for seg
        ok (reply, cleared)
      else ok (arrive.Reply.None, reopened)) := by
  obtain ⟨hScope, hFresh⟩ := Bool.and_eq_true_iff.mp h
  unfold arrive.Conn.arrive_open_with
  simp only [time_wait_syn_freshness_spec, hScope, hFresh, ↓reduceIte, bind_ok]

theorem arrive_open_with_stale_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hScope : reopenTwScope c seg = true) (hStale : canReopenTw c seg = false) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (arrive.Reply.None, c) := by
  have hFresh : TcpLayerTier1.timeWaitSynFresh c seg = false := by
    simpa only [canReopenTw, hScope, Bool.true_and] using hStale
  exact TcpLayerTier1.time_wait_syn_stale_silent iR iM eR eM c decoded seg bytes ends ce now
    ((reopenTwScope_eq c seg).symm.trans hScope) hFresh

/-! ## `time_wait_again_spec` -/

theorem time_wait_again_spec (c : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) (htext : text.val ≤ 65535) :
    ∃ c', arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok c' ∧
      let fires := c.incarnation.state = conn.State.TimeWait ∧
        ((flags &&& arrive.FIN) != 0#u8) = true ∧
        ((flags &&& arrive.SYN) != 0#u8) = false ∧
        c.incarnation.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq c.incarnation.recv.next sequence = ok lifted ∧
          lifted.val + text.val + 1 = c.incarnation.recv.next.val
      (fires → ∃ tm : conn.Timers,
        c' = { c with
          incarnation.state := conn.State.TimeWait, changed := true, incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) ∧
      (¬ fires → c' = c) := by
  unfold arrive.Conn.time_wait_again
  simp only [arrive_has_spec, bind_ok]
  cases hst : c.incarnation.state with
  | TimeWait =>
    have heta : { c with incarnation.state := conn.State.TimeWait } = c := by rw [← hst]
    simp only [hst, Bool.true_and, bind_ok]
    cases hf : ((flags &&& arrive.FIN) != 0#u8) <;> cases hs : ((flags &&& arrive.SYN) != 0#u8) <;>
      cases hrf : c.incarnation.recv.fin
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · -- Only firing-eligible case: `TimeWait`, `FIN = true`, `SYN = false`, `recv.fin = true`
      simp only [hf, hs, hrf, Bool.not_false, Bool.and_self, ↓reduceIte, lift]
      have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      have h64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
        rw [UScalar.size_def]; simp [UScalarTy.numBits]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      obtain ⟨lifted, hlift, hlv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sequence (by omega))
      have hlift_le : lifted.val ≤ c.incarnation.recv.next.val + 2 ^ 31 := by
        rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
        have : (sequence.val + 2 ^ 32 - c.incarnation.recv.next.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        split_ifs <;> omega
      have hcast_v : (UScalar.cast .U64 text).val = text.val := by
        rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨fin_at, hfa, hfav⟩ := ok_of_spec
        (UScalar.add_spec (x := lifted) (y := UScalar.cast .U64 text) (by rw [hmax, hcast_v]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
        (UScalar.add_spec (x := fin_at) (y := 1#u64) (by rw [hmax, hfav, h1v]; omega))
      by_cases heq : i2 = c.incarnation.recv.next
      · obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ := enter_time_wait_spec iR iM eR eM c c.now
        refine ⟨_, ?_, (fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), fun hnot => ?_⟩
        · simp only [uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
            ↓reduceIte, hlift, bind_ok, hfa, hi2, heq]
          rw [heta, htw]
        · exfalso; apply hnot
          exact ⟨trivial, trivial, trivial, trivial, lifted, hlift, by have := congrArg UScalar.val heq; omega⟩
      · refine ⟨c, ?_, fun hfires => ?_, fun _ => rfl⟩
        · simp only [uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
            ↓reduceIte, hlift, bind_ok, hfa, hi2, heq]
          rw [heta]
        · exfalso
          obtain ⟨_, _, _, _, l', hl', hsum⟩ := hfires
          rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
          exact heq (UScalar.eq_of_val_eq (by omega))
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    refine ⟨c, ?_, (fun h => by cases h.1), (fun _ => rfl)⟩
    simp [hst]; rw [← hst]

/-! ## `after_ack_spec` -/

theorem after_ack_spec (c : conn.Conn B E) :
    ∃ step c', arrive.Conn.after_ack iR iM eR eM c = ok (step, c') ∧
      let finAcked := match c.incarnation.send.fin with | .Sent at' => c.incarnation.send.una.val > at'.val | _ => false
      (¬ finAcked → step = .Go ∧ c' = c) ∧
      (finAcked →
        (c.incarnation.state = .FinWait1 → step = .Go ∧
          (c.incarnation.idle = .Off → c' = { c with incarnation.state := .FinWait2, changed := true }) ∧
          (c.incarnation.idle = .On → ∃ idl w : U64,
            c' = { c with
              incarnation.state := .FinWait2, changed := true,
              incarnation.timers := { c.incarnation.timers with idle := idl, wake := w },
              incarnation.keep_alive_at := keepAliveVal { c with incarnation.state := .FinWait2 },
              incarnation.user_timeout_at := userTimeoutVal { c with incarnation.state := .FinWait2 } } ∧
            idl.val = min (keepAliveVal { c with incarnation.state := .FinWait2 }).val
              (userTimeoutVal { c with incarnation.state := .FinWait2 }).val ∧
            w.val = min c.incarnation.timers.retransmit.val
              (min c.incarnation.timers.ack.val (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val idl.val))))) ∧
        (c.incarnation.state = .Closing → step = .Go ∧
          ∃ tm : conn.Timers,
            c' = { c with
              incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
              incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.incarnation.state = .LastAck → step = .Drop ∧
          c' = { c with
            incarnation.state := .Closed, owes := resetOwes c.reset, incarnation.ack_owed := false, changed := true,
            incarnation.cold_mask := c.incarnation.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW), incarnation.timers := conn.Timers.NONE,
            incarnation.send := { c.incarnation.send with fin := .None },
            incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
            incarnation.keep_alive_owed := conn.KeepAlive.No,
            reopen := reopenStateNoneVal, incarnation.tw_at_far := false,
            reports := { c.reports with close := .Normal, pending := true } }) ∧
        (c.incarnation.state ≠ .FinWait1 → c.incarnation.state ≠ .Closing → c.incarnation.state ≠ .LastAck → step = .Go ∧ c' = c)) := by
  unfold arrive.Conn.after_ack
  split
  · rename_i hfin
    have heta : ({ c with incarnation.send := { c.incarnation.send with fin := conn.Fin.None } } : conn.Conn B E) = c := by rw [← hfin]
    refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hfin] at h⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, heta]
  · rename_i hfin
    have heta : ({ c with incarnation.send := { c.incarnation.send with fin := conn.Fin.Queued } } : conn.Conn B E) = c := by rw [← hfin]
    refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hfin] at h⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, heta]
  · rename_i at' hfin
    simp only [bind_ok, uncurry_apply_pair]
    by_cases hgt : c.incarnation.send.una > at'
    · have hgtv : c.incarnation.send.una.val > at'.val := hgt
      simp only [hgt, decide_true, ↓reduceIte]
      split
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
        · refine ⟨.Go, { c with incarnation.state := .FinWait2, changed := true }, ?_,
            (fun h => absurd hgtv (by simpa [hfin] using h)),
            (fun _ => ⟨(fun _ => ⟨rfl, (fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
              (fun h _ _ => absurd hst h)⟩)⟩
          rw [idle_on_spec]; simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · obtain ⟨idl, w, harm, hidlv, hwv⟩ :=
            arm_idle_general_spec iR iM eR eM { c with incarnation.state := .FinWait2 }
          refine ⟨.Go, _, ?_,
            (fun h => absurd hgtv (by simpa [hfin] using h)),
            (fun _ => ⟨(fun _ => ⟨rfl, (fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
              (fun h _ _ => absurd hst h)⟩)⟩
          rw [idle_on_spec]
          have hm_on : (match c.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          rw [harm, bind_ok]
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        obtain ⟨tm, htw, htm1, htm2, htm3, htm4, htm5, htm6⟩ := enter_time_wait_spec iR iM eR eM c c.now
        refine ⟨.Go, _, ?_,
          (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h),
            (fun _ => ⟨rfl, tm, rfl, htm1, htm2, htm3, htm4, htm5, htm6⟩),
            (fun h => by rw [hst] at h; cases h), (fun _ h _ => absurd hst h)⟩)⟩
        rw [htw, bind_ok]
      · rename_i hst
        refine ⟨.Drop, _, ?_,
          (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun _ => ⟨rfl, rfl⟩), (fun _ _ h => absurd hst h)⟩)⟩
        rw [close_row_spec, bind_ok]
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
    · have hngtv : ¬ (c.incarnation.send.una.val > at'.val) := hgt
      refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd (by simpa [hfin] using h) hngtv⟩
      simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## `refresh_cold_mask_spec` and `arrive_fin_spec` -/

theorem refresh_cold_mask_spec (c : conn.Conn B E) :
    ∃ cm : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation.cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with incarnation.cold_mask := cm } := by
  obtain ⟨mask, run, deferred⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM c
  exact ⟨mask, run, deferred,
    (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM c _ run).2⟩

theorem arrive_fin_spec (c : conn.Conn B E) (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_fin iR iM eR eM c = ok c' ∧
      (c.incarnation.recv.fin = true →
        (c.incarnation.state = .TimeWait →
          ∃ tm : conn.Timers,
            c' = { c with
              incarnation.state := .TimeWait, changed := true, incarnation.ack_owed := true, incarnation.timers := tm,
              incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.incarnation.state ≠ .TimeWait → c' = { c with incarnation.ack_owed := true })) ∧
      (c.incarnation.recv.fin = false →
        ∃ next1 : U64, next1.val = c.incarnation.recv.next.val + 1 ∧
        ∃ cm : U8,
          (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          let c1 : conn.Conn B E :=
            { c with
              incarnation.cold_mask := cm,
              incarnation.recv := { c.incarnation.recv with next := next1, fin := true },
              early := { c.early with len := 0#usize } }
          ColdMaskSound c1 ∧
          (c.incarnation.state = .Established →
            (c.incarnation.idle = .Off → c' = { c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }) ∧
            (c.incarnation.idle = .On → ∃ idl w : U64,
              let c2 := { c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }
              c' = { c2 with
                incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
                incarnation.keep_alive_at := keepAliveVal c2, incarnation.user_timeout_at := userTimeoutVal c2 } ∧
              idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
              w.val = min c1.incarnation.timers.retransmit.val
                (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val idl.val))))) ∧
          (c.incarnation.state = .FinWait1 →
            ((c.incarnation.send.fin = .None ∨ c.incarnation.send.fin = .Queued) →
              (c.incarnation.idle = .Off → c' = { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }) ∧
              (c.incarnation.idle = .On → ∃ idl w : U64,
                let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
                c' = { c2 with
                  incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
                  incarnation.keep_alive_at := keepAliveVal c2, incarnation.user_timeout_at := userTimeoutVal c2 } ∧
                idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
                w.val = min c1.incarnation.timers.retransmit.val
                  (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val idl.val))))) ∧
            (∀ at', c.incarnation.send.fin = .Sent at' →
              (c.incarnation.send.una.val > at'.val →
                ∃ tm : conn.Timers,
                  c' = { c1 with
                    incarnation.state := .TimeWait, incarnation.ack_owed := true, changed := true, incarnation.timers := tm,
                    incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
                    incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
                  tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
                  tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
                  tm.wake = tm.time_wait) ∧
              (¬ (c.incarnation.send.una.val > at'.val) →
                (c.incarnation.idle = .Off → c' = { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }) ∧
                (c.incarnation.idle = .On → ∃ idl w : U64,
                  let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
                  c' = { c2 with
                    incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
                    incarnation.keep_alive_at := keepAliveVal c2, incarnation.user_timeout_at := userTimeoutVal c2 } ∧
                  idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
                  w.val = min c1.incarnation.timers.retransmit.val
                    (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val idl.val))))))) ∧
          (c.incarnation.state = .FinWait2 →
            ∃ tm : conn.Timers,
              c' = { c1 with
                incarnation.state := .TimeWait, incarnation.ack_owed := true, changed := true, incarnation.timers := tm,
                incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
                incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
              tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
              tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
              tm.wake = tm.time_wait) ∧
          ((c.incarnation.state = .CloseWait ∨ c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck ∨ c.incarnation.state = .TimeWait) →
            c' = { c1 with incarnation.ack_owed := true, changed := true })) := by
  unfold arrive.Conn.arrive_fin
  have hse_ack : ∀ st, c.incarnation.state = st →
      ({ c with incarnation.state := st, incarnation.ack_owed := true } : conn.Conn B E) = { c with incarnation.ack_owed := true } :=
    fun _ h => by rw [← h]
  have hse_id : ∀ st, c.incarnation.state = st → ({ c with incarnation.state := st } : conn.Conn B E) = c :=
    fun _ h => by rw [← h]
  cases hrf : c.incarnation.recv.fin with
  | true =>
    simp only [hrf, ↓reduceIte]
    split
    all_goals (
      rename_i hst
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true])
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with incarnation.ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ := enter_time_wait_spec iR iM eR eM c c.now
      refine ⟨_, ?_,
        (fun _ => ⟨(fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), (fun h => absurd hst h)⟩),
        (fun h => by cases h)⟩
      rw [hse_id _ hst, htw, bind_ok]
  | false =>
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have h1v : (1#u64).val = 1 := rfl
    obtain ⟨next1, hadd, haddv⟩ := ok_of_spec
      (UScalar.add_spec (x := c.incarnation.recv.next) (y := 1#u64) (by rw [hmax, h1v]; omega))
    let c0 : conn.Conn B E :=
      { c with
        incarnation.recv := { c.incarnation.recv with next := next1, fin := true }
        early := { c.early with len := 0#usize } }
    obtain ⟨cm, hrcm, hdef, hcms⟩ := refresh_cold_mask_spec iR iM eR eM c0
    let c1 : conn.Conn B E :=
      { c with
        incarnation.cold_mask := cm,
        incarnation.recv := { c.incarnation.recv with next := next1, fin := true },
        early := { c.early with len := 0#usize } }
    have hc1_eq : ({ c0 with incarnation.cold_mask := cm } : conn.Conn B E) = c1 := rfl
    have hc1_st : c1.incarnation.state = c.incarnation.state := rfl
    have hc1_fin : c1.incarnation.send.fin = c.incarnation.send.fin := rfl
    have hc1_una : c1.incarnation.send.una = c.incarnation.send.una := rfl
    have hc1_idle : c1.incarnation.idle = c.incarnation.idle := rfl
    have hc1_now : c1.now = c.now := rfl
    simp only [hrf, Bool.false_eq_true, ↓reduceIte]
    rw [hadd, bind_ok, assemble.Runs.clear, bind_ok, hrcm, bind_ok, hc1_eq]
    split
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
      · refine ⟨{ c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · let c2 := { c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }
        obtain ⟨idl, w, harm, -, -⟩ := arm_idle_general_spec iR iM eR eM c2
        refine ⟨{ c2 with
            incarnation.timers := { c2.incarnation.timers with idle := idl, wake := w },
            incarnation.keep_alive_at := keepAliveVal c2,
            incarnation.user_timeout_at := userTimeoutVal c2 }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]
        have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
          rw [hc1_idle, hid]
        rw [hm_on, bind_ok]; simp only [↓reduceIte]
        exact harm
    · rename_i hst; rw [hc1_st] at hst
      rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
      · refine ⟨{ c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms,
            (fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · let c2 := { c1 with incarnation.state := .CloseWait, incarnation.ack_owed := true, changed := true }
        obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
        refine ⟨_, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms,
            (fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]
        have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
          rw [hc1_idle, hid]
        rw [hm_on, bind_ok]; simp only [↓reduceIte]
        exact harm
    · rename_i hst; rw [hc1_st] at hst
      split
      · rename_i hfin; rw [hc1_fin] at hfin
        have hf_eta : ({ c1 with
            incarnation.state := .Closing, incarnation.ack_owed := true, changed := true,
            incarnation.send := { c1.incarnation.send with fin := conn.Fin.None } } : conn.Conn B E) =
            { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true } := by
          have : c1.incarnation.send.fin = conn.Fin.None := by rw [hc1_fin, hfin]
          rw [← this]
        rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
        · refine ⟨{ c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
          obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]
          have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hc1_idle, hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          exact harm
      · rename_i hfin; rw [hc1_fin] at hfin
        have hf_eta : ({ c1 with
            incarnation.state := .Closing, incarnation.ack_owed := true, changed := true,
            incarnation.send := { c1.incarnation.send with fin := conn.Fin.Queued } } : conn.Conn B E) =
            { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true } := by
          have : c1.incarnation.send.fin = conn.Fin.Queued := by rw [hc1_fin, hfin]
          rw [← this]
        rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
        · refine ⟨{ c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
          obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]
          have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hc1_idle, hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          exact harm
      · rename_i at' hfin; rw [hc1_fin] at hfin
        have hf_eta_tw : ({ c1 with
            incarnation.ack_owed := true, changed := true,
            incarnation.send := { c1.incarnation.send with fin := conn.Fin.Sent at' } } : conn.Conn B E) =
            { c1 with incarnation.ack_owed := true, changed := true } := by
          have : c1.incarnation.send.fin = conn.Fin.Sent at' := by rw [hc1_fin, hfin]
          rw [← this]
        have hf_eta_cl : ({ c1 with
            incarnation.state := .Closing, incarnation.ack_owed := true, changed := true,
            incarnation.send := { c1.incarnation.send with fin := conn.Fin.Sent at' } } : conn.Conn B E) =
            { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true } := by
          have : c1.incarnation.send.fin = conn.Fin.Sent at' := by rw [hc1_fin, hfin]
          rw [← this]
        by_cases hgt : c.incarnation.send.una > at'
        · have hgtv : c.incarnation.send.una.val > at'.val := hgt
          obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ :=
            enter_time_wait_spec iR iM eR eM { c1 with incarnation.ack_owed := true, changed := true } c.now
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                (fun at0 hat0 => by
                  rw [hfin] at hat0; cases hat0
                  exact ⟨(fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), (fun h => absurd hgtv h)⟩)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [hc1_una, hgt, decide_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hc1_now, hf_eta_tw]
          exact htw
        · have hngtv : ¬ (c.incarnation.send.una.val > at'.val) := hgt
          rcases (by cases c.incarnation.idle <;> simp : c.incarnation.idle = .Off ∨ c.incarnation.idle = .On) with hid | hid
          · refine ⟨{ c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }, ?_, (fun h => by cases h),
              (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
                (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                  (fun at0 hat0 => by
                    rw [hfin] at hat0; cases hat0
                    exact ⟨(fun h => absurd h hngtv), (fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩)⟩)⟩),
                (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
            simp only [hc1_una, hgt, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hf_eta_cl]
            rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl
          · let c2 := { c1 with incarnation.state := .Closing, incarnation.ack_owed := true, changed := true }
            obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
            refine ⟨_, ?_, (fun h => by cases h),
              (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
                (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                  (fun at0 hat0 => by
                    rw [hfin] at hat0; cases hat0
                    exact ⟨(fun h => absurd h hngtv), (fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩)⟩)⟩),
                (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
            simp only [hc1_una, hgt, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hf_eta_cl]
            rw [idle_on_spec]
            have hm_on : (match c1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
              rw [hc1_idle, hid]
            rw [hm_on, bind_ok]; simp only [↓reduceIte]
            exact harm
    · rename_i hst; rw [hc1_st] at hst
      obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ :=
        enter_time_wait_spec iR iM eR eM { c1 with incarnation.ack_owed := true, changed := true } c.now
      refine ⟨_, ?_, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩),
          (fun h => by rw [hst] at h; rcases h with h | h | h | h <;> cases h)⟩)⟩
      rw [hc1_now]; exact htw
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with incarnation.ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩

theorem reset_settings_spec (c : conn.Conn B E) :
    let c0 : conn.Conn B E :=
      { c with
        nagle := conn.Nagle.On,
        idle := conn.Idle.Off,
        ack_delay_ms := 0#u64,
        keep_alive_ms := seq.FAR,
        user_timeout_ms := seq.FAR,
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        keep_alive_owed := conn.KeepAlive.No,
        retrans := conn.RetransLimits.DEFAULT,
        tos := 0#u8,
        hop_limit := none,
        reports := { c.reports with enabled := conn.ReportSwitch.On },
        challenge := conn.ChallengeLimit.DEFAULT,
        ecn := conn.EcnState.OFF,
        cc := conn.Cc.DEFAULT,
        offer_timestamps := false }
    ∃ cm : U8, user.Conn.reset_settings iR iM eR eM c = ok { c0 with cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c0 with cold_mask := cm } := by
  intro c0
  unfold user.Conn.reset_settings
  exact refresh_cold_mask_spec iR iM eR eM c0

/-! ## `reopen_from_time_wait_spec` -/

private theorem reopen_seat_iss_settings (c d : conn.Conn B E) (iss : U32)
    (h : user.Conn.seat_iss iR iM eR eM c iss = ok d) : d.settings = c.settings := by
  unfold user.Conn.seat_iss at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain rfl := TcpLayerArrive.ok_inj h
    rfl
  · obtain rfl := TcpLayerArrive.ok_inj h
    rfl

private theorem reopen_settle_idle_settings (c d : conn.Conn B E)
    (h : alive.Conn.settle_idle iR iM eR eM c = ok d) : d.settings = c.settings := by
  unfold alive.Conn.settle_idle at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h <;> (obtain rfl := TcpLayerArrive.ok_inj h; rfl)

private theorem reopen_start_idle_settings (c d : conn.Conn B E)
    (h : alive.Conn.start_idle iR iM eR eM c = ok d) : d.settings = c.settings := by
  unfold alive.Conn.start_idle alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain rfl := TcpLayerArrive.ok_inj h
  rfl

private theorem reopen_start_sending_settings (c d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM c = ok d) : d.settings = c.settings := by
  unfold user.Conn.start_sending at h
  obtain ⟨seat, hseat, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨settled, hsettled, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨started, hstarted, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM started d h
  exact (reopen_start_idle_settings iR iM eR eM settled started hstarted).trans
    ((reopen_settle_idle_settings iR iM eR eM _ settled hsettled).trans
      (reopen_seat_iss_settings iR iM eR eM c seat _ hseat))

private theorem reopen_agree_settings (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (stamps : Option (U32 × U32))
    (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss scale stamps sack shift = ok d) :
    d.settings = c.settings := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨⟨_, _, _, _, _⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d h
  rfl

private theorem reopen_offer_window_settings (c d : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok d) : d.settings = c.settings := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain rfl := TcpLayerArrive.ok_inj h
  rfl

private theorem reopen_accept_syn_settings (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM c mss scale sack seg ends now = ok d) :
    d.settings = c.settings := by
  unfold user.Conn.accept_syn at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨started, hstarted, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨agreed, hagreed, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨masked, hmasked, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨offered, hoffered, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain rfl := TcpLayerArrive.ok_inj h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ masked hmasked
  have hs := reopen_start_sending_settings iR iM eR eM _ started hstarted
  exact (reopen_offer_window_settings iR iM eR eM _ offered hoffered).trans
    ((reopen_agree_settings iR iM eR eM _ agreed _ _ _ _ _ hagreed).trans
      hs)

/-- Reopening retains the application's settings and saves the precise previous incarnation. -/
theorem reopen_from_time_wait_settings_saved (c d : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok d) :
    d.settings = c.settings ∧ d.reopen.saved = some c.incarnation ∧
      d.reopen.from_tw = true ∧ d.reopen.prev_max = c.incarnation.send.max ∧
      d.incarnation.opened = .Active ∧
      d.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset := by
  unfold arrive.Conn.reopen_from_time_wait at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨accepted, haccepted, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d h
  have hs := reopen_accept_syn_settings iR iM eR eM _ accepted _ _ _ _ _ _ haccepted
  exact ⟨hs, rfl, rfl, rfl, rfl, rfl⟩

private theorem pseudo_const_ok (net : fictionet_proto_tcp.segment.Network) :
    ∃ pc : U64, fictionet_proto_tcp.segment.pseudo_const net = ok pc ∧ pc.val < 2 ^ 36 := by
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcast32 : ∀ x : U32, (UScalar.cast .U64 x).val = x.val ∧ (UScalar.cast .U64 x).val < 2 ^ 32 := fun x => by
    have hb := x.hBounds; change x.val < 2 ^ 32 at hb
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have hproto : (UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    unfold fictionet_proto_tcp.segment.PROTOCOL
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]
  unfold fictionet_proto_tcp.segment.pseudo_const
  cases net with
  | V4 s d =>
    simp only [lift, bind_ok]
    obtain ⟨_, hs⟩ := hcast32 s; obtain ⟨_, hd⟩ := hcast32 d
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .U64 s) (y := UScalar.cast .U64 d) (by rw [hmax]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i2) (y := UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL) (by rw [hmax, hi2v, hproto]; omega))
    exact ⟨i4, by rw [hi2, bind_ok, hi4], by omega⟩
  | V6 s d =>
    have hquads : ∀ a : U128, ∃ q : U64, fictionet_proto_tcp.segment.quads a = ok q ∧ q.val < 4 * 2 ^ 32 := fun a => by
      unfold fictionet_proto_tcp.segment.quads
      have hsr : ∀ k : I32, 0 ≤ k.val → k.val < 128 → ∃ r : U128, (a >>> k) = ok r := fun k h0 h1 => by
        obtain ⟨r, hr, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec a k
          (by omega) (by simp [UScalarTy.numBits]; omega))
        exact ⟨r, hr⟩
      obtain ⟨i0, hi0⟩ := hsr 96#i32 (by decide) (by decide)
      obtain ⟨i3, hi3⟩ := hsr 64#i32 (by decide) (by decide)
      obtain ⟨i7, hi7⟩ := hsr 32#i32 (by decide) (by decide)
      have hc0 := (hcast32 (UScalar.cast .U32 i0)).2
      have hc3 := (hcast32 (UScalar.cast .U32 i3)).2
      have hc7 := (hcast32 (UScalar.cast .U32 i7)).2
      have hca := (hcast32 (UScalar.cast .U32 a)).2
      obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .U64 (UScalar.cast .U32 i0))
        (y := UScalar.cast .U64 (UScalar.cast .U32 i3)) (by rw [hmax]; omega))
      obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec (UScalar.add_spec (x := i6)
        (y := UScalar.cast .U64 (UScalar.cast .U32 i7)) (by rw [hmax, hi6v]; omega))
      obtain ⟨i12, hi12, hi12v⟩ := ok_of_spec (UScalar.add_spec (x := i10)
        (y := UScalar.cast .U64 (UScalar.cast .U32 a)) (by rw [hmax, hi10v]; omega))
      exact ⟨i12, by simp only [hi0, hi3, hi7, hi6, hi10, hi12, bind_ok, lift], by omega⟩
    obtain ⟨qs, hqs, hqsv⟩ := hquads s
    obtain ⟨qd, hqd, hqdv⟩ := hquads d
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := qs) (y := qd) (by rw [hmax]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i2)
      (y := UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL) (by rw [hmax, hi2v, hproto]; omega))
    exact ⟨i4, by simp only [hqs, hqd, hi2, hi4, bind_ok, lift], by omega⟩

private theorem shift_for_loop_ok (capacity : Usize) (shift : U8)
    (fuel : Nat) (hfuel : 14 - shift.val ≤ fuel) (hsh : shift.val ≤ 14) :
    ∃ s : U8, output.shift_for_loop capacity shift = ok s ∧ s.val ≤ 14 := by
  induction fuel generalizing shift with
  | zero =>
    have h14 : shift.val = 14 := by omega
    unfold output.shift_for_loop
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> [rw [e]; (rw [e]; decide)]
    obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec (x := 65535#usize) (y := shift)
      (UScalar.size .Usize) (by simp [UScalarTy.numBits]; omega) rfl)
    have hlt : ¬ (shift < 14#u8) := fun h => by have : shift.val < (14#u8).val := h; simp at this; omega
    exact ⟨shift, by simp [hi, hlt], hsh⟩
  | succ fuel ih =>
    unfold output.shift_for_loop
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> [rw [e]; (rw [e]; decide)]
    obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec (x := 65535#usize) (y := shift)
      (UScalar.size .Usize) (by simp [UScalarTy.numBits]; omega) rfl)
    rw [hi, bind_ok]
    by_cases hcond : (shift < 14#u8) && (i < capacity)
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlt14 : shift.val < 14 := hcond.1
      have hmax8 : UScalar.max UScalarTy.U8 = 255 := by rw [UScalar.max_def]; simp [UScalarTy.numBits]
      obtain ⟨shift1, hsh1, hsh1v⟩ := ok_of_spec
        (UScalar.add_spec (x := shift) (y := 1#u8) (by rw [hmax8]; change shift.val + 1 ≤ 255; omega))
      have h1v : (1#u8).val = 1 := rfl
      rw [hsh1, bind_ok]
      exact ih shift1 (by omega) (by omega)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨shift, rfl, hsh⟩

private theorem congestion_opened_ok (mss iss : U64) (repair : congestion.Repair)
    (hmss : mss.val ≤ 65535) (hiss_lo : seq.CYCLE.val ≤ iss.val) (hiss_hi : iss.val < seq.LIMIT.val) :
    ∃ cg : congestion.Congestion, congestion.Congestion.opened mss iss repair = ok cg ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mss ∧ cg.recover = iss ∧ cg.repair = repair ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if mss.val > 2190 then 2 * mss.val else if mss.val > 1095 then 3 * mss.val else 4 * mss.val) := by
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hlw : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    unfold congestion.LARGEST_WINDOW; rfl
  have hiw : ∃ iw : U64, congestion.initial_window mss = ok iw ∧
      iw.val = (if mss.val > 2190 then 2 * mss.val else if mss.val > 1095 then 3 * mss.val else 4 * mss.val) := by
    unfold congestion.initial_window
    by_cases h1 : mss > 2190#u64
    · have h1v : mss.val > 2190 := h1
      obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [hmax]; change 2 * mss.val ≤ _; omega))
      exact ⟨iw, by simp [h1, hiw], by simp [h1v, hiwv]⟩
    · have h1v : ¬ (mss.val > 2190) := h1
      by_cases h2 : mss > 1095#u64
      · have h2v : mss.val > 1095 := h2
        obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := mss) (by rw [hmax]; change 3 * mss.val ≤ _; omega))
        exact ⟨iw, by simp [h1, h2, hiw], by simp [h1v, h2v, hiwv]⟩
      · have h2v : ¬ (mss.val > 1095) := h2
        obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#u64) (y := mss) (by rw [hmax]; change 4 * mss.val ≤ _; omega))
        exact ⟨iw, by simp [h1, h2, hiw], by simp [h1v, h2v, hiwv]⟩
  obtain ⟨iw, hiw, hiwv⟩ := hiw
  unfold congestion.Congestion.opened congestion.Congestion.new
  rw [hiw, bind_ok, hlw, bind_ok, bind_ok]
  exact ⟨{
      cwnd := iw, ssthresh := 1073725440#u64, mss := mss, duplicate_acks := 0#u64,
      recovery := congestion.Recovery.None, round_end := 0#u64, recover := iss, repair := repair },
    rfl, ⟨hmss, hiss_lo, hiss_hi⟩, rfl, rfl, rfl, rfl, rfl, rfl, hiwv⟩

private theorem offer_window_fresh_ok (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hlen0 : c.recv_buffer.len = 0#usize)
    (heq : c.incarnation.recv.edge = c.incarnation.recv.next)
    (hnext : c.incarnation.recv.next.val < 2 ^ 34)
    (hsh : c.incarnation.agreed.receive_shift.val ≤ 14) :
    ∃ edge : U64,
      arrive.Conn.offer_window iR iM eR eM c = ok { c with incarnation.recv := { c.incarnation.recv with edge := edge } } ∧
      c.incarnation.recv.next.val ≤ edge.val ∧
      edge.val - c.incarnation.recv.next.val ≤ 1073725440 ∧
      edge.val < seq.LIMIT.val - 1 ∧
      edge.val - c.incarnation.recv.next.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
      edge.val - c.incarnation.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length := by
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hwo : ∃ wo : U64, conn.Conn.window_offered iR iM eR eM c = ok wo ∧
      wo.val ≤ (lwB.view c.recv_buffer.storage).length := by
    unfold conn.Conn.window_offered conn.Conn.receive_window seq.sub0
    rw [heq]
    have hsub0 : core.num.U64.saturating_sub c.incarnation.recv.next c.incarnation.recv.next = 0#u64 := by
      apply UScalar.eq_of_val_eq
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
      change (c.incarnation.recv.next.val - c.incarnation.recv.next.val) % 2 ^ 64 = 0
      simp
    rw [hsub0, bind_ok]
    unfold conn.Conn.room ring.Ring.room
    rw [lwB.as_ref, bind_ok, hlen0]
    set sl := lwB.view c.recv_buffer.storage
    obtain ⟨rm, hrm, hrmv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len sl) (y := 0#usize) (Nat.zero_le _))
    rw [hrm, bind_ok, bind_ok]
    by_cases hreq : (UScalar.cast .U64 rm : U64) = 0#u64
    · exact ⟨0#u64, by simp only [hreq, ↓reduceIte], Nat.zero_le _⟩
    · simp only [hreq, ↓reduceIte]
      unfold conn.Conn.update_step ring.Ring.capacity
      have hsl : lwB.view c.recv_buffer.storage = sl := rfl
      rw [lwB.as_ref, bind_ok, hsl, bind_ok]
      obtain ⟨q, hq, -⟩ := ok_of_spec (UScalar.div_ceil.spec (Slice.len sl) 2#usize (by decide))
      obtain ⟨ustep, hustep, -⟩ := min64_spec (UScalar.cast .U64 q) c.incarnation.agreed.send_mss
      rw [core.num.Usize.div_ceil, hq, bind_ok, lift, bind_ok, hustep, bind_ok]
      obtain ⟨kadd, hkadd, -⟩ := ok_of_spec (UScalar.add_spec (x := 0#u64) (y := ustep)
        (by rw [hmax64]; have hb := ustep.hBounds; change ustep.val < 2 ^ 64 at hb; change 0 + ustep.val ≤ _; omega))
      rw [hkadd, bind_ok]
      by_cases hge : UScalar.cast .U64 rm ≥ kadd
      · simp only [hge, ↓reduceIte]
        have hsh31 : (1#u64 <<< 31#i32) = ok 2147483648#u64 := rfl
        have hlsub : (seq.LIMIT - 2147483648#u64) = ok 4611686016279904256#u64 := by unfold seq.LIMIT; rfl
        rw [hsh31, bind_ok, hlsub, bind_ok]
        have hlt_lim : ¬ (c.incarnation.recv.next ≥ 4611686016279904256#u64) := fun h => by
          have : 4611686016279904256 ≤ c.incarnation.recv.next.val := h; omega
        refine ⟨UScalar.cast .U64 rm, by simp [hlt_lim], ?_⟩
        rw [UScalar.cast_val_eq]
        have hrm_le : rm.val ≤ sl.length := by have := Slice.len_val sl; omega
        exact Nat.le_trans (Nat.mod_le _ _) hrm_le
      · exact ⟨0#u64, by simp [hge], Nat.zero_le _⟩
  obtain ⟨wo, hwo, hwo_le⟩ := hwo
  unfold arrive.Conn.offer_window
  rw [hwo, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.ShiftRight_spec (x := wo) (y := c.incarnation.agreed.receive_shift)
    (by simp [UScalarTy.numBits]; omega))
  obtain ⟨fld, hfld, hfldv⟩ := min64_spec i1 65535#u64
  have hfld_le : fld.val ≤ 65535 := by have : (65535#u64).val = 65535 := rfl; omega
  obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec (x := fld) (y := c.incarnation.agreed.receive_shift)
    (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
  have hsz : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
    rw [UScalar.size_def]; simp [UScalarTy.numBits]
  have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
  have hi2_eq : i2.val = fld.val * 2 ^ c.incarnation.agreed.receive_shift.val := by
    rw [hi2v, Nat.shiftLeft_eq, hsz]
    have hprod : fld.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hfld_le hpow
    exact Nat.mod_eq_of_lt (by omega)
  have hi2_le : i2.val ≤ 1073725440 := by
    have hprod : fld.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hfld_le hpow
    omega
  have hi2_shift : i2.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val := by
    rw [hi2_eq]; exact Nat.mul_le_mul_right _ hfld_le
  have hi2_cap : i2.val ≤ (lwB.view c.recv_buffer.storage).length := by
    have hfld_i1 : fld.val ≤ i1.val := by omega
    have hi1_eq : i1.val = wo.val / 2 ^ c.incarnation.agreed.receive_shift.val := by
      rw [hi1v.1, Nat.shiftRight_eq_div_pow]
    have h1 : fld.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤
        (wo.val / 2 ^ c.incarnation.agreed.receive_shift.val) * 2 ^ c.incarnation.agreed.receive_shift.val :=
      Nat.mul_le_mul_right _ (hi1_eq ▸ hfld_i1)
    have h2 : (wo.val / 2 ^ c.incarnation.agreed.receive_shift.val) * 2 ^ c.incarnation.agreed.receive_shift.val ≤ wo.val :=
      Nat.div_mul_le_self _ _
    omega
  obtain ⟨edge, hedge, hedgev⟩ := ok_of_spec (UScalar.add_spec (x := c.incarnation.recv.next) (y := i2)
    (by rw [hmax64]; omega))
  rw [hi1, bind_ok, hfld, bind_ok, hi2, bind_ok, hedge, bind_ok, max64_spec, bind_ok]
  have hmax_eq : max64Val c.incarnation.recv.edge edge = edge := by
    unfold max64Val; rw [heq]
    by_cases hlt : c.incarnation.recv.next < edge
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hng : ¬ (c.incarnation.recv.next.val < edge.val) := hlt
      exact UScalar.eq_of_val_eq (by omega)
  rw [hmax_eq]
  exact ⟨edge, rfl, by omega, by omega, by omega, by omega, by omega⟩

private def reopenIdle (settings : conn.Settings) : conn.Idle :=
  if (settings.keep_alive_ms &&& settings.user_timeout_ms) = seq.FAR then .Off else .On

private theorem start_sending_reset_spec (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hclosed : c.incarnation.state = .Closed) :
    let sl := lwB.view c.recv_buffer.storage
    ∃ shU8 : U8, ∃ cm1 : U8, ∃ cg0 : congestion.Congestion,
      user.Conn.start_sending iR iM eR eM c =
        ok { c with
          incarnation.ack_owed := false,
          incarnation.cold_mask := cm1,
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          incarnation.probes_unanswered := 0#u8,
          incarnation.probe_answered := conn.Answered.No,
          incarnation.last_heard := c.now,
          incarnation.keep_alive_from := c.now,
          incarnation.outstanding_since := c.now,
          incarnation.keep_alive_at := seq.FAR,
          incarnation.user_timeout_at := seq.FAR,
          incarnation.agreed := { c.incarnation.agreed with
            send_shift := 0#u8,
            receive_shift := shU8,
            stamps := conn.Stamps.Off,
            scaling := conn.Scaling.Off,
            sack := conn.Sack.Off,
            ecn := conn.Ecn.Off },
          incarnation.timers := conn.Timers.NONE,
          incarnation.send := { c.incarnation.send with
            iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
            window := 0#u64, max_window := 0#u64,
            fin := conn.Fin.None },
          incarnation.recv := { c.incarnation.recv with
            unacknowledged := 0#u8, fin := false },
          early := { c.early with len := 0#usize },
          send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
          recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
          incarnation.congestion := cg0,
          incarnation.rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
          incarnation.rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
          incarnation.isn := conn.Isn.Due,
          incarnation.soft_error := none,
          incarnation.idle := reopenIdle c.settings,
          incarnation.retrans := { c.incarnation.retrans with
            una_since := c.now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
            r1_advised := false, negative_advice_owed := false },
          incarnation.karn := { c.incarnation.karn with active := false },
          incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
          incarnation.send_cold := conn.SendCold.EMPTY,
          incarnation.has_rx_ack_window := false,
          incarnation.last_rx_ack_window := 0#u16,
          sacked := { c.sacked with len := 0#usize },
          incarnation.recv_cold := conn.RecvCold.EMPTY,
          incarnation.cc := { cubic := congestion.Cubic.INITIAL } } ∧
      shU8.val = TcpProtoSpec.HostCalls.tcpShiftFor sl.length ∧
      shU8.val ≤ 14 ∧
      (cm1.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      cg0.recovery = .None := by
  intro sl
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hseat0 : seq.CYCLE + core.convert.num.FromU64U32.from 0#u32 = ok seq.CYCLE := by
    have h0v : (core.convert.num.FromU64U32.from 0#u32).val = 0 := rfl
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE)
      (y := core.convert.num.FromU64U32.from 0#u32) (by rw [hmax64, hcyc, h0v]; omega))
    have : z = seq.CYCLE := UScalar.eq_of_val_eq (by omega)
    rwa [this] at hz
  obtain ⟨shU8, hsh_ok, hsh_le⟩ := shift_for_loop_ok (Slice.len sl) 0#u8 14 (by simp) (by simp)
  have hsh_eq : shU8.val = TcpProtoSpec.HostCalls.tcpShiftFor sl.length := by
    have h1 := TcpLayerTopStart.output_shift_for_spec (Slice.len sl) shU8 hsh_ok
    rw [Slice.len_val sl] at h1; exact h1
  have hrtt_def : fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default =
      ok { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := rfl
  have hrtt_new : fictionet_core.rtt.Tcp.new
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } =
      ok { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; rfl
  obtain ⟨cg0, hcg0, -, -, -, -, hcg0_ry, -⟩ := congestion_opened_ok conn.DEFAULT_MSS_V4 seq.CYCLE congestion.Repair.Partial
    (by unfold conn.DEFAULT_MSS_V4; decide) (Nat.le_refl _) (by omega)
  let c_pre_idle : conn.Conn B E := { c with
    incarnation.ack_owed := false,
    incarnation.cold_mask := c.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED,
    incarnation.keep_alive_owed := conn.KeepAlive.No,
    incarnation.probes_unanswered := 0#u8,
    incarnation.probe_answered := conn.Answered.No,
    incarnation.last_heard := c.now,
    incarnation.keep_alive_from := c.now,
    incarnation.outstanding_since := c.now,
    incarnation.agreed := { c.incarnation.agreed with
      send_shift := 0#u8,
      receive_shift := shU8,
      stamps := conn.Stamps.Off,
      scaling := conn.Scaling.Off,
      sack := conn.Sack.Off,
      ecn := conn.Ecn.Off },
    incarnation.timers := conn.Timers.NONE,
    incarnation.send := { c.incarnation.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := 0#u64, max_window := 0#u64,
      fin := conn.Fin.None },
    incarnation.recv := { c.incarnation.recv with
      unacknowledged := 0#u8, fin := false },
    early := { c.early with len := 0#usize },
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
    incarnation.congestion := cg0,
    incarnation.rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    incarnation.rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
    incarnation.isn := conn.Isn.Due,
    incarnation.soft_error := none,
    incarnation.idle := reopenIdle c.settings,
    incarnation.retrans := { c.incarnation.retrans with
      una_since := c.now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
      r1_advised := false, negative_advice_owed := false },
    incarnation.karn := { c.incarnation.karn with active := false },
    incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
    incarnation.send_cold := conn.SendCold.EMPTY,
    incarnation.has_rx_ack_window := false,
    incarnation.last_rx_ack_window := 0#u16,
    sacked := { c.sacked with len := 0#usize },
    incarnation.recv_cold := conn.RecvCold.EMPTY,
    incarnation.cc := { cubic := congestion.Cubic.INITIAL } }
  obtain ⟨idl0, w0, harm0, hidl0v, hw0v⟩ := arm_idle_general_spec iR iM eR eM c_pre_idle
  have hka0 : keepAliveVal c_pre_idle = seq.FAR := by unfold keepAliveVal; simp [c_pre_idle, hclosed]
  have hut0 : userTimeoutVal c_pre_idle = seq.FAR := by unfold userTimeoutVal; simp [c_pre_idle, hclosed]
  rw [hka0, hut0] at harm0 hidl0v
  have hidl0_eq : idl0 = seq.FAR := UScalar.eq_of_val_eq (by simpa using hidl0v)
  have hw0_eq : w0 = seq.FAR := UScalar.eq_of_val_eq (by rw [hw0v, hidl0_eq]; simp [c_pre_idle, conn.Timers.NONE])
  rw [hidl0_eq, hw0_eq] at harm0
  have htim_none : ({ conn.Timers.NONE with idle := seq.FAR, wake := seq.FAR } : conn.Timers) = conn.Timers.NONE := by
    simp [conn.Timers.NONE]
  let c_idle := { c_pre_idle with incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR }
  have harm0' : alive.Conn.arm_idle iR iM eR eM c_pre_idle = ok c_idle := by
    rw [harm0]; congr 1; simp only [c_pre_idle, c_idle, htim_none]
  obtain ⟨cm1, hrcm1, hdef1, _⟩ := refresh_cold_mask_spec iR iM eR eM c_idle
  have hseat_ok : ∃ sc', user.Conn.seat_iss iR iM eR eM c 0#u32 =
      ok { c with
        incarnation.send := { c.incarnation.send with iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE },
        incarnation.isn := conn.Isn.Seated,
        incarnation.send_cold := sc' } := by
    unfold user.Conn.seat_iss
    rw [lift, bind_ok, hseat0, bind_ok]
    cases hu : c.incarnation.send_cold.urgent_active
    · exact ⟨c.incarnation.send_cold, by simp [hu]⟩
    · let u_new : U64 := core.num.U64.saturating_add (core.num.U64.saturating_add seq.CYCLE 1#u64)
        (core.num.U64.saturating_sub c.incarnation.send_cold.urgent (core.num.U64.saturating_add c.incarnation.send.iss 1#u64))
      refine ⟨{ c.incarnation.send_cold with urgent := u_new }, ?_⟩
      simp only [hu, ↓reduceIte, lift, seq.sub0, bind_ok, u_new]
  obtain ⟨sc', hseat_run⟩ := hseat_ok
  have hrun : user.Conn.start_sending iR iM eR eM c = ok { c_idle with incarnation.cold_mask := cm1 } := by
    unfold user.Conn.start_sending assemble.Runs.clear ring.Ring.clear ring.Ring.capacity
    have hsl : lwB.view c.recv_buffer.storage = sl := rfl
    change Std.bind (user.Conn.seat_iss iR iM eR eM c 0#u32) _ = _
    rw [hseat_run, bind_ok, bind_ok, bind_ok, bind_ok, bind_ok, lwB.as_ref, bind_ok, hsl, bind_ok]
    unfold output.shift_for
    rw [hsh_ok, bind_ok, hrtt_def, bind_ok, hrtt_new, bind_ok, hcg0, bind_ok, lift, bind_ok, lift, bind_ok]
    unfold alive.Conn.settle_idle
    simp only [lift, bind_ok]
    by_cases hidle : (c.settings.keep_alive_ms &&& c.settings.user_timeout_ms) = seq.FAR <;>
      simp only [hidle, ↓reduceIte, bind_ok, alive.Conn.start_idle] <;>
      simp only [c_pre_idle, reopenIdle, hidle, ↓reduceIte] at harm0' <;>
      rw [harm0', bind_ok, hrcm1]
  have hdef_zero : (cm1.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef1]
    have h1 : (c.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED).val = c.incarnation.cold_mask.val &&& (~~~conn.COLD_DEFERRED).val :=
      BitVec.toNat_and c.incarnation.cold_mask.bv (~~~conn.COLD_DEFERRED).bv
    have h2 : (~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val = 0 := by
      unfold conn.COLD_DEFERRED; decide
    rw [h1, Nat.and_assoc, h2, Nat.and_zero]
  exact ⟨shU8, cm1, cg0, hrun, hsh_eq, hsh_le, hdef_zero, hcg0_ry⟩

private def optSndShift (ws : Option U8) : U8 :=
  match ws with | none => 0#u8 | some s => if s > 14#u8 then 14#u8 else s

private def optRcvShift (ws : Option U8) (sh : U8) : U8 :=
  match ws with | none => 0#u8 | some _ => sh

private def optScaling (ws : Option U8) : conn.Scaling :=
  match ws with | none => .Off | some _ => .On

private def optSack (sp : fictionet_proto_tcp.segment.Permitted) : conn.Sack :=
  match sp with | .Yes => .On | .No => .Off

private def netOursMss (net : fictionet_proto_tcp.segment.Network) : U64 :=
  match net with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6

private def netDefMss (net : fictionet_proto_tcp.segment.Network) : U64 :=
  match net with | .V4 _ _ => conn.DEFAULT_MSS_V4 | .V6 _ _ => conn.DEFAULT_MSS_V6

private def negotiatedStamp (offer : Bool) (stamps : Option (U32 × U32)) : Option U32 :=
  if offer then stamps.map Prod.fst else none

private def stampMode (stamp : Option U32) : conn.Stamps :=
  if stamp.isSome then .On else .Off

private def stampBytes (stamp : Option U32) : U64 :=
  if stamp.isSome then arrive.TIMESTAMPS_LEN else 0#u64

private theorem exactBind {α β : Type} {x : Result α} {k : α → Result β} {a : α}
    (h : x = ok a) : (do let v ← x; k v) = k a := by rw [h, bind_ok]

private theorem agree_reopen_spec (c : conn.Conn B E)
    (hrec : c.incarnation.congestion.recovery ≠ .Timeout)
    (hpath : c.incarnation.send_cold.path_mss = seq.FAR)
    (hoffer : TcpLayerUser.connSynTimestampOffer c = c.settings.offer_timestamps)
    (hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (mss : Option U16) (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (offered_shift : U8) :
    let ours : U64 := netOursMss c.incarnation.ends.network
    let defMss : U64 := netDefMss c.incarnation.ends.network
    let peer : Nat := match mss with | none => defMss.val | some m => m.val
    let stamp := negotiatedStamp c.settings.offer_timestamps stamps
    let sendMss : Nat := min peer ours.val - (stampBytes stamp).val
    let repair : congestion.Repair := match sack_permitted with | .Yes => .Sack | .No => .Partial
    ∃ mssU64 : U64, ∃ cg : congestion.Congestion, ∃ cm2 : U8,
      arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift =
        ok { c with
          incarnation.cold_mask := cm2,
          incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
          incarnation.recv_cold := if stamp.isSome then { c.incarnation.recv_cold with ts_recent_at := c.now } else c.incarnation.recv_cold,
          incarnation.karn := if stamp.isSome then { c.incarnation.karn with active := false } else c.incarnation.karn,
          incarnation.agreed := { c.incarnation.agreed with
            send_mss := mssU64,
            receive_mss := ours,
            send_shift := optSndShift window_scale,
            receive_shift := optRcvShift window_scale offered_shift,
            stamps := stampMode stamp,
            scaling := optScaling window_scale,
            sack := optSack sack_permitted },
          incarnation.congestion := cg } ∧
      mssU64.val = sendMss ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mssU64 ∧ cg.recover = c.incarnation.send.iss ∧ cg.repair = repair ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      (cm2.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  intro ours defMss peer stamp sendMss repair
  have hours_le : ours.val ≤ 1460 := by
    dsimp only [ours, netOursMss]; cases c.incarnation.ends.network <;> simp only [conn.MSS_V4, conn.MSS_V6] <;> decide
  set peerU64 : U64 := match mss with | none => defMss | some m => UScalar.cast .U64 m
  have hpeer_v : peerU64.val = peer := by
    dsimp only [peerU64, peer]
    cases hm : mss with
    | none => rfl
    | some m =>
      have hb := m.hBounds; change m.val < 2 ^ 16 at hb
      rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨boundedMss, hmss_min, hmss_v⟩ := min64_spec peerU64 ours
  have hmss_path : seq.min64 boundedMss c.incarnation.send_cold.path_mss = ok boundedMss := by
    rw [hpath]; unfold seq.min64
    have hfar : seq.FAR.val = 18446744073709551615 := by simp [seq.FAR, core.num.U64.MAX, U64.rMax]
    have hlt : boundedMss < seq.FAR := by change boundedMss.val < seq.FAR.val; omega
    simp [hlt]
  let mssU64 := core.num.U64.saturating_sub boundedMss (stampBytes stamp)
  have hmss_sub : seq.sub0 boundedMss (stampBytes stamp) = ok mssU64 := rfl
  have hmss_eq : mssU64.val = sendMss := by
    change (core.num.U64.saturating_sub boundedMss (stampBytes stamp)).val =
      min peer ours.val - (stampBytes stamp).val
    rw [TcpLayerScoreboard.sat_val, hmss_v, hpeer_v]
  have hmss_le : mssU64.val ≤ 1460 := by
    rw [hmss_eq]; dsimp only [sendMss]; omega
  obtain ⟨cg, hcg, hcg_wf, hcg_mss, hcg_rec, hcg_rep, hcg_ry, hcg_da, hcg_ss, hcg_cw⟩ :=
    congestion_opened_ok mssU64 c.incarnation.send.iss repair (by omega) hiss_lo hiss_hi
  let c_pre_cm : conn.Conn B E := { c with
    incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
    incarnation.recv_cold := if stamp.isSome then { c.incarnation.recv_cold with ts_recent_at := c.now } else c.incarnation.recv_cold,
    incarnation.karn := if stamp.isSome then { c.incarnation.karn with active := false } else c.incarnation.karn,
    incarnation.agreed := { c.incarnation.agreed with
      send_mss := mssU64,
      receive_mss := ours,
      send_shift := optSndShift window_scale,
      receive_shift := optRcvShift window_scale offered_shift,
      stamps := stampMode stamp,
      scaling := optScaling window_scale,
      sack := optSack sack_permitted },
    incarnation.congestion := cg }
  obtain ⟨cm2, hrcm2, hdef2, _⟩ := refresh_cold_mask_spec iR iM eR eM c_pre_cm
  have hrun : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift =
      ok { c_pre_cm with incarnation.cold_mask := cm2 } := by
    have hmss_run (d : conn.Conn B E)
        (hnet : d.incarnation.ends.network = c.incarnation.ends.network)
        (hoff : TcpLayerUser.connSynTimestampOffer d = c.settings.offer_timestamps)
        (hcap : d.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss) :
        arrive.Conn.send_mss_for iR iM eR eM d mss stamps.isSome = ok mssU64 := by
      unfold arrive.Conn.send_mss_for arrive.Conn.receive_mss
      have hGet (n : fictionet_proto_tcp.segment.Network) :
          conn.Conn.syn_timestamp_offer iR iM eR eM { d with incarnation.ends := { d.incarnation.ends with network := n } }
            = ok c.settings.offer_timestamps :=
        (TcpLayerUser.syn_timestamp_offer_readback iR iM eR eM _).trans (congrArg ok hoff)
      rw [hnet, hcap]
      cases hn : c.incarnation.ends.network <;> cases hm : mss <;>
        simp only [peerU64, defMss, ours, netDefMss, netOursMss, hn, hm] at hmss_min <;>
        simp only [hn, hm, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
      all_goals
        rw [hGet, bind_ok]
        have hbytes : (if c.settings.offer_timestamps && stamps.isSome then arrive.TIMESTAMPS_LEN else 0#u64) =
            stampBytes stamp := by
          cases h : c.settings.offer_timestamps <;> cases hst : stamps <;>
            simp [stamp, negotiatedStamp, stampBytes, h, hst]
        rw [← hbytes] at hmss_sub
        split <;> simp_all only [bind_ok, Bool.false_eq_true, ↓reduceIte, hmss_min, hmss_path]
    let sh1 := optSndShift window_scale
    let sh2 := optRcvShift window_scale offered_shift
    let scale := optScaling window_scale
    have hreceive : arrive.Conn.receive_mss iR iM eR eM c = ok ours := by
      cases hc : c.incarnation.ends.network <;> simp [arrive.Conn.receive_mss, ours, netOursMss, hc, bind_ok]
    unfold arrive.Conn.agree
    rw [hreceive, bind_ok]
    rw [exactBind (a := (sh1, sh2, scale)) (by
      cases window_scale with
      | none => rfl
      | some shift =>
        by_cases hb : shift > 14#u8 <;>
          simp [sh1, sh2, scale, optSndShift, optRcvShift, optScaling, hb, bind_ok])]
    simp only [uncurry_apply_pair]
    have hGet :
        conn.Conn.syn_timestamp_offer iR iM eR eM
          { c with incarnation.agreed := {
              c.incarnation.agreed with
              receive_mss := ours
              send_shift := sh1
              receive_shift := sh2
              scaling := scale } } = ok c.settings.offer_timestamps :=
      (TcpLayerUser.syn_timestamp_offer_readback iR iM eR eM _).trans (congrArg ok hoffer)
    rw [hGet, bind_ok]
    rw [exactBind (a := (stamp.getD c.incarnation.ts_recent, stampMode stamp,
        if stamp.isSome then { c.incarnation.karn with active := false } else c.incarnation.karn,
        if stamp.isSome then { c.incarnation.recv_cold with ts_recent_at := c.now } else c.incarnation.recv_cold, stamps)) (by
      cases hoff : c.settings.offer_timestamps
      all_goals
        cases hst : stamps with
        | none => simp [stamp, negotiatedStamp, stampMode, hoff, hst]
        | some pair =>
          obtain ⟨value, echo⟩ := pair
          simp [stamp, negotiatedStamp, stampMode, hoff, hst])]
    simp only [uncurry_apply_pair]
    have hmss_updated (sk : conn.Sack) :
        arrive.Conn.send_mss_for iR iM eR eM
          { c with
            incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
            incarnation.karn := if stamp.isSome then { c.incarnation.karn with active := false } else c.incarnation.karn,
            incarnation.recv_cold := if stamp.isSome then { c.incarnation.recv_cold with ts_recent_at := c.now } else c.incarnation.recv_cold,
            incarnation.agreed := { c.incarnation.agreed with
              receive_mss := ours, send_shift := sh1, receive_shift := sh2,
              stamps := stampMode stamp, scaling := scale, sack := sk } }
          mss (core.option.Option.is_some stamps) = ok mssU64 :=
      hmss_run _ rfl hoffer rfl
    cases hsp : sack_permitted
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hmss_updated]
      rw [exactBind (a := (c.incarnation.state, match c.incarnation.state with | .SynSent => true | _ => false))
        (by cases c.incarnation.state <;> rfl)]
      simp only [uncurry_apply_pair]
      rw [exactBind (a := false) (by revert hrec; cases c.incarnation.congestion.recovery <;> simp)]
      simp only [repair, hsp] at hcg
      rw [hcg, bind_ok]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      simpa only [c_pre_cm, sh1, sh2, scale, optSack, hsp] using hrcm2
  exact ⟨mssU64, cg, cm2, hrun, hmss_eq, hcg_wf, hcg_mss, hcg_rec, hcg_rep, hcg_ry, hcg_da, hcg_ss,
    by rw [hcg_cw, hmss_eq], hdef2⟩

private def reopenEcn (settings : conn.Settings) (seg : arrive.Seg) : conn.Ecn :=
  if (match settings.offer_ecn with | .On => true | .Off => false) &&
      ((seg.flags &&& arrive.ECE) != 0#u8) && ((seg.flags &&& arrive.CWR) != 0#u8)
  then .On else .Off

private theorem accept_syn_reopen_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E)
    (hclosed : c.incarnation.state = .Closed)
    (mss : Option U16) (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    let cap := (lwB.view c.recv_buffer.storage).length
    let sh := TcpProtoSpec.HostCalls.tcpShiftFor cap
    let ours : U64 := netOursMss ends.network
    let defMss : U64 := netDefMss ends.network
    let peer : Nat := match mss with | none => defMss.val | some m => m.val
    let stamp := negotiatedStamp c.settings.offer_timestamps seg.stamps
    let sendMss : Nat := min peer ours.val - (stampBytes stamp).val
    ∃ txSum txMaxLen shU8 mssU64 cg cm3 irsU64 nxtU64 edge,
      user.Conn.accept_syn iR iM eR eM c mss window_scale sack_permitted seg ends now =
        ok { c with
          incarnation.state := conn.State.SynReceived,
          owes := true,
          incarnation.ack_owed := false,
          changed := true,
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          incarnation.cold_mask := cm3,
          incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
          now := now,
          incarnation.last_ack_sent := nxtU64,
          incarnation.ends := ends,
          incarnation.tx_base_sum := txSum,
          incarnation.tx_max_len := txMaxLen,
          incarnation.agreed := { c.incarnation.agreed with
            send_mss := mssU64,
            receive_mss := ours,
            send_shift := optSndShift window_scale,
            receive_shift := optRcvShift window_scale shU8,
            stamps := stampMode stamp,
            scaling := optScaling window_scale,
            sack := optSack sack_permitted,
            ecn := reopenEcn c.settings seg },
          incarnation.timers := conn.Timers.NONE,
          incarnation.send := { c.incarnation.send with
            iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
            window := core.convert.num.FromU64U16.from seg.window,
            max_window := 0#u64,
            wl1 := irsU64,
            fin := conn.Fin.None },
          incarnation.recv := { c.incarnation.recv with
            irs := irsU64,
            next := nxtU64,
            edge := edge,
            urgent := nxtU64,
            unacknowledged := 0#u8, fin := false },
          early := { c.early with len := 0#usize },
          send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
          recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
          incarnation.congestion := cg,
          incarnation.rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
          incarnation.rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
          incarnation.isn := conn.Isn.Due, incarnation.soft_error := none, incarnation.idle := reopenIdle c.settings,
          incarnation.probes_unanswered := 0#u8,
          incarnation.probe_answered := conn.Answered.No,
          incarnation.last_heard := now,
          incarnation.keep_alive_from := now,
          incarnation.outstanding_since := now,
          incarnation.keep_alive_at := seq.FAR,
          incarnation.user_timeout_at := seq.FAR,
          incarnation.retrans := { c.incarnation.retrans with
            una_since := now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
            r1_advised := false, negative_advice_owed := false },
          incarnation.karn := { c.incarnation.karn with active := false },
          incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
          incarnation.send_cold := conn.SendCold.EMPTY,
          incarnation.has_rx_ack_window := false,
          incarnation.last_rx_ack_window := 0#u16,
          sacked := { c.sacked with len := 0#usize },
          incarnation.recv_cold := { conn.RecvCold.EMPTY with
            consumed := nxtU64, ts_recent_at := if stamp.isSome then now else conn.RecvCold.EMPTY.ts_recent_at },
          incarnation.cc := { cubic := congestion.Cubic.INITIAL } } ∧
      (∃ pc, fictionet_proto_tcp.segment.pseudo_const ends.network = ok pc ∧
        txSum.val = pc.val + ends.local_port.val + ends.remote_port.val) ∧
      fictionet_proto_tcp.segment.max_segment_len ends.network = ok txMaxLen ∧
      shU8.val = sh ∧ shU8.val ≤ 14 ∧
      mssU64.val = sendMss ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mssU64 ∧ cg.recover = seq.CYCLE ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      irsU64.val = seq.CYCLE.val + seg.seq.val ∧
      nxtU64.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      nxtU64.val ≤ edge.val ∧
      edge.val - nxtU64.val ≤ 1073725440 ∧
      edge.val < seq.LIMIT.val - 1 ∧
      edge.val - nxtU64.val ≤ 65535 * 2 ^ (optRcvShift window_scale shU8).val ∧
      edge.val - nxtU64.val ≤ cap ∧
      (cm3.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro cap sh ours defMss peer stamp sendMss
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨pc, hpc, hpcv⟩ := pseudo_const_ok ends.network
  have hlpv : (core.convert.num.FromU64U16.from ends.local_port).val = ends.local_port.val := by
    have hb := ends.local_port.hBounds; change ends.local_port.val < 2 ^ 16 at hb
    change (BitVec.setWidth 64 ends.local_port.bv).toNat = ends.local_port.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hrpv : (core.convert.num.FromU64U16.from ends.remote_port).val = ends.remote_port.val := by
    have hb := ends.remote_port.hBounds; change ends.remote_port.val < 2 ^ 16 at hb
    change (BitVec.setWidth 64 ends.remote_port.bv).toNat = ends.remote_port.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hlp_lt : ends.local_port.val < 65536 := ends.local_port.hBounds
  have hrp_lt : ends.remote_port.val < 65536 := ends.remote_port.hBounds
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := pc)
    (y := core.convert.num.FromU64U16.from ends.local_port) (by rw [hmax64, hlpv]; omega))
  obtain ⟨txSum, htxSum, htxSumv⟩ := ok_of_spec (UScalar.add_spec (x := i2)
    (y := core.convert.num.FromU64U16.from ends.remote_port) (by rw [hmax64, hi2v, hlpv, hrpv]; omega))
  obtain ⟨txMaxLen, htxMaxLen⟩ : ∃ ml, fictionet_proto_tcp.segment.max_segment_len ends.network = ok ml := by
    cases ends.network <;> simp [fictionet_proto_tcp.segment.max_segment_len]
  have hseqv : (core.convert.num.FromU64U32.from seg.seq).val = seg.seq.val := by
    have hb := seg.seq.hBounds; change seg.seq.val < 2 ^ 32 at hb
    change (BitVec.setWidth 64 seg.seq.bv).toNat = seg.seq.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hseq_lt : seg.seq.val < 2 ^ 32 := seg.seq.hBounds
  obtain ⟨irsU64, hirs, hirsv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE)
    (y := core.convert.num.FromU64U32.from seg.seq) (by rw [hmax64, hcyc, hseqv]; omega))
  obtain ⟨nxtU64, hnxt, hnxtv⟩ := ok_of_spec (UScalar.add_spec (x := irsU64) (y := 1#u64)
    (by rw [hmax64, hirsv, hcyc, hseqv]; change _ + 1 ≤ _; omega))
  let c1 : conn.Conn B E := { c with owes := true, incarnation.ends := ends, incarnation.tx_base_sum := txSum, incarnation.tx_max_len := txMaxLen, now := now }
  obtain ⟨shU8, cm1, cg0, hss_ok, hsh_eq, hsh_le, hdef1_zero, hcg0_ry⟩ :=
    start_sending_reset_spec iR iM eR eM lwB c1 hclosed
  let c2 : conn.Conn B E := { c with
    owes := true, incarnation.ack_owed := false, incarnation.keep_alive_owed := conn.KeepAlive.No,
    incarnation.cold_mask := cm1, now := now, incarnation.last_ack_sent := nxtU64,
    incarnation.ends := ends, incarnation.tx_base_sum := txSum, incarnation.tx_max_len := txMaxLen,
    incarnation.agreed := { c.incarnation.agreed with
      send_shift := 0#u8, receive_shift := shU8,
      stamps := conn.Stamps.Off, scaling := conn.Scaling.Off, sack := conn.Sack.Off, ecn := conn.Ecn.Off },
    incarnation.timers := conn.Timers.NONE,
    incarnation.send := { c.incarnation.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := 0#u64, max_window := 0#u64,
            fin := conn.Fin.None },
    incarnation.recv := { c.incarnation.recv with
      irs := irsU64, next := nxtU64, edge := nxtU64, urgent := nxtU64,
      unacknowledged := 0#u8, fin := false },
    early := { c.early with len := 0#usize },
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
    incarnation.congestion := cg0,
    incarnation.rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    incarnation.rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
    incarnation.isn := conn.Isn.Due, incarnation.soft_error := none, incarnation.idle := reopenIdle c.settings, incarnation.probes_unanswered := 0#u8, incarnation.probe_answered := conn.Answered.No,
    incarnation.last_heard := now, incarnation.keep_alive_from := now, incarnation.outstanding_since := now,
    incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
    incarnation.retrans := { c.incarnation.retrans with
      una_since := now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
      r1_advised := false, negative_advice_owed := false },
    incarnation.karn := { c.incarnation.karn with active := false }, incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
    incarnation.send_cold := conn.SendCold.EMPTY, incarnation.has_rx_ack_window := false, incarnation.last_rx_ack_window := 0#u16,
    sacked := { c.sacked with len := 0#usize },
    incarnation.recv_cold := { conn.RecvCold.EMPTY with consumed := nxtU64 },
    incarnation.cc := { cubic := congestion.Cubic.INITIAL } }
  obtain ⟨mssU64, cg, cm2, hagree_ok, hmss_eq, hcg_wf, hcg_mss, hcg_rec, _, hcg_ry, hcg_da, hcg_ss, hcg_cw, hdef2⟩ :=
    agree_reopen_spec iR iM eR eM c2 (by simp [c2, hcg0_ry])
      (by simp [c2, conn.SendCold.EMPTY])
      (by simp [TcpLayerUser.connSynTimestampOffer, c2, hclosed, conn.SendCold.EMPTY]) (Nat.le_refl _)
      (by change seq.CYCLE.val < seq.LIMIT.val; omega)
      mss window_scale seg.stamps sack_permitted shU8
  let c3 : conn.Conn B E := { c2 with
    incarnation.state := conn.State.SynReceived,
    incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
    incarnation.recv_cold := if stamp.isSome then { c2.incarnation.recv_cold with ts_recent_at := now } else c2.incarnation.recv_cold,
    incarnation.karn := if stamp.isSome then { c2.incarnation.karn with active := false } else c2.incarnation.karn,
    incarnation.cold_mask := cm2,
    incarnation.agreed := { c.incarnation.agreed with
      send_mss := mssU64, receive_mss := ours,
      send_shift := optSndShift window_scale, receive_shift := optRcvShift window_scale shU8,
      stamps := stampMode stamp, scaling := optScaling window_scale,
      sack := optSack sack_permitted, ecn := reopenEcn c.settings seg },
    incarnation.send := { c2.incarnation.send with
      window := core.convert.num.FromU64U16.from seg.window,
      max_window := 0#u64,
      wl1 := irsU64 },
    incarnation.congestion := cg }
  obtain ⟨cm3, hrcm3, hdef3, _⟩ := refresh_cold_mask_spec iR iM eR eM c3
  let c4 : conn.Conn B E := { c3 with incarnation.cold_mask := cm3 }
  have hrcvSh_le : (optRcvShift window_scale shU8).val ≤ 14 := by
    unfold optRcvShift; cases window_scale with | none => simp | some _ => exact hsh_le
  have hnxt_lt34 : nxtU64.val < 2 ^ 34 := by
    have h1v : (1#u64).val = 1 := rfl; omega
  obtain ⟨edge, hedge_ok, hedge_ge, hedge_diff, hedge_lim, hedge_sh, hedge_cap⟩ :=
    offer_window_fresh_ok iR iM eR eM lwB c4 rfl rfl hnxt_lt34 hrcvSh_le
  let c_out : conn.Conn B E := { c4 with incarnation.recv := { c2.incarnation.recv with edge := edge }, changed := true }
  have hrun : user.Conn.accept_syn iR iM eR eM c mss window_scale sack_permitted seg ends now = ok c_out := by
    unfold user.Conn.accept_syn
    rw [hpc, bind_ok, lift, bind_ok, hi2, bind_ok, lift, bind_ok, htxSum, bind_ok, htxMaxLen, bind_ok]
    change Std.bind (user.Conn.start_sending iR iM eR eM c1) _ = _
    have hcap_ok : ring.Ring.capacity iR iM { c.recv_buffer with start := 0#usize, len := 0#usize } =
        ok (Slice.len (lwB.view c.recv_buffer.storage)) := by
      unfold ring.Ring.capacity; rw [lwB.as_ref, bind_ok]
    have hsf_ok : output.shift_for (Slice.len (lwB.view c.recv_buffer.storage)) = ok shU8 := by
      unfold output.shift_for
      obtain ⟨sh2, hsh2_ok, _⟩ :=
        shift_for_loop_ok (Slice.len (lwB.view c.recv_buffer.storage)) 0#u8 14 (by simp) (by simp)
      have hsh2_eq := TcpLayerTopStart.output_shift_for_spec (Slice.len (lwB.view c.recv_buffer.storage)) sh2 hsh2_ok
      rw [Slice.len_val] at hsh2_eq
      have hEq : sh2 = shU8 := UScalar.eq_of_val_eq (hsh2_eq.trans hsh_eq.symm)
      rw [hsh2_ok, hEq]
    rw [hss_ok, bind_ok, hcap_ok, bind_ok, hsf_ok, bind_ok, lift, bind_ok, hirs, bind_ok, hnxt, bind_ok]
    have hss_eq : ({ c1 with
      incarnation.ack_owed := false, incarnation.cold_mask := cm1, incarnation.keep_alive_owed := conn.KeepAlive.No,
      incarnation.probes_unanswered := 0#u8, incarnation.probe_answered := conn.Answered.No,
      incarnation.last_heard := now, incarnation.keep_alive_from := now, incarnation.outstanding_since := now,
      incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
      incarnation.agreed := c2.incarnation.agreed, incarnation.timers := conn.Timers.NONE, incarnation.send := c2.incarnation.send,
      incarnation.recv := c2.incarnation.recv, early := c2.early, send_buffer := c2.send_buffer,
      recv_buffer := c2.recv_buffer, incarnation.congestion := cg0, incarnation.rtt := c2.incarnation.rtt, incarnation.rtt_config := c2.incarnation.rtt_config,
      incarnation.isn := conn.Isn.Due, incarnation.soft_error := none, incarnation.idle := reopenIdle c.settings, reset := c.reset, incarnation.retrans := c2.incarnation.retrans, incarnation.karn := c2.incarnation.karn,
      incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
      incarnation.send_cold := conn.SendCold.EMPTY, incarnation.has_rx_ack_window := false, incarnation.last_rx_ack_window := 0#u16,
      sacked := c2.sacked,
      incarnation.recv_cold := c2.incarnation.recv_cold, incarnation.last_ack_sent := nxtU64, incarnation.cc := c2.incarnation.cc } : conn.Conn B E) = c2 := by
      rfl
    change Std.bind (arrive.Conn.agree iR iM eR eM _ mss window_scale seg.stamps sack_permitted shU8) _ = _
    rw [hss_eq, hagree_ok, bind_ok]
    simp only [c2, arrive_has_spec, lift, bind_ok]
    cases hecn : c.settings.offer_ecn <;>
      by_cases hflags : (((seg.flags &&& arrive.ECE) != 0#u8) &&
        ((seg.flags &&& arrive.CWR) != 0#u8)) = true <;>
      simp only [hecn, bind_ok, Bool.false_and, Bool.true_and, Bool.false_eq_true, hflags, ↓reduceIte]
    all_goals
      simp only [c4, c3, c2, reopenEcn, hecn, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, hflags, ↓reduceIte] at hrcm3 hedge_ok
      rw [hrcm3, bind_ok, hedge_ok, bind_ok]
      simp only [c_out, c4, c3, c2, reopenEcn, hecn, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, hflags, ↓reduceIte]
  have hdef_zero : (cm3.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef3, hdef2]; exact hdef1_zero
  refine ⟨txSum, txMaxLen, shU8, mssU64, cg, cm3, irsU64, nxtU64, edge,
    ?_, ⟨pc, hpc, by omega⟩, htxMaxLen, hsh_eq, hsh_le, hmss_eq, hcg_wf, hcg_mss, hcg_rec,
    hcg_ry, hcg_da, hcg_ss, hcg_cw, by omega, by have h1v : (1#u64).val = 1 := rfl; omega,
    hedge_ge, hedge_diff, hedge_lim, hedge_sh, hedge_cap, hdef_zero⟩
  rw [hrun]
  cases hh : (negotiatedStamp c.settings.offer_timestamps seg.stamps).isSome <;>
    simp [c_out, c4, c3, c2, stamp, hh]

/-- Total, named-projection specification of `arrive.Conn.reopen_from_time_wait`
(RFC 6191 §2 / RFC 9293 §3.6.1 MAY-2). -/
theorem reopen_from_time_wait_frame_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    let cap := (lwB.view c.recv.buffer.storage).length
    let sh := TcpProtoSpec.HostCalls.tcpShiftFor cap
    let ours : U64 := match ends.network with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6
    let defMss : U64 := match ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4 | .V6 _ _ => conn.DEFAULT_MSS_V6
    let peer : Nat := match decoded.options.mss with | none => defMss.val | some m => m.val
    let stamp := negotiatedStamp (TcpLayerTier1.rowTsForNew c) seg.stamps
    let sendMss : Nat := min peer ours.val - (stampBytes stamp).val
    let sndShift : Nat := match decoded.options.window_scale with | none => 0 | some s => min s.val 14
    let rcvShift : Nat := match decoded.options.window_scale with | none => 0 | some _ => sh
    ∃ c', arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c' ∧
      c'.state = conn.State.SynReceived ∧
      c'.owes = true ∧ c'.ack_owed = false ∧ c'.changed = true ∧
      c'.ends = ends ∧ c'.now = now ∧ c'.generation = c.generation ∧ c'.bound = c.bound ∧
      c'.opened = conn.Opened.Active ∧ c'.isn = conn.Isn.Due ∧
      c'.reset = c.reset ∧ c'.timers = conn.Timers.NONE ∧
      c'.nagle = conn.Nagle.On ∧ c'.idle = conn.Idle.Off ∧ c'.ack_delay_ms = 0#u64 ∧
      c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR ∧
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
      c'.keep_alive_owed = conn.KeepAlive.No ∧
      c'.retrans.r2_ms = conn.RetransLimits.DEFAULT.r2_ms ∧
      c'.retrans.r1_advised = false ∧ c'.retrans.negative_advice_owed = false ∧
      c'.retrans.una_since = now ∧
      c'.retrans.probe_since = seq.FAR ∧ c'.retrans.probe_seen = false ∧
      c'.tos = 0#u8 ∧ c'.hop_limit = none ∧
      c'.reports = { c.reports with enabled := conn.ReportSwitch.On } ∧
      c'.challenge = conn.ChallengeLimit.DEFAULT ∧
      c'.ecn = conn.EcnState.OFF ∧ c'.cc = conn.Cc.DEFAULT ∧
      c'.offer_timestamps = stamp.isSome ∧
      c'.send.iss = seq.CYCLE ∧ c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧ c'.send.max = seq.CYCLE ∧ c'.send.wl2 = seq.CYCLE ∧
      c'.send.window.val = seg.window.val ∧ c'.send.max_window = 0#u64 ∧
      c'.send.wl1.val = seq.CYCLE.val + seg.seq.val ∧
      c'.send.fin = conn.Fin.None ∧
      c'.send.buffer = { c.send.buffer with start := 0#usize, len := 0#usize } ∧
      c'.send_cold = { conn.SendCold.EMPTY with ts_offset := c.send_cold.ts_offset } ∧
      c'.sacked = { c.sacked with len := 0#usize } ∧
      c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      c'.recv.urgent = c'.recv.next ∧
      c'.recv_cold = { conn.RecvCold.EMPTY with
        consumed := c'.recv.next, ts_recent_at := if stamp.isSome then now else conn.RecvCold.EMPTY.ts_recent_at } ∧
      c'.last_ack_sent = c'.recv.next ∧
      c'.recv.fin = false ∧ c'.recv.unacknowledged = 0#u8 ∧
      c'.recv.buffer = { c.recv.buffer with start := 0#usize, len := 0#usize } ∧
      c'.recv.early = { c.recv.early with len := 0#usize } ∧
      c'.recv.next.val ≤ c'.recv.edge.val ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073725440 ∧
      c'.recv.edge.val < seq.LIMIT.val - 1 ∧
      c'.agreed.send_mss.val = sendMss ∧
      c'.agreed.receive_mss = ours ∧
      c'.agreed.send_shift.val = sndShift ∧
      c'.agreed.receive_shift.val = rcvShift ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.stamps = stampMode stamp ∧
      c'.agreed.scaling = (match decoded.options.window_scale with | none => conn.Scaling.Off | some _ => conn.Scaling.On) ∧
      c'.agreed.sack = (match decoded.options.sack_permitted with | .Yes => conn.Sack.On | .No => conn.Sack.Off) ∧
      c'.agreed.ecn = conn.Ecn.Off ∧
      c'.karn = { c.karn with active := false } ∧
      c'.keep_alive_from = now ∧ c'.outstanding_since = now ∧ c'.last_heard = now ∧
      c'.probes_unanswered = 0#u8 ∧ c'.probe_answered = conn.Answered.No ∧
      TxChecksumAndMtuOk c' ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      c'.congestion.mss = c'.agreed.send_mss ∧
      c'.congestion.recover = seq.CYCLE ∧
      c'.congestion.recovery = congestion.Recovery.None ∧
      c'.congestion.duplicate_acks = 0#u64 ∧
      c'.congestion.ssthresh.val = 1073725440 ∧
      c'.congestion.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      (RttProofs.config c'.rtt_config).Valid ∧
      1000 ≤ c'.rtt_config.minimum.val ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      ColdMaskSound c' ∧
      c'.reopen = {
        from_tw := true,
        tw_at_far := false,
        prev_max := c.send.max,
        saved := {
          active := true,
          tw_at_far := c.reopen.tw_at_far,
          time_wait_at := c.timers.time_wait,
          recv_next := c.recv.next,
          recv_irs := c.recv.irs,
          recv_edge := c.recv.edge,
          recv_urgent := c.recv.urgent,
          last_ack_sent := c.last_ack_sent,
          has_rx_ack_window := c.has_rx_ack_window,
          last_rx_ack_window := c.last_rx_ack_window,
          send_fin := c.send.fin,
          send_iss := c.send.iss,
          send_max := c.send.max,
          send_max_window := c.send.max_window,
          send_window := c.send.window,
          send_wl1 := c.send.wl1,
          send_wl2 := c.send.wl2,
          cc_state := c.congestion,
          ecn := c.ecn,
          send_cold := c.send_cold,
          probe_answered := c.probe_answered,
          rtt := c.rtt,
          ts_recent := c.ts_recent,
          ts_recent_at := c.recv_cold.ts_recent_at,
          agreed := c.agreed,
          tos := c.tos,
          hop_limit := c.hop_limit,
          nagle := c.nagle,
          reports_enabled := c.reports.enabled,
          r2_ms := c.retrans.r2_ms,
          user_timeout_ms := c.user_timeout_ms,
          keep_alive_ms := c.keep_alive_ms,
          algorithm := c.cc.algorithm,
          opened := c.opened,
          challenge := c.challenge,
          offer := if c.offer_timestamps then conn.Stamps.On else conn.Stamps.Off } } ∧
      c'.retrans.retransmissions = 0#u8 ∧
      c'.retrans.r2_syn_ms = 180000#u64 ∧
      c'.has_rx_ack_window = false ∧
      c'.rtt = { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false } ∧
      c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ rcvShift ∧
      c'.recv.edge.val - c'.recv.next.val ≤ cap := by
  intro cap sh ours defMss peer stamp sendMss sndShift rcvShift
  let reopen0 := { c.reopen with tw_at_far := false }
  let c0 : conn.Conn B E := { c with reopen := reopen0 }
  obtain ⟨cm0, hreset, _, _⟩ := reset_settings_spec iR iM eR eM c0
  let c_reset : conn.Conn B E := { c0 with
    cold_mask := cm0,
    keep_alive_owed := conn.KeepAlive.No,
    nagle := conn.Nagle.On,
    idle := conn.Idle.Off,
    ack_delay_ms := 0#u64,
    keep_alive_ms := seq.FAR,
    user_timeout_ms := seq.FAR,
    keep_alive_at := seq.FAR,
    user_timeout_at := seq.FAR,
    retrans := conn.RetransLimits.DEFAULT,
    tos := 0#u8,
    hop_limit := none,
    reports := { c.reports with enabled := conn.ReportSwitch.On },
    challenge := conn.ChallengeLimit.DEFAULT,
    ecn := conn.EcnState.OFF,
    cc := conn.Cc.DEFAULT,
    offer_timestamps := false }
  let c_rst : conn.Conn B E := { c_reset with offer_timestamps := TcpLayerTier1.rowTsForNew c }
  obtain ⟨txSum, txMaxLen, shU8, mssU64, cg, cm3, irsU64, nxtU64, edge,
    hacc, hpc, hml, hsh_eq, hsh_le, hmss_eq, hcg_wf, hcg_mss, hcg_rec,
    hcg_ry, hcg_da, hcg_ss, hcg_cw, hirsv, hnxtv, hedge_ge, hedge_diff, hedge_lim, hedge_sh, hedge_cap, hdef3_zero⟩ :=
    accept_syn_reopen_spec iR iM eR eM lwB c_rst rfl rfl rfl
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends now
  let c_acc : conn.Conn B E := { c_rst with
    state := conn.State.SynReceived,
    owes := true,
    ack_owed := false,
    changed := true,
    keep_alive_owed := conn.KeepAlive.No,
    cold_mask := cm3,
    ts_recent := stamp.getD c.ts_recent,
    now := now,
    last_ack_sent := nxtU64,
    ends := ends,
    tx_base_sum := txSum,
    tx_max_len := txMaxLen,
    agreed := { c_rst.agreed with
      send_mss := mssU64, receive_mss := netOursMss ends.network,
      send_shift := optSndShift decoded.options.window_scale,
      receive_shift := optRcvShift decoded.options.window_scale shU8,
      stamps := stampMode stamp, scaling := optScaling decoded.options.window_scale,
      sack := optSack decoded.options.sack_permitted, ecn := conn.Ecn.Off },
    timers := conn.Timers.NONE,
    send := { c_rst.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := core.convert.num.FromU64U16.from seg.window,
      max_window := 0#u64,
      wl1 := irsU64,
      buffer := { c_rst.send.buffer with start := 0#usize, len := 0#usize },
      fin := conn.Fin.None },
    recv := { c_rst.recv with
      irs := irsU64, next := nxtU64, edge := edge, urgent := nxtU64,
      buffer := { c_rst.recv.buffer with start := 0#usize, len := 0#usize },
      unacknowledged := 0#u8, fin := false,
      early := { c_rst.recv.early with len := 0#usize } },
    congestion := cg,
    rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
    isn := conn.Isn.Due,
    probes_unanswered := 0#u8,
    probe_answered := conn.Answered.No,
    last_heard := now,
    keep_alive_from := now,
    outstanding_since := now,
    keep_alive_at := seq.FAR,
    user_timeout_at := seq.FAR,
    retrans := { c_rst.retrans with
      una_since := now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
      r1_advised := false, negative_advice_owed := false },
    karn := { c_rst.karn with active := false },
    ecn := conn.EcnState.OFF,
    send_cold := conn.SendCold.EMPTY,
    has_rx_ack_window := false,
    last_rx_ack_window := 0#u16,
    sacked := { c_rst.sacked with len := 0#usize },
    recv_cold := { conn.RecvCold.EMPTY with
      consumed := nxtU64, ts_recent_at := if stamp.isSome then now else conn.RecvCold.EMPTY.ts_recent_at },
    cc := { c_rst.cc with cubic := congestion.Cubic.INITIAL } }
  let reopen_final := {
    c.reopen with
    from_tw := true,
    tw_at_far := false,
    prev_max := c.send.max,
    saved := {
      active := true,
      tw_at_far := c.reopen.tw_at_far,
      time_wait_at := c.timers.time_wait,
      recv_next := c.recv.next,
      recv_irs := c.recv.irs,
      recv_edge := c.recv.edge,
      recv_urgent := c.recv.urgent,
      last_ack_sent := c.last_ack_sent,
      has_rx_ack_window := c.has_rx_ack_window,
      last_rx_ack_window := c.last_rx_ack_window,
      send_fin := c.send.fin,
      send_iss := c.send.iss,
      send_max := c.send.max,
      send_max_window := c.send.max_window,
      send_window := c.send.window,
      send_wl1 := c.send.wl1,
      send_wl2 := c.send.wl2,
      cc_state := c.congestion,
      ecn := c.ecn,
      send_cold := c.send_cold,
      probe_answered := c.probe_answered,
      rtt := c.rtt,
      ts_recent := c.ts_recent,
      ts_recent_at := c.recv_cold.ts_recent_at,
      agreed := c.agreed,
      tos := c.tos,
      hop_limit := c.hop_limit,
      nagle := c.nagle,
      reports_enabled := c.reports.enabled,
      r2_ms := c.retrans.r2_ms,
      user_timeout_ms := c.user_timeout_ms,
      keep_alive_ms := c.keep_alive_ms,
      algorithm := c.cc.algorithm,
      opened := c.opened,
      challenge := c.challenge,
      offer := if c.offer_timestamps then conn.Stamps.On else conn.Stamps.Off } }
  let c_pre_cm4 : conn.Conn B E := { c_acc with
    agreed := { c_acc.agreed with stamps := stampMode stamp },
    opened := conn.Opened.Active,
    send_cold := { c_acc.send_cold with ts_offset := c.send_cold.ts_offset },
    offer_timestamps := stamp.isSome,
    reopen := reopen_final }
  obtain ⟨cm4, hrcm4, hdef4, hcms4⟩ := refresh_cold_mask_spec iR iM eR eM c_pre_cm4
  let c_final : conn.Conn B E := { c_pre_cm4 with cold_mask := cm4 }
  have hrun : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c_final := by
    unfold arrive.Conn.reopen_from_time_wait
    rw [exactBind (a := if c.offer_timestamps then conn.Stamps.On else conn.Stamps.Off)
      (by cases c.offer_timestamps <;> rfl)]
    change Std.bind (user.Conn.reset_settings iR iM eR eM c0) _ = _
    have hreset_eq : user.Conn.reset_settings iR iM eR eM c0 = ok c_reset := hreset
    rw [hreset_eq, bind_ok]
    have haccept : user.Conn.accept_syn iR iM eR eM
        { c_reset with offer_timestamps := TcpLayerTier1.rowTsForNew c } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg ends now = ok c_acc := hacc
    unfold TcpLayerTier1.rowTsForNew at haccept
    rw [haccept, bind_ok]
    have hstamp : c_acc.agreed.stamps = stampMode stamp := rfl
    rw [hstamp]
    apply Eq.trans _ hrcm4
    cases hst : stamp <;>
      simp only [c_pre_cm4, hst, stampMode, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] <;>
      rfl
  have hdef_zero : (cm4.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef4]; exact hdef3_zero
  have hwinv : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
    have hb := seg.window.hBounds; change seg.window.val < 2 ^ 16 at hb
    change (BitVec.setWidth 64 seg.window.bv).toNat = seg.window.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsndSh_v : (optSndShift decoded.options.window_scale).val = sndShift := by
    dsimp only [optSndShift, sndShift]
    cases hws : decoded.options.window_scale with
    | none => simp
    | some s =>
      by_cases h14 : s > 14#u8
      · have h14v : 14 < s.val := h14; simp only [h14, ↓reduceIte]; change 14 = min s.val 14; omega
      · have h14v : ¬ (14 < s.val) := h14; simp only [h14, ↓reduceIte]; omega
  have hrcvSh_v : (optRcvShift decoded.options.window_scale shU8).val = rcvShift := by
    dsimp only [optRcvShift, rcvShift]
    cases hws : decoded.options.window_scale with
    | none => simp
    | some _ => exact hsh_eq
  have hrcvSh_le : (optRcvShift decoded.options.window_scale shU8).val ≤ 14 := by
    dsimp only [optRcvShift]; cases decoded.options.window_scale with | none => simp | some _ => exact hsh_le
  have hscal_eq : optScaling decoded.options.window_scale =
      (match decoded.options.window_scale with | none => conn.Scaling.Off | some _ => conn.Scaling.On) := by
    unfold optScaling; cases decoded.options.window_scale <;> rfl
  have hsack_eq : optSack decoded.options.sack_permitted =
      (match decoded.options.sack_permitted with | .Yes => conn.Sack.On | .No => conn.Sack.Off) := by
    unfold optSack; cases decoded.options.sack_permitted <;> rfl
  have hours_eq : netOursMss ends.network = ours := rfl
  have hrtt_cfg_valid :
      (RttProofs.config { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }).Valid := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro mx hmx; simp [RttProofs.config] at hmx; subst hmx; decide
  have hrtt_bounded :
      (RttProofs.tcp { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false }).Bounded := by
    have hrep : (RttProofs.config { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }).Representable := by
      refine ⟨by decide, by decide, by decide, ?_⟩
      intro mx hmx; simp [RttProofs.config] at hmx; subst hmx; decide
    exact RttSpec.FiniteTcp.initial_bounded ⟨_, hrtt_cfg_valid⟩ hrep
  have hcc_def : c_final.cc = conn.Cc.DEFAULT := by
    simp [c_final, c_pre_cm4, c_acc, c_rst, c_reset, conn.Cc.DEFAULT]
  refine ⟨c_final, hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcc_def, rfl,
    rfl, rfl, rfl, rfl, rfl, hwinv, rfl, hirsv, rfl, rfl, rfl, rfl,
    hirsv, hnxtv, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hedge_ge, hedge_diff, hedge_lim, hmss_eq, hours_eq, hsndSh_v, hrcvSh_v, hrcvSh_le, rfl, hscal_eq, hsack_eq, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨hpc, hml⟩,
    hcg_wf, hcg_mss, hcg_rec, hcg_ry, hcg_da, hcg_ss,
    hcg_cw, hrtt_cfg_valid, by change 1000 ≤ (1000#u64).val; decide, hrtt_bounded,
    by change 1000 ≤ (1000#u128).val; decide, by change (1000#u128).val ≤ 60000; decide,
    hdef_zero, hcms4, rfl, rfl,
    by simp [c_final, c_pre_cm4, c_acc, c_rst, c_reset, conn.RetransLimits.DEFAULT, conn.MIN_R2_SYN_MS],
    rfl, rfl, rfl,
    by rw [← hrcvSh_v]; exact hedge_sh, hedge_cap⟩

theorem reopen_from_time_wait_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    let cap := (lwB.view c.recv.buffer.storage).length
    let sh := TcpProtoSpec.HostCalls.tcpShiftFor cap
    let ours : U64 := match ends.network with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6
    let defMss : U64 := match ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4 | .V6 _ _ => conn.DEFAULT_MSS_V6
    let peer : Nat := match decoded.options.mss with | none => defMss.val | some m => m.val
    let stamp := negotiatedStamp (TcpLayerTier1.rowTsForNew c) seg.stamps
    let sendMss : Nat := min peer ours.val - (stampBytes stamp).val
    let sndShift : Nat := match decoded.options.window_scale with | none => 0 | some s => min s.val 14
    let rcvShift : Nat := match decoded.options.window_scale with | none => 0 | some _ => sh
    ∃ c', arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c' ∧
      c'.state = conn.State.SynReceived ∧
      c'.owes = true ∧ c'.ack_owed = false ∧ c'.changed = true ∧
      c'.ends = ends ∧ c'.now = now ∧ c'.generation = c.generation ∧ c'.bound = c.bound ∧
      c'.opened = conn.Opened.Active ∧ c'.isn = conn.Isn.Due ∧
      c'.reset = c.reset ∧ c'.timers = conn.Timers.NONE ∧
      c'.nagle = conn.Nagle.On ∧ c'.idle = conn.Idle.Off ∧ c'.ack_delay_ms = 0#u64 ∧
      c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR ∧
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
      c'.keep_alive_owed = conn.KeepAlive.No ∧
      c'.retrans.r2_ms = conn.RetransLimits.DEFAULT.r2_ms ∧
      c'.retrans.r1_advised = false ∧ c'.retrans.negative_advice_owed = false ∧
      c'.retrans.una_since = now ∧
      c'.retrans.probe_since = seq.FAR ∧ c'.retrans.probe_seen = false ∧
      c'.tos = 0#u8 ∧ c'.hop_limit = none ∧
      c'.reports = { c.reports with enabled := conn.ReportSwitch.On } ∧
      c'.challenge = conn.ChallengeLimit.DEFAULT ∧
      c'.ecn = conn.EcnState.OFF ∧ c'.cc = conn.Cc.DEFAULT ∧
      c'.offer_timestamps = stamp.isSome ∧
      c'.send.iss = seq.CYCLE ∧ c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧ c'.send.max = seq.CYCLE ∧ c'.send.wl2 = seq.CYCLE ∧
      c'.send.window.val = seg.window.val ∧ c'.send.max_window = 0#u64 ∧
      c'.send.wl1.val = seq.CYCLE.val + seg.seq.val ∧
      c'.send.fin = conn.Fin.None ∧
      c'.send.buffer = { c.send.buffer with start := 0#usize, len := 0#usize } ∧
      c'.send_cold = { conn.SendCold.EMPTY with ts_offset := c.send_cold.ts_offset } ∧
      c'.sacked = { c.sacked with len := 0#usize } ∧
      c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      c'.recv.urgent = c'.recv.next ∧
      c'.recv_cold = { conn.RecvCold.EMPTY with
        consumed := c'.recv.next, ts_recent_at := if stamp.isSome then now else conn.RecvCold.EMPTY.ts_recent_at } ∧
      c'.last_ack_sent = c'.recv.next ∧
      c'.recv.fin = false ∧ c'.recv.unacknowledged = 0#u8 ∧
      c'.recv.buffer = { c.recv.buffer with start := 0#usize, len := 0#usize } ∧
      c'.recv.early = { c.recv.early with len := 0#usize } ∧
      c'.recv.next.val ≤ c'.recv.edge.val ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073725440 ∧
      c'.recv.edge.val < seq.LIMIT.val - 1 ∧
      c'.agreed.send_mss.val = sendMss ∧
      c'.agreed.receive_mss = ours ∧
      c'.agreed.send_shift.val = sndShift ∧
      c'.agreed.receive_shift.val = rcvShift ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.stamps = stampMode stamp ∧
      c'.agreed.scaling = (match decoded.options.window_scale with | none => conn.Scaling.Off | some _ => conn.Scaling.On) ∧
      c'.agreed.sack = (match decoded.options.sack_permitted with | .Yes => conn.Sack.On | .No => conn.Sack.Off) ∧
      c'.agreed.ecn = conn.Ecn.Off ∧
      c'.karn = { c.karn with active := false } ∧
      c'.keep_alive_from = now ∧ c'.outstanding_since = now ∧ c'.last_heard = now ∧
      c'.probes_unanswered = 0#u8 ∧ c'.probe_answered = conn.Answered.No ∧
      TxChecksumAndMtuOk c' ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      c'.congestion.mss = c'.agreed.send_mss ∧
      c'.congestion.recover = seq.CYCLE ∧
      c'.congestion.recovery = congestion.Recovery.None ∧
      c'.congestion.duplicate_acks = 0#u64 ∧
      c'.congestion.ssthresh.val = 1073725440 ∧
      c'.congestion.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      (RttProofs.config c'.rtt_config).Valid ∧
      1000 ≤ c'.rtt_config.minimum.val ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      ColdMaskSound c' ∧
      c'.reopen = {
        from_tw := true,
        tw_at_far := false,
        prev_max := c.send.max,
        saved := {
          active := true,
          tw_at_far := c.reopen.tw_at_far,
          time_wait_at := c.timers.time_wait,
          recv_next := c.recv.next,
          recv_irs := c.recv.irs,
          recv_edge := c.recv.edge,
          recv_urgent := c.recv.urgent,
          last_ack_sent := c.last_ack_sent,
          has_rx_ack_window := c.has_rx_ack_window,
          last_rx_ack_window := c.last_rx_ack_window,
          send_fin := c.send.fin,
          send_iss := c.send.iss,
          send_max := c.send.max,
          send_max_window := c.send.max_window,
          send_window := c.send.window,
          send_wl1 := c.send.wl1,
          send_wl2 := c.send.wl2,
          cc_state := c.congestion,
          ecn := c.ecn,
          send_cold := c.send_cold,
          probe_answered := c.probe_answered,
          rtt := c.rtt,
          ts_recent := c.ts_recent,
          ts_recent_at := c.recv_cold.ts_recent_at,
          agreed := c.agreed,
          tos := c.tos,
          hop_limit := c.hop_limit,
          nagle := c.nagle,
          reports_enabled := c.reports.enabled,
          r2_ms := c.retrans.r2_ms,
          user_timeout_ms := c.user_timeout_ms,
          keep_alive_ms := c.keep_alive_ms,
          algorithm := c.cc.algorithm,
          opened := c.opened,
          challenge := c.challenge,
          offer := if c.offer_timestamps then conn.Stamps.On else conn.Stamps.Off } } := by
  obtain ⟨c0, hrun0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43,
    h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58,
    h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, hidden1,
    hidden2, hidden3, hidden4, hidden5, hidden6, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88,
    extra1, extra2, extra3, extra4, extra5, extra6, extra7⟩ :=
    reopen_from_time_wait_frame_spec iR iM eR eM lwB c decoded seg ends now
  exact ⟨c0, hrun0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43,
    h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58,
    h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, hidden1,
    hidden2, hidden3, hidden4, hidden5, hidden6, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88⟩


/-- Reopening saves the previous incarnation's actual estimator. -/
theorem reopen_saved_rtt (lwB : PoolProofs.Lawful iR iM)
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.reopen.saved.rtt = c.rtt := by
  obtain ⟨actual, selected, facts⟩ := reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  have same : actual = c' := TcpLayerScoreboard.ok_inj (selected.symm.trans run)
  subst actual
  repeat (obtain ⟨_, facts⟩ := facts)
  exact congrArg (fun state : conn.ReopenState => state.saved.rtt) facts

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls in
/-- The saved estimator keeps its old owner's prefix, excluding the SYN
that starts the new reopened incarnation. -/
theorem reopen_saved_estimate_containment (lwB : PoolProofs.Lawful iR iM)
    {c c' : conn.Conn B E} {inc prev : Inc Msg}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (ownerPrefix : entries prev.log.dropLast = entries inc.log)
    (prior : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (agreed : prev.agreed = inc.agreed)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.reopen.saved.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate := by
  rw [reopen_saved_rtt iR iM eR eM lwB run, ownerPrefix, agreed]
  exact prior

#print axioms reopen_saved_rtt
#print axioms reopen_saved_estimate_containment

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls in
theorem reopen_saved_path_room
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E}
    {inc prev : Inc Msg} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (protoPrefix : prev.proto.dropLast = inc.proto)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.reopen.from_tw = true ∧ c'.reopen.saved.active = true ∧
      ∀ e ∈ prev.proto.dropLast, ∀ t n,
        (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
          fixedHeaderLen + 12 ≤ n := by
  obtain ⟨got, gotRun, facts⟩ := reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  have same : got = c' := TcpLayerScoreboard.ok_inj (gotRun.symm.trans run)
  subst got
  repeat (obtain ⟨_, facts⟩ := facts)
  refine ⟨congrArg conn.ReopenState.from_tw facts, congrArg (fun r => r.saved.active) facts, ?_⟩
  rw [protoPrefix]
  exact matched.path_room


end conn

section host
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `Tcp.row_would_owe_reset` on a Phase 3 or Phase 2 row (`IsClosingState` or
`IsOpenDataState`): always `ok false` in 2H (since `tick_row_for_take` runs
before `row_would_owe_reset`). -/
theorem row_would_owe_reset_phase3_spec (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hst : IsClosingState row.state ∨ IsOpenDataState row.state) :
    Tcp.row_would_owe_reset mem s at_ seg = ok false := by
  unfold Tcp.row_would_owe_reset
  rw [hrow, bind_ok]
  dsimp only
  rw [arrive_has_spec, bind_ok]
  cases ((seg.flags &&& arrive.RST) != 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hst with h | h <;> cases hs : row.state <;> simp [IsClosingState, IsOpenDataState, hs] at h ⊢
  · rfl

end host

#print axioms TcpLayerTopCloseArriveSpec.reopen_from_time_wait_frame_spec
#print axioms TcpLayerTopCloseArriveSpec.reopen_from_time_wait_spec
#print axioms TcpLayerTopCloseArriveSpec.reopen_saved_path_room

end TcpLayerTopCloseArriveSpec
