import TcpLayerTopTimersTickCalmMask
import TcpLayerTopTimersRtoSpecs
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

theorem enter_time_wait_timers_of_ok (c next : conn.Conn B E) (now : U64)
    (run : conn.Conn.enter_time_wait iR iM eR eM c now = ok next) :
    next.incarnation.state = .TimeWait ∧
    next.incarnation.timers.time_wait.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    next.incarnation.tw_at_far = decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) ∧
    next.incarnation.timers.retransmit = seq.FAR := by
  obtain ⟨timers, result, retransmit, _, _, _, deadline, _⟩ := enter_time_wait_spec iR iM eR eM c now
  rw [run] at result
  obtain rfl := Result.ok_injective result
  exact ⟨rfl, deadline, rfl, retransmit⟩

theorem restore_time_wait_timers_of_ok (c next : conn.Conn B E) (saved : conn.Incarnation)
    (present : c.reopen.saved = some saved)
    (run : arrive.Conn.restore_time_wait iR iM eR eM c = ok next) :
    next.incarnation.state = .TimeWait ∧
    next.incarnation.timers.time_wait = saved.timers.time_wait ∧
    next.incarnation.tw_at_far = saved.tw_at_far ∧
    next.incarnation.timers.retransmit = seq.FAR ∧
    next.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val =
      c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val := by
  obtain ⟨mask, result, deferred⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c saved present
  rw [run] at result
  obtain rfl := Result.ok_injective result
  exact ⟨rfl, rfl, rfl, by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
    deferred⟩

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

/-- Restarting TIME-WAIT on a duplicate FIN preserves the probe state. -/
theorem time_wait_again_probe {c next : conn.Conn B E} {flags : U8} {sequence : U32} {text : Usize}
    (bounded : c.incarnation.recv.next.val < seq.LIMIT.val) (textFits : text.val ≤ 65535)
    (run : arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok next) :
    next.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by
  obtain ⟨actual, executed, restart, unchanged⟩ :=
    time_wait_again_spec iR iM eR eM c flags sequence text bounded textFits
  rw [run] at executed
  obtain rfl := Result.ok_injective executed
  by_cases fires : c.incarnation.state = conn.State.TimeWait ∧
      ((flags &&& arrive.FIN) != 0#u8) = true ∧
      ((flags &&& arrive.SYN) != 0#u8) = false ∧ c.incarnation.recv.fin = true ∧
      ∃ lifted : U64, seq.lift_seq c.incarnation.recv.next sequence = ok lifted ∧
        lifted.val + text.val + 1 = c.incarnation.recv.next.val
  · obtain ⟨_, shape, _⟩ := restart fires
    rw [shape]
  · rw [unchanged fires]

theorem time_wait_again_rto_far (c next : conn.Conn B E) (flags : U8) (sequence : U32)
    (text : Usize) (seqBound : c.incarnation.recv.next.val < seq.LIMIT.val) (textBound : text.val ≤ 65535)
    (retransmit : c.incarnation.timers.retransmit = seq.FAR)
    (run : arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok next) :
    next.incarnation.timers.retransmit = seq.FAR := by
  obtain ⟨actual, read, restart, unchanged⟩ :=
    time_wait_again_spec iR iM eR eM c flags sequence text seqBound textBound
  rw [run] at read
  obtain rfl := Result.ok_injective read
  classical
  by_cases fires : c.incarnation.state = conn.State.TimeWait ∧
      ((flags &&& arrive.FIN) != 0#u8) = true ∧
      ((flags &&& arrive.SYN) != 0#u8) = false ∧
      c.incarnation.recv.fin = true ∧
      ∃ lifted : U64, seq.lift_seq c.incarnation.recv.next sequence = ok lifted ∧
        lifted.val + text.val + 1 = c.incarnation.recv.next.val
  · obtain ⟨timers, frame, far, _⟩ := restart fires
    rw [frame]
    exact far
  · rw [unchanged fires]
    exact retransmit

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
            incarnation.retrans.first_handoff := .None,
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

/-! ## Native TIME-WAIT reopen -/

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
    (h : alive.Conn.settle_idle iR iM eR eM c = ok d) : d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold alive.Conn.settle_idle at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h <;> (obtain rfl := TcpLayerArrive.ok_inj h; exact ⟨rfl, rfl⟩)

private theorem reopen_start_idle_settings (c d : conn.Conn B E)
    (h : alive.Conn.start_idle iR iM eR eM c = ok d) : d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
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
  exact ⟨rfl, rfl⟩

private theorem reopen_start_sending_settings (c d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM c = ok d) : d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = seq.FAR := by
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
  obtain ⟨hstartSettings, hstartFin⟩ := reopen_start_idle_settings iR iM eR eM settled started hstarted
  obtain ⟨hsettleSettings, hsettleFin⟩ := reopen_settle_idle_settings iR iM eR eM _ settled hsettled
  change started.settings = c.settings ∧ started.incarnation.recv_cold.early_fin = seq.FAR
  change settled.incarnation.recv_cold.early_fin = conn.RecvCold.EMPTY.early_fin at hsettleFin
  refine ⟨hstartSettings.trans (hsettleSettings.trans
    (reopen_seat_iss_settings iR iM eR eM c seat _ hseat)), hstartFin.trans ?_⟩
  simpa only [conn.RecvCold.EMPTY] using hsettleFin

private theorem reopen_agree_settings (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (stamps : Option (U32 × U32))
    (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss scale stamps sack shift = ok d) :
    d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨⟨_, _, _, recv, _⟩, hrecv, h⟩ := TcpLayerArrive.bind_ok_inv h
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
  refine ⟨rfl, ?_⟩
  change recv.early_fin = c.incarnation.recv_cold.early_fin
  split at hrecv
  · cases stamps with
    | none => exact congrArg (fun p => p.2.2.2.1.early_fin) (TcpLayerArrive.ok_inj hrecv).symm
    | some p =>
      cases p
      exact congrArg (fun p => p.2.2.2.1.early_fin) (TcpLayerArrive.ok_inj hrecv).symm
  · exact congrArg (fun p => p.2.2.2.1.early_fin) (TcpLayerArrive.ok_inj hrecv).symm

private theorem reopen_offer_window_settings (c d : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok d) : d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain rfl := TcpLayerArrive.ok_inj h
  exact ⟨rfl, rfl⟩

private theorem reopen_accept_syn_settings (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM c mss scale sack seg ends now = ok d) :
    d.settings = c.settings ∧
      d.incarnation.recv_cold.early_fin = seq.FAR := by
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
  obtain ⟨hstartSettings, hstartFin⟩ := reopen_start_sending_settings iR iM eR eM _ started hstarted
  obtain ⟨hagreeSettings, hagreeFin⟩ := reopen_agree_settings iR iM eR eM _ agreed _ _ _ _ _ hagreed
  obtain ⟨hofferSettings, hofferFin⟩ := reopen_offer_window_settings iR iM eR eM _ offered hoffered
  exact ⟨hofferSettings.trans (hagreeSettings.trans hstartSettings),
    hofferFin.trans (hagreeFin.trans hstartFin)⟩

/-- Initializing the send and receive state clears the queued FIN marker. -/
theorem start_sending_no_early_fin (c d : conn.Conn B E)
    (run : user.Conn.start_sending iR iM eR eM c = ok d) :
    d.incarnation.recv_cold.early_fin = seq.FAR :=
  (reopen_start_sending_settings iR iM eR eM c d run).2

/-- A passive SYN starts a new receive stream with no queued FIN. -/
theorem accept_syn_no_early_fin (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn iR iM eR eM c mss scale sack seg ends now = ok d) :
    d.incarnation.recv_cold.early_fin = seq.FAR :=
  (reopen_accept_syn_settings iR iM eR eM c d mss scale sack seg ends now run).2

/-- A successful active OPEN starts with no queued receive FIN. -/
theorem open_active_no_early_fin (c d : conn.Conn B E) (ends : conn.Ends) (now : U64)
    (run : user.Conn.open_active iR iM eR eM c ends now = ok (.Ok (), d)) :
    d.incarnation.recv_cold.early_fin = seq.FAR := by
  unfold user.Conn.open_active at run
  obtain ⟨refusal, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  cases refusal with
  | some e => cases TcpLayerArrive.ok_inj run
  | none =>
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨started, hstarted, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain ⟨masked, hmasked, run⟩ := TcpLayerArrive.bind_ok_inv run
    obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ masked hmasked
    change started.incarnation.recv_cold.early_fin = seq.FAR
    exact start_sending_no_early_fin iR iM eR eM _ started hstarted

/-- A SYN without ACK can take the simultaneous-open path without writing
the receive FIN marker. This reads the actual native result, including drops. -/
theorem arrive_syn_sent_without_ack_early_fin (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (bytes : Slice U8) (shift : U8) (reply : arrive.Reply)
    (noAck : arrive.has seg.flags arrive.ACK = ok false)
    (run : arrive.Conn.arrive_syn_sent iR iM eR eM c mss scale sack seg bytes shift = ok (reply, d)) :
    d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.arrive_syn_sent at run
  simp only [noAck, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  split at run
  · rw [← (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2]
  · obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    split at run
    · obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
      split at run
      · obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        rw [← (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2]
      · obtain ⟨heard, heardRun, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨agreed, agreeRun, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨⟨_, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨prepared, prepareRun, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨⟨_, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨masked, maskRun, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2
        obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ masked maskRun
        obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ prepared prepareRun
        change agreed.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin
        have retained : agreed.incarnation.recv_cold.early_fin = heard.incarnation.recv_cold.early_fin :=
          (reopen_agree_settings iR iM eR eM _ agreed mss scale seg.stamps sack shift agreeRun).2
        exact retained.trans (TcpLayerArrive.heard_ef iR iM eR eM { c with owes := true } heard c.now heardRun)
    · rw [← (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2]

#print axioms arrive_syn_sent_without_ack_early_fin
#print axioms open_active_no_early_fin
#print axioms start_sending_no_early_fin
#print axioms accept_syn_no_early_fin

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
  exact ⟨hs.1, rfl, rfl, rfl, rfl, rfl⟩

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

def reopenIdle (settings : conn.Settings) : conn.Idle :=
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

def reopenEcn (settings : conn.Settings) (seg : arrive.Seg) : conn.Ecn :=
  if (match settings.offer_ecn with | .On => true | .Off => false) &&
      ((seg.flags &&& arrive.ECE) != 0#u8) && ((seg.flags &&& arrive.CWR) != 0#u8)
  then .On else .Off

private def acceptedReopenRow (c : conn.Conn B E) (windowScale : Option U8)
    (sackPermitted : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (ends : conn.Ends) (now txSum : U64) (txMaxLen : Usize) (shift : U8)
    (mss : U64) (congestionState : congestion.Congestion) (mask : U8)
    (irs next edge : U64) : conn.Conn B E :=
  let stamp := negotiatedStamp c.settings.offer_timestamps seg.stamps
  { c with
    incarnation.state := conn.State.SynReceived,
    owes := true,
    incarnation.ack_owed := false,
    changed := true,
    incarnation.keep_alive_owed := conn.KeepAlive.No,
    incarnation.cold_mask := mask,
    incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
    now := now,
    incarnation.last_ack_sent := next,
    incarnation.ends := ends,
    incarnation.tx_base_sum := txSum,
    incarnation.tx_max_len := txMaxLen,
    incarnation.agreed := { c.incarnation.agreed with
      send_mss := mss,
      receive_mss := netOursMss ends.network,
      send_shift := optSndShift windowScale,
      receive_shift := optRcvShift windowScale shift,
      stamps := stampMode stamp,
      scaling := optScaling windowScale,
      sack := optSack sackPermitted,
      ecn := reopenEcn c.settings seg },
    incarnation.timers := conn.Timers.NONE,
    incarnation.send := { c.incarnation.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := core.convert.num.FromU64U16.from seg.window,
      max_window := 0#u64,
      wl1 := irs,
      fin := conn.Fin.None },
    incarnation.recv := { c.incarnation.recv with
      irs := irs,
      next := next,
      edge := edge,
      urgent := next,
      unacknowledged := 0#u8, fin := false },
    early := { c.early with len := 0#usize },
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
    incarnation.congestion := congestionState,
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
      consumed := next, ts_recent_at := if stamp.isSome then now else conn.RecvCold.EMPTY.ts_recent_at },
    incarnation.cc := { cubic := congestion.Cubic.INITIAL } }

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
        ok (acceptedReopenRow c window_scale sack_permitted seg ends now txSum txMaxLen
          shU8 mssU64 cg cm3 irsU64 nxtU64 edge) ∧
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
    simp [c_out, c4, c3, c2, acceptedReopenRow, ours, stamp, hh]

private theorem empty_reopen_incarnation :
    ∃ fresh, conn.Incarnation.EMPTY = ok fresh ∧ fresh.state = .Closed ∧
      fresh.ts_recent = 0#u32 ∧ fresh.karn = conn.KarnRtt.OFF ∧
      fresh.challenge = conn.ChallengeLimit.DEFAULT ∧ fresh.retrans.r2_syn_ms = 180000#u64 ∧
      fresh.tw_at_far = false := by
  unfold conn.Incarnation.EMPTY
  have hIw : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
    unfold congestion.initial_window conn.DEFAULT_MSS_V4
    have hLarge : ¬ (536#u64 > 2190#u64) := by decide
    have hMedium : ¬ (536#u64 > 1095#u64) := by decide
    simp only [hLarge, hMedium, ↓reduceIte]
    rfl
  have hMax : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    unfold congestion.LARGEST_WINDOW
    rfl
  unfold congestion.Congestion.new
  rw [hIw, bind_ok, hMax, bind_ok, bind_ok]
  have hRtt : ∃ rtt, fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT = ok rtt := by
    unfold fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT
    simp only [lift, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨rtt, hRtt⟩ := hRtt
  rw [hRtt, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl,
    by simp [conn.RetransLimits.DEFAULT, conn.MIN_R2_SYN_MS], rfl⟩

/-- The complete native frame of a newly accepted TIME-WAIT SYN. -/
structure ReopenNativeFacts
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful read write)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) : Prop where
  state : c'.state = conn.State.SynReceived
  owes : c'.owes = true
  ack_owed : c'.ack_owed = false
  changed : c'.changed = true
  ends_eq : c'.ends = ends
  now_eq : c'.now = now
  generation : c'.generation = c.generation
  bound : c'.bound = c.bound
  opened : c'.opened = conn.Opened.Active
  isn : c'.isn = conn.Isn.Due
  reset : c'.reset = c.reset
  timers : c'.timers = conn.Timers.NONE
  settings : c'.settings = c.settings
  idle : c'.idle = reopenIdle c.settings
  keep_alive_at : c'.keep_alive_at = seq.FAR
  user_timeout_at : c'.user_timeout_at = seq.FAR
  keep_alive_owed : c'.keep_alive_owed = conn.KeepAlive.No
  r2_syn_ms : c'.retrans.r2_syn_ms = 180000#u64
  retransmissions : c'.retrans.retransmissions = 0#u8
  r1_advised : c'.retrans.r1_advised = false
  neg_adv : c'.retrans.negative_advice_owed = false
  una_since : c'.retrans.una_since = now
  probe_since : c'.retrans.probe_since = seq.FAR
  probe_seen : c'.retrans.probe_seen = false
  reports : c'.reports = c.reports
  challenge : c'.challenge = conn.ChallengeLimit.DEFAULT
  ecn : c'.ecn = { conn.EcnState.OFF with enabled := c.settings.offer_ecn }
  cc : c'.cc = conn.Cc.DEFAULT
  send_iss : c'.send.iss = seq.CYCLE
  send_una : c'.send.una = seq.CYCLE
  send_next : c'.send.next = seq.CYCLE
  send_max : c'.send.max = seq.CYCLE
  send_wl2 : c'.send.wl2 = seq.CYCLE
  send_window : c'.send.window.val = seg.window.val
  send_max_window : c'.send.max_window = 0#u64
  send_wl1 : c'.send.wl1.val = seq.CYCLE.val + seg.seq.val
  send_fin : c'.send.fin = conn.Fin.None
  send_buffer : c'.send_buffer = { c.send_buffer with start := 0#usize, len := 0#usize }
  send_cold : c'.send_cold = { conn.SendCold.EMPTY with ts_offset := c.send_cold.ts_offset }
  sacked : c'.sacked = { c.sacked with len := 0#usize }
  recv_irs : c'.recv.irs.val = seq.CYCLE.val + seg.seq.val
  recv_next : c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1
  recv_urgent : c'.recv.urgent = c'.recv.next
  recv_cold :
    c'.recv_cold = { conn.RecvCold.EMPTY with
      consumed := c'.recv.next
      ts_recent_at := if c.settings.offer_timestamps && seg.stamps.isSome then
        now else conn.RecvCold.EMPTY.ts_recent_at }
  ts_recent : c'.ts_recent = (negotiatedStamp c.settings.offer_timestamps seg.stamps).getD 0#u32
  last_ack_sent : c'.last_ack_sent = c'.recv.next
  recv_fin : c'.recv.fin = false
  recv_unack : c'.recv.unacknowledged = 0#u8
  no_rx_ack_window : c'.has_rx_ack_window = false
  last_rx_ack_window : c'.last_rx_ack_window = 0#u16
  recv_buffer : c'.recv_buffer = { c.recv_buffer with start := 0#usize, len := 0#usize }
  recv_early : c'.early = { c.early with len := 0#usize }
  edge_ge : c'.recv.next.val ≤ c'.recv.edge.val
  edge_diff : c'.recv.edge.val - c'.recv.next.val ≤ 1073725440
  edge_scaled : c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val
  edge_capacity : c'.recv.edge.val - c'.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length
  edge_lim : c'.recv.edge.val < seq.LIMIT.val - 1
  agreed_send_mss : c'.agreed.send_mss.val =
    min (TcpLayerTier1.peerSendMss ends.network decoded.options.mss) (TcpLayerTier1.ownMss ends.network) -
      (if c.settings.offer_timestamps && seg.stamps.isSome then 12 else 0)
  agreed_recv_mss : c'.agreed.receive_mss =
    (match ends.network with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6)
  agreed_send_shift : c'.agreed.send_shift.val =
    (match decoded.options.window_scale with | none => 0 | some s => min s.val 14)
  agreed_recv_shift : c'.agreed.receive_shift.val =
    (match decoded.options.window_scale with
      | none => 0
      | some _ => TcpProtoSpec.HostCalls.tcpShiftFor (lwB.view c.recv_buffer.storage).length)
  agreed_recv_shift_le : c'.agreed.receive_shift.val ≤ 14
  agreed_stamps : c'.agreed.stamps =
    (if c.settings.offer_timestamps && seg.stamps.isSome then .On else .Off)
  agreed_scaling : c'.agreed.scaling =
    (match decoded.options.window_scale with | none => conn.Scaling.Off | some _ => conn.Scaling.On)
  agreed_sack : c'.agreed.sack =
    (match decoded.options.sack_permitted with | .Yes => conn.Sack.On | .No => conn.Sack.Off)
  agreed_ecn : c'.agreed.ecn = reopenEcn c.settings seg
  karn : c'.karn = conn.KarnRtt.OFF
  keep_alive_from : c'.keep_alive_from = now
  outstanding_since : c'.outstanding_since = now
  last_heard : c'.last_heard = now
  probes_unanswered : c'.probes_unanswered = 0#u8
  probe_answered : c'.probe_answered = conn.Answered.No
  tx_ok : TxChecksumAndMtuOk c'
  cg_wf : CongestionWf c'.congestion c'.cc.cubic
  cong_mss : c'.congestion.mss = c'.agreed.send_mss
  cong_recover : c'.congestion.recover = c'.send.iss
  cong_recovery : c'.congestion.recovery = congestion.Recovery.None
  cong_duplicate_acks : c'.congestion.duplicate_acks = 0#u64
  cong_ssthresh : c'.congestion.ssthresh.val = 1073725440
  cong_cwnd : c'.congestion.cwnd.val =
    (if c'.agreed.send_mss.val > 2190 then 2 * c'.agreed.send_mss.val
     else if c'.agreed.send_mss.val > 1095 then 3 * c'.agreed.send_mss.val else 4 * c'.agreed.send_mss.val)
  rtt_cfg_valid : (RttProofs.config c'.rtt_config).Valid
  rtt_min : 1000 ≤ c'.rtt_config.minimum.val
  rtt_config : c'.rtt_config =
    { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }
  rtt_bounded : (RttProofs.tcp c'.rtt).Bounded
  rtt : c'.rtt = { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false }
  rto_ge : 1000 ≤ c'.rtt.rto.val
  rto_le : c'.rtt.rto.val ≤ 60000
  cold_def0 : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  cold_sound : ColdMaskSound c'
  reopen : c'.reopen = { saved := some c.incarnation, from_tw := true, prev_max := c.send.max }
  tw_at_far : c'.tw_at_far = false
  soft_error : c'.soft_error = none

/-- The incarnation saved on reopen retains the live row's probe state. -/
theorem ReopenNativeFacts.saved_probe_clear
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write}
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {saved : conn.Incarnation}
    (frame : ReopenNativeFacts lwB c c' decoded seg ends now)
    (stored : c'.reopen.saved = some saved)
    (clear : c.incarnation.keep_alive_owed = .No) : saved.keep_alive_owed = .No := by
  rw [frame.reopen] at stored
  cases Option.some.inj stored
  exact clear

theorem ReopenNativeFacts.timestamp_observation
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write}
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (opened : ReopenNativeFacts lwB c c' decoded seg ends now)
    (negotiated : c'.agreed.stamps = .On) :
    ∃ value echo, seg.stamps = some (value, echo) ∧
      c'.ts_recent = value ∧ c'.recv_cold.ts_recent_at = now ∧
      c'.send_cold.ts_bytes = 0#u32 ∧ c'.send_cold.ts_bytes_at = 0#u64 ∧
      c'.last_ack_sent = c'.recv.next ∧
      c'.recv.edge.val - c'.last_ack_sent.val ≤ 1073741824 := by
  have enabled : c.settings.offer_timestamps && seg.stamps.isSome = true := by
    rw [opened.agreed_stamps] at negotiated
    split at negotiated
    · assumption
    · cases negotiated
  obtain ⟨offer, present⟩ := Bool.and_eq_true_iff.mp enabled
  cases readStamps : seg.stamps with
  | none => simp [readStamps] at present
  | some pair =>
    obtain ⟨value, echo⟩ := pair
    refine ⟨value, echo, rfl, ?_, ?_, ?_, ?_, opened.last_ack_sent, ?_⟩
    · rw [opened.ts_recent]
      simp [negotiatedStamp, offer, readStamps]
    · rw [opened.recv_cold]
      simp [offer, readStamps]
    · rw [opened.send_cold]
      simp [conn.SendCold.EMPTY]
    · rw [opened.send_cold]
      simp [conn.SendCold.EMPTY]
    · rw [opened.last_ack_sent]
      exact Nat.le_trans opened.edge_diff (by decide)

/-- The actual native reopen produces fresh transport state and retains the saved row and settings. -/
theorem reopen_from_time_wait_frame_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    ∃ c', arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c' ∧
      ReopenNativeFacts lwB c c' decoded seg ends now := by
  obtain ⟨fresh, hEmpty, hClosed, hTs, hKarn, hChallenge, hR2, hFar⟩ := empty_reopen_incarnation
  let base := { c with incarnation := fresh }
  obtain ⟨txSum, txMaxLen, shift, mss, cg, mask, irs, next, edge, hAccept, hPc, hLen,
    hShift, hShiftLe, hMss, hCwnd, hCgMss, hRec, hRecovery, hDups, hThresh, hWindow,
    hIrs, hNext, hEdgeGe, hEdgeDiff, hEdgeLim, hEdgeScaled, hEdgeCap, hDef⟩ :=
    accept_syn_reopen_spec iR iM eR eM lwB base hClosed decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends now
  let accepted := acceptedReopenRow base decoded.options.window_scale decoded.options.sack_permitted
    seg ends now txSum txMaxLen shift mss cg mask irs next edge
  let resumed := { accepted with
    incarnation.opened := conn.Opened.Active,
    incarnation.send_cold := { accepted.incarnation.send_cold with
      ts_offset := c.incarnation.send_cold.ts_offset },
    reopen := { saved := some c.incarnation, from_tw := true, prev_max := c.incarnation.send.max } }
  obtain ⟨cold, hRefresh, hDefCold, hSound⟩ := refresh_cold_mask_spec iR iM eR eM resumed
  let d := { resumed with incarnation.cold_mask := cold }
  have hRun : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok d := by
    unfold arrive.Conn.reopen_from_time_wait
    rw [hEmpty, bind_ok, hAccept, bind_ok]
    exact hRefresh
  have hWin : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
    have hb := seg.window.hBounds
    change (BitVec.setWidth 64 seg.window.bv).toNat = seg.window.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hStamp : (negotiatedStamp c.settings.offer_timestamps seg.stamps).isSome =
      (c.settings.offer_timestamps && seg.stamps.isSome) := by
    cases c.settings.offer_timestamps <;> cases seg.stamps <;> rfl
  have hMssExact : mss.val =
      min (TcpLayerTier1.peerSendMss ends.network decoded.options.mss) (TcpLayerTier1.ownMss ends.network) -
        (if c.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) := by
    change mss.val = _ at hMss
    rw [hMss]
    unfold stampBytes
    change _ - (if (negotiatedStamp c.settings.offer_timestamps seg.stamps).isSome then
      arrive.TIMESTAMPS_LEN else 0#u64).val = _
    rw [hStamp]
    unfold arrive.TIMESTAMPS_LEN
    cases ends.network <;> cases decoded.options.mss <;> cases c.settings.offer_timestamps <;>
      cases seg.stamps <;> rfl
  have hSndShift : (optSndShift decoded.options.window_scale).val =
      (match decoded.options.window_scale with | none => 0 | some s => min s.val 14) := by
    cases decoded.options.window_scale with
    | none => rfl
    | some s =>
      unfold optSndShift
      by_cases h : s > 14#u8
      · have hv : 14 < s.val := h
        simp only [h, ↓reduceIte]
        change 14 = min s.val 14
        omega
      · have hv : ¬ 14 < s.val := h
        simp only [h, ↓reduceIte]
        omega
  have hRcvShift : (optRcvShift decoded.options.window_scale shift).val =
      (match decoded.options.window_scale with
        | none => 0
        | some _ => TcpProtoSpec.HostCalls.tcpShiftFor (lwB.view c.recv_buffer.storage).length) := by
    cases decoded.options.window_scale with
    | none => rfl
    | some _ => exact hShift
  have hRcvShiftLe : (optRcvShift decoded.options.window_scale shift).val ≤ 14 := by
    cases decoded.options.window_scale with
    | none => change 0 ≤ 14; decide
    | some _ => exact hShiftLe
  let config : fictionet_core.rtt.TcpConfig :=
    { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }
  have hConfig : (RttProofs.config config).Valid := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro mx hmx
    simp [config, RttProofs.config] at hmx
    subst mx
    decide
  have hRepresentable : (RttProofs.config config).Representable := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro mx hmx
    simp [config, RttProofs.config] at hmx
    subst mx
    decide
  refine ⟨d, hRun, ?_⟩
  exact {
    state := rfl
    owes := rfl
    ack_owed := rfl
    changed := rfl
    ends_eq := rfl
    now_eq := rfl
    generation := rfl
    bound := rfl
    opened := rfl
    isn := rfl
    reset := rfl
    timers := rfl
    settings := rfl
    idle := rfl
    keep_alive_at := rfl
    user_timeout_at := rfl
    keep_alive_owed := rfl
    r2_syn_ms := hR2
    retransmissions := rfl
    r1_advised := rfl
    neg_adv := rfl
    una_since := rfl
    probe_since := rfl
    probe_seen := rfl
    reports := rfl
    challenge := hChallenge
    ecn := rfl
    cc := by unfold conn.Cc.DEFAULT; rfl
    send_iss := rfl
    send_una := rfl
    send_next := rfl
    send_max := rfl
    send_wl2 := rfl
    send_window := hWin
    send_max_window := rfl
    send_wl1 := hIrs
    send_fin := rfl
    send_buffer := rfl
    send_cold := rfl
    sacked := rfl
    recv_irs := hIrs
    recv_next := hNext
    recv_urgent := rfl
    recv_cold := by simp only [d, resumed, accepted, acceptedReopenRow, base, hStamp]
    ts_recent := by simp only [d, resumed, accepted, acceptedReopenRow, base, hTs]
    last_ack_sent := rfl
    recv_fin := rfl
    recv_unack := rfl
    no_rx_ack_window := rfl
    last_rx_ack_window := rfl
    recv_buffer := rfl
    recv_early := rfl
    edge_ge := hEdgeGe
    edge_diff := hEdgeDiff
    edge_scaled := hEdgeScaled
    edge_capacity := hEdgeCap
    edge_lim := hEdgeLim
    agreed_send_mss := hMssExact
    agreed_recv_mss := rfl
    agreed_send_shift := hSndShift
    agreed_recv_shift := hRcvShift
    agreed_recv_shift_le := hRcvShiftLe
    agreed_stamps := by simp only [d, resumed, accepted, acceptedReopenRow, base, stampMode, hStamp]
    agreed_scaling := by
      change optScaling decoded.options.window_scale = _
      cases decoded.options.window_scale <;> rfl
    agreed_sack := by
      change optSack decoded.options.sack_permitted = _
      cases decoded.options.sack_permitted <;> rfl
    agreed_ecn := rfl
    karn := by simp [d, resumed, accepted, acceptedReopenRow, base, hKarn, conn.KarnRtt.OFF]
    keep_alive_from := rfl
    outstanding_since := rfl
    last_heard := rfl
    probes_unanswered := rfl
    probe_answered := rfl
    tx_ok := ⟨hPc, hLen⟩
    cg_wf := hCwnd
    cong_mss := hCgMss
    cong_recover := hRec
    cong_recovery := hRecovery
    cong_duplicate_acks := hDups
    cong_ssthresh := hThresh
    cong_cwnd := by
      change cg.cwnd.val = _
      have ready : d.agreed.send_mss.val = mss.val := rfl
      rw [ready, hMss]
      exact hWindow
    rtt_cfg_valid := hConfig
    rtt_min := by change 1000 ≤ (1000#u64).val; decide
    rtt_config := rfl
    rtt_bounded := RttSpec.FiniteTcp.initial_bounded ⟨_, hConfig⟩ hRepresentable
    rtt := rfl
    rto_ge := by change 1000 ≤ (1000#u128).val; decide
    rto_le := by change (1000#u128).val ≤ 60000; decide
    cold_def0 := hDefCold.trans hDef
    cold_sound := hSound
    reopen := rfl
    tw_at_far := hFar
    soft_error := rfl }

theorem reopen_from_time_wait_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    ∃ c', arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c' ∧
      ReopenNativeFacts lwB c c' decoded seg ends now :=
  reopen_from_time_wait_frame_spec iR iM eR eM lwB c decoded seg ends now

/-- The accepted SYN publishes the tentative row only if its effective MSS is positive. -/
theorem arrive_open_with_reopen_accepts (c d : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (can : canReopenTw c seg = true)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok d)
    (room : d.incarnation.agreed.send_mss ≠ 0#u64) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (arrive.Reply.None, d) := by
  rw [arrive_open_with_reopen_spec iR iM eR eM c decoded seg bytes ends ce now can,
    run, bind_ok, ite_eq_right room]

/-- A zero effective MSS restores the saved row and takes the normal reset reply path. -/
theorem arrive_open_with_reopen_zero_mss (c d : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (can : canReopenTw c seg = true)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok d)
    (state : d.incarnation.state = .SynReceived)
    (empty : d.incarnation.agreed.send_mss = 0#u64) :
    ∃ mask, arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now = (do
      let reply ← arrive.reset_for seg
      ok (reply, { TcpLayerTopTimersTickRto.timeWaitRestoreRow d c.incarnation with
        incarnation.cold_mask := mask, changed := true })) := by
  obtain ⟨_, saved, reopened, _⟩ :=
    reopen_from_time_wait_settings_saved iR iM eR eM c d decoded seg ends now run
  obtain ⟨mask, restored, _⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM d c.incarnation saved
  refine ⟨mask, ?_⟩
  rw [arrive_open_with_reopen_spec iR iM eR eM c decoded seg bytes ends ce now can,
    run, bind_ok, ite_eq_left empty]
  have reset : arrive.Conn.reset iR iM eR eM d = arrive.Conn.restore_time_wait iR iM eR eM d := by
    unfold arrive.Conn.reset
    rw [state]
    simp only [bind_ok, uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, saved,
      Option.isSome_some, reopened, Bool.and_self, ↓reduceIte]
    have same : ({ d with incarnation.state := .SynReceived } : conn.Conn B E) = d := by
      rw [← state]
    rw [same]
  rw [reset, restored, bind_ok]

/-- Reopening saves the previous incarnation and retains its actual RTT estimator. -/
theorem reopen_saved_rtt
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.reopen.saved.map conn.Incarnation.rtt = some c.rtt := by
  rw [(reopen_from_time_wait_settings_saved iR iM eR eM c c' decoded seg ends now run).2.1]
  rfl

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls in
/-- The saved estimator keeps the previous owner's prefix up to the new SYN. -/
theorem reopen_saved_estimate_containment
    {c c' : conn.Conn B E} {inc prev : Inc Msg}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (ownerPrefix : entries prev.log.dropLast = entries inc.log)
    (prior : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (agreed : prev.agreed = inc.agreed)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    ∃ saved, c'.reopen.saved = some saved ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp saved.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate := by
  refine ⟨c.incarnation,
    (reopen_from_time_wait_settings_saved iR iM eR eM c c' decoded seg ends now run).2.1, ?_⟩
  rwa [ownerPrefix, agreed]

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
    c'.reopen.from_tw = true ∧ c'.reopen.saved = some c.incarnation ∧
      ∀ e ∈ prev.proto.dropLast, ∀ t n,
        (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
          fixedHeaderLen + 12 ≤ n := by
  obtain ⟨_, saved, reopened, _⟩ :=
    reopen_from_time_wait_settings_saved iR iM eR eM c c' decoded seg ends now run
  refine ⟨reopened, saved, ?_⟩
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
    rcases hst with h | h <;> cases hs : row.incarnation.state <;> simp [IsClosingState, IsOpenDataState, hs] at h ⊢
  · rfl

end host

#print axioms TcpLayerTopCloseArriveSpec.reopen_from_time_wait_frame_spec
#print axioms TcpLayerTopCloseArriveSpec.reopen_from_time_wait_spec
#print axioms TcpLayerTopCloseArriveSpec.reopen_saved_path_room
#print axioms TcpLayerTopCloseArriveSpec.arrive_open_with_reopen_accepts
#print axioms TcpLayerTopCloseArriveSpec.arrive_open_with_reopen_zero_mss
#print axioms TcpLayerTopCloseArriveSpec.ReopenNativeFacts.timestamp_observation

end TcpLayerTopCloseArriveSpec
