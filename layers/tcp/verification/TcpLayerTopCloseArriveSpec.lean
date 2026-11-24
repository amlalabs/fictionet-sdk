import TcpLayerTopCloseSpec
import TcpLayerAcceptable
import TcpLayerTopInv
import TcpLayerTopAssembly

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
      ok (match x.idle with | conn.Idle.Off => false | conn.Idle.On => true) := by
  unfold alive.Conn.idle_on
  cases x.idle <;> rfl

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
  else if match c.state with | .Closed | .Listen => true | _ => false then seq.FAR
  else if (c.send.window = 0#u64) && (match c.probe_answered with | .Yes => true | .No => false) &&
      !(match c.state with | .SynSent | .SynReceived => true | _ => false) then seq.FAR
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

theorem arm_idle_general_spec (c : conn.Conn B E) :
    ∃ idl w : U64,
      alive.Conn.arm_idle iR iM eR eM c =
        ok { c with
          timers := { c.timers with idle := idl, wake := w },
          keep_alive_at := keepAliveVal c,
          user_timeout_at := userTimeoutVal c } ∧
      idl.val = min (keepAliveVal c).val (userTimeoutVal c).val ∧
      w.val = min c.timers.retransmit.val
        (min c.timers.ack.val
          (min c.timers.time_wait.val
            (min c.timers.persist.val idl.val))) := by
  obtain ⟨idl, hidl, hidlv⟩ := min64_spec (keepAliveVal c) (userTimeoutVal c)
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { c.timers with idle := idl }
  refine ⟨idl, w, ?_, hidlv, hwv⟩
  have hst_eta : ∀ st, c.state = st → ({ c with state := st } : conn.Conn B E) = c := fun _ h => by rw [← h]
  have hst_ka : ∀ st ka, c.state = st →
      ({ c with state := st, keep_alive_at := ka } : conn.Conn B E) = { c with keep_alive_at := ka } :=
    fun _ _ h => by rw [← h]
  have hst_end : ∀ st tm ka ut, c.state = st →
      ({ c with state := st, timers := tm, keep_alive_at := ka, user_timeout_at := ut } : conn.Conn B E) =
      { c with timers := tm, keep_alive_at := ka, user_timeout_at := ut } :=
    fun _ _ _ _ h => by rw [← h]
  have hut_any : ∀ ka, userTimeoutVal { c with keep_alive_at := ka } = userTimeoutVal c := fun _ => by
    simp [userTimeoutVal, connRtoU64]
  have htail : ∀ (st : conn.State) (ka : U64), c.state = st → ka = keepAliveVal c →
      (do
        let i ← alive.Conn.user_timeout_deadline iR iM eR eM { c with state := st, keep_alive_at := ka }
        let i1 ← seq.min64 ka i
        let t ← conn.Timers.settle { c.timers with idle := i1 }
        ok { c with state := st, timers := t, keep_alive_at := ka, user_timeout_at := i }) =
      ok { c with
        timers := { c.timers with idle := idl, wake := w },
        keep_alive_at := keepAliveVal c,
        user_timeout_at := userTimeoutVal c } := by
    intro st ka hst hka
    rw [hst_ka st ka hst, user_timeout_deadline_general_spec, hut_any, bind_ok,
      hka, hidl, bind_ok, hw, bind_ok, hst_end st _ _ _ hst]
  have hka_val : ∀ (st : conn.State) (inelig : Bool), c.state = st →
      inelig = !(match c.state with | .Established | .FinWait2 | .CloseWait => true | _ => false) →
      (if ((c.keep_alive_ms = seq.FAR) || inelig) || (c.send.max != c.send.una) then ok seq.FAR
       else do
         let by_idle ← lift (core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms)
         if c.probes_unanswered > 0#u8 then
           let i ← conn.Conn.rto_ms iR iM eR eM { c with state := st }
           let i1 ← lift (core.num.U64.saturating_add c.keep_alive_from i)
           seq.max64 by_idle i1
         else ok by_idle) =
      ok (if (c.keep_alive_ms = seq.FAR) || inelig || (c.send.max != c.send.una) then seq.FAR
          else
            let by_idle := core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms
            if c.probes_unanswered > 0#u8 then
              max64Val by_idle (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
            else by_idle) := by
    intro st inelig hst _
    by_cases hcond : ((c.keep_alive_ms = seq.FAR) || inelig || (c.send.max != c.send.una)) = true
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      by_cases hp : c.probes_unanswered > 0#u8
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
          state := conn.State.TimeWait,
          changed := true,
          timers := tm,
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          reopen := { c.reopen with tw_at_far := decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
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

/-- Pure Boolean predicate matching `arrive.Conn.can_reopen_time_wait`. -/
def canReopenTw (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  (match c.state with | .TimeWait => true | _ => false) &&
  decide (c.send.max.val < seq.LIMIT.val - 2 ^ 33) &&
  ((seg.flags &&& arrive.SYN) != 0#u8) &&
  !((seg.flags &&& arrive.ACK) != 0#u8) &&
  !((seg.flags &&& arrive.RST) != 0#u8) &&
  !((seg.flags &&& arrive.FIN) != 0#u8) &&
  let seqGt := TcpProtoSpec.lt32
    (UInt32.ofNat (c.recv.next.val % 4294967296) - 1)
    (UInt32.ofNat seg.seq.val)
  match c.agreed.stamps with
  | .On =>
    match seg.stamps with
    | none => false
    | some (tsval, _) =>
      seqGt &&
        (TcpProtoSpec.lt32 (UInt32.ofNat c.ts_recent.val) (UInt32.ofNat tsval.val) ||
          decide (tsval = c.ts_recent))
  | .Off => seqGt

theorem can_reopen_time_wait_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM c seg = ok (canReopenTw c seg) := by
  unfold arrive.Conn.can_reopen_time_wait canReopenTw
  cases hst : c.state <;> simp [hst]
  have hsh : (1#u64 <<< 33#i32) = ok 8589934592#u64 := rfl
  have hlim : seq.LIMIT = 4611686018427387904#u64 := by unfold seq.LIMIT; rfl
  have hsub : (seq.LIMIT - 8589934592#u64) = ok 4611686009837453312#u64 := by rw [hlim]; rfl
  simp only [hsh, bind_ok, hsub]
  by_cases hmax : (4611686009837453312#u64).val ≤ c.send.max.val
  · have hmax' : ¬ (c.send.max.val < seq.LIMIT.val - 8589934592) := by
      rw [hlim]; change ¬ (c.send.max.val < 4611686018427387904 - 8589934592)
      change 4611686009837453312 ≤ c.send.max.val at hmax; omega
    simp only [hmax, hmax', ↓reduceIte, decide_false, Bool.false_and]
  · have hmax' : c.send.max.val < seq.LIMIT.val - 8589934592 := by
      rw [hlim]; change c.send.max.val < 4611686018427387904 - 8589934592
      change ¬ (4611686009837453312 ≤ c.send.max.val) at hmax; omega
    have hmax_ge : ¬ (c.send.max ≥ 4611686009837453312#u64) := hmax
    simp only [hmax, hmax_ge, hmax', ↓reduceIte, decide_true, Bool.true_and, arrive_has_spec, bind_ok]
    cases hs : ((seg.flags &&& arrive.SYN) != 0#u8) <;>
      cases ha : ((seg.flags &&& arrive.ACK) != 0#u8) <;>
      cases hr : ((seg.flags &&& arrive.RST) != 0#u8) <;>
      cases hf : ((seg.flags &&& arrive.FIN) != 0#u8) <;>
      simp [hs, ha, hr, hf]
    obtain ⟨w, hw, hwv⟩ := TcpLayerArrive.wire_val c.recv.next
    have hw1 : UInt32.ofNat (core.num.U32.wrapping_sub w 1#u32).val =
        UInt32.ofNat (c.recv.next.val % 4294967296) - 1 := by
      have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
        rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
      have hdv : (core.num.U32.wrapping_sub w 1#u32).val = (w.val + 4294967295) % 4294967296 := by
        rw [core.num.U32.wrapping_sub_val_eq, h32]
        have h1 : (1#u32).val = 1 := rfl
        rw [h1]
      have hwlt : w.val < 4294967296 := by
        have hb := w.hBounds; change w.val < 2 ^ 32 at hb; omega
      have hsub' : (UInt32.ofNat (core.num.U32.wrapping_sub w 1#u32).val).toNat =
          (UInt32.ofNat (c.recv.next.val % 4294967296) - 1).toNat := by
        have hsz : UInt32.size = 4294967296 := rfl
        rw [UInt32.toNat_ofNat_of_lt' (by rw [hdv, hsz]; omega), hdv,
          UInt32.toNat_sub, ← hwv, UInt32.toNat_ofNat_of_lt' (by rw [hsz]; exact hwlt)]
        change (w.val + 4294967295) % 4294967296 = (2 ^ 32 - 1 + w.val) % 2 ^ 32
        omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hsub')
    rw [hw, bind_ok, lift, bind_ok, seq_lt32_spec, hw1, bind_ok]
    cases hstmp : c.agreed.stamps with
    | Off =>
      simp only [hstmp, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | On =>
      simp only [hstmp, bind_ok, ↓reduceIte]
      cases hss : seg.stamps with
      | none => rfl
      | some p =>
        rcases p with ⟨tsval, tse⟩
        simp only [uncurry_apply_pair, seq_lt32_spec, bind_ok]

/-! ## `time_wait_again_spec` -/

theorem time_wait_again_spec (c : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (htext : text.val ≤ 65535) :
    ∃ c', arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok c' ∧
      let fires := c.state = conn.State.TimeWait ∧
        ((flags &&& arrive.FIN) != 0#u8) = true ∧
        ((flags &&& arrive.SYN) != 0#u8) = false ∧
        c.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq c.recv.next sequence = ok lifted ∧
          lifted.val + text.val + 1 = c.recv.next.val
      (fires → ∃ tm : conn.Timers,
        c' = { c with
          state := conn.State.TimeWait, changed := true, timers := tm,
          keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
          reopen := { c.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) ∧
      (¬ fires → c' = c) := by
  unfold arrive.Conn.time_wait_again
  simp only [arrive_has_spec, bind_ok]
  cases hst : c.state with
  | TimeWait =>
    have heta : { c with state := conn.State.TimeWait } = c := by rw [← hst]
    simp only [hst, Bool.true_and, bind_ok]
    cases hf : ((flags &&& arrive.FIN) != 0#u8) <;> cases hs : ((flags &&& arrive.SYN) != 0#u8) <;>
      cases hrf : c.recv.fin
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
      obtain ⟨lifted, hlift, hlv⟩ := ok_of_spec (lift_seq_spec c.recv.next sequence (by omega))
      have hlift_le : lifted.val ≤ c.recv.next.val + 2 ^ 31 := by
        rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
        have : (sequence.val + 2 ^ 32 - c.recv.next.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        split_ifs <;> omega
      have hcast_v : (UScalar.cast .U64 text).val = text.val := by
        rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨fin_at, hfa, hfav⟩ := ok_of_spec
        (UScalar.add_spec (x := lifted) (y := UScalar.cast .U64 text) (by rw [hmax, hcast_v]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
        (UScalar.add_spec (x := fin_at) (y := 1#u64) (by rw [hmax, hfav, h1v]; omega))
      by_cases heq : i2 = c.recv.next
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
      let finAcked := match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false
      (¬ finAcked → step = .Go ∧ c' = c) ∧
      (finAcked →
        (c.state = .FinWait1 → step = .Go ∧
          (c.idle = .Off → c' = { c with state := .FinWait2, changed := true }) ∧
          (c.idle = .On → ∃ idl w : U64,
            c' = { c with
              state := .FinWait2, changed := true,
              timers := { c.timers with idle := idl, wake := w },
              keep_alive_at := keepAliveVal { c with state := .FinWait2 },
              user_timeout_at := userTimeoutVal { c with state := .FinWait2 } } ∧
            idl.val = min (keepAliveVal { c with state := .FinWait2 }).val
              (userTimeoutVal { c with state := .FinWait2 }).val ∧
            w.val = min c.timers.retransmit.val
              (min c.timers.ack.val (min c.timers.time_wait.val (min c.timers.persist.val idl.val))))) ∧
        (c.state = .Closing → step = .Drop ∧
          ∃ tm : conn.Timers,
            c' = { c with
              state := .TimeWait, changed := true, timers := tm,
              keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
              reopen := { c.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.state = .LastAck → step = .Drop ∧
          c' = { c with
            state := .Closed, owes := resetOwes c.reset, ack_owed := false, changed := true,
            cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED, timers := conn.Timers.NONE,
            send := { c.send with fin := .None },
            keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
            keep_alive_owed := conn.KeepAlive.No,
            reopen := { c.reopen with tw_at_far := false },
            reports := { c.reports with close := .Normal, pending := true } }) ∧
        (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck → step = .Go ∧ c' = c)) := by
  unfold arrive.Conn.after_ack
  split
  · rename_i hfin
    have heta : ({ c with send := { c.send with fin := conn.Fin.None } } : conn.Conn B E) = c := by rw [← hfin]
    refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hfin] at h⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, heta]
  · rename_i hfin
    have heta : ({ c with send := { c.send with fin := conn.Fin.Queued } } : conn.Conn B E) = c := by rw [← hfin]
    refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hfin] at h⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, heta]
  · rename_i at' hfin
    simp only [bind_ok, uncurry_apply_pair]
    by_cases hgt : c.send.una > at'
    · have hgtv : c.send.una.val > at'.val := hgt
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
        rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
        · refine ⟨.Go, { c with state := .FinWait2, changed := true }, ?_,
            (fun h => absurd hgtv (by simpa [hfin] using h)),
            (fun _ => ⟨(fun _ => ⟨rfl, (fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
              (fun h _ _ => absurd hst h)⟩)⟩
          rw [idle_on_spec]; simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · obtain ⟨idl, w, harm, hidlv, hwv⟩ :=
            arm_idle_general_spec iR iM eR eM { c with state := .FinWait2 }
          refine ⟨.Go, _, ?_,
            (fun h => absurd hgtv (by simpa [hfin] using h)),
            (fun _ => ⟨(fun _ => ⟨rfl, (fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
              (fun h _ _ => absurd hst h)⟩)⟩
          rw [idle_on_spec]
          have hm_on : (match c.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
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
        refine ⟨.Drop, _, ?_,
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
    · have hngtv : ¬ (c.send.una.val > at'.val) := hgt
      refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd (by simpa [hfin] using h) hngtv⟩
      simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## `refresh_cold_mask_spec` and `arrive_fin_spec` -/

theorem refresh_cold_mask_spec (c : conn.Conn B E) :
    ∃ cm : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with cold_mask := cm } := by
  set btx := (((((((((c.tos != 0#u8) || (match c.hop_limit with | none => false | some _ => true)) ||
      (match c.ecn.enabled with | .Off => false | .On => true)) ||
      (match c.agreed.ecn with | .Off => false | .On => true)) ||
      c.ecn.timer_hold) || c.ecn.ece_owed) || c.ecn.cwr_owed) ||
      c.send_cold.urgent_active) || decide (c.recv.early.len > 0#usize)) ||
      !(match c.cc.algorithm with | .Reno => true | .Cubic => false)
  set brx := (((((c.send_cold.urgent_active || decide (c.sacked.len > 0#usize)) || c.reopen.from_tw) ||
      c.retrans.r1_advised) || (match c.agreed.ecn with | .Off => false | .On => true)) ||
      !(match c.cc.algorithm with | .Reno => true | .Cubic => false)) ||
      c.recv_cold.urgent_signaled
  have hshift : ∀ x : Bool, ∃ s : U8, (UScalar.cast_fromBool .U8 x <<< 1#i32) = ok s ∧
      s.bv = if x then 2#8 else 0#8 := fun x => by
    cases x
    · exact ⟨0#u8, rfl, rfl⟩
    · exact ⟨2#u8, rfl, rfl⟩
  obtain ⟨s, hs, hsbv⟩ := hshift brx
  have hdef_bv : (conn.COLD_DEFERRED : U8).bv = 4#8 := by unfold conn.COLD_DEFERRED; rfl
  have hct_bv : (conn.COLD_TX : U8).bv = 1#8 := by unfold conn.COLD_TX; rfl
  have hcr_bv : (conn.COLD_RX : U8).bv = 2#8 := by unfold conn.COLD_RX; rfl
  have hbv_val : ∀ (u : U8), u.val = (u.bv : BitVec 8).toNat := fun _ => rfl
  let cm_u8 : U8 := (UScalar.cast_fromBool .U8 btx ||| s) ||| (c.cold_mask &&& conn.COLD_DEFERRED)
  let v : BitVec 8 := c.cold_mask.bv
  let tx_bv : BitVec 8 := (UScalar.cast_fromBool .U8 btx).bv
  let rx_bv : BitVec 8 := s.bv
  have hcm_bv : (cm_u8.bv : BitVec 8) = (tx_bv ||| rx_bv) ||| (v &&& 4#8) := by
    dsimp only [cm_u8, tx_bv, rx_bv, v]
    rw [← hdef_bv]; rfl
  have htx_bv_eq : tx_bv = if btx then 1#8 else 0#8 := by dsimp only [tx_bv]; cases btx <;> rfl
  have hrx_bv_eq : rx_bv = if brx then 2#8 else 0#8 := hsbv
  have hrun : conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with cold_mask := cm_u8 } := by
    have hhl_eta : ∀ o, c.hop_limit = o →
        ∀ (x : U8), ({ c with cold_mask := x, hop_limit := o } : conn.Conn B E) = { c with cold_mask := x } :=
      fun _ h _ => by rw [← h]
    have h4_eta : ∀ o e e1 a, c.hop_limit = o → c.ecn.enabled = e → c.agreed.ecn = e1 → c.cc.algorithm = a →
        ∀ (x : U8),
          ({ c with
            cold_mask := x,
            agreed := { c.agreed with ecn := e1 },
            hop_limit := o,
            ecn := { c.ecn with enabled := e },
            cc := { c.cc with algorithm := a } } : conn.Conn B E) = { c with cold_mask := x } :=
      fun _ _ _ _ h1 h2 h3 h4 _ => by rw [← h1, ← h2, ← h3, ← h4]
    unfold conn.Conn.refresh_cold_mask
    split <;> (
      rename_i h1
      simp only [bind_ok, uncurry_apply_pair]
      split <;> (
        rename_i h2
        simp only [bind_ok, uncurry_apply_pair]
        split <;> (
          rename_i h3
          simp only [bind_ok, uncurry_apply_pair]
          split <;> (
            rename_i h4
            simp only [bind_ok, uncurry_apply_pair, lift, Bool.false_eq_true, not_true_eq_false,
              not_false_eq_true, decide_true, decide_false]
            have hs1 := hs
            simp only [brx, h3, h4, Bool.not_true, Bool.not_false] at hs1
            rw [hs1, bind_ok]
            congr 1
            have htx_eq : cm_u8 = ((UScalar.cast_fromBool .U8
                ((((((((((c.tos != 0#u8) || (match c.hop_limit with | none => false | some _ => true)) ||
                  (match c.ecn.enabled with | .Off => false | .On => true)) ||
                  (match c.agreed.ecn with | .Off => false | .On => true)) ||
                  c.ecn.timer_hold) || c.ecn.ece_owed) || c.ecn.cwr_owed) ||
                  c.send_cold.urgent_active) || decide (c.recv.early.len > 0#usize)) ||
                  !(match c.cc.algorithm with | .Reno => true | .Cubic => false))) ||| s) |||
                (c.cold_mask &&& conn.COLD_DEFERRED) := rfl
            simp only [h1, h2, h3, h4, Bool.not_true, Bool.not_false] at htx_eq
            rw [htx_eq]
            exact h4_eta _ _ _ _ (by rw [h1]) h2 h3 h4 _))))
  refine ⟨cm_u8, hrun, ?_, ?_⟩
  · have htx4 : tx_bv &&& 4#8 = 0#8 := by rw [htx_bv_eq]; cases btx <;> rfl
    have hrx4 : rx_bv &&& 4#8 = 0#8 := by rw [hrx_bv_eq]; cases brx <;> rfl
    have h44 : (4#8 : BitVec 8) &&& 4#8 = 4#8 := rfl
    have hbv : (cm_u8.bv : BitVec 8) &&& 4#8 = v &&& 4#8 := by
      rw [hcm_bv, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
        htx4, hrx4, BitVec.and_assoc, h44]
      simp
    have hv1 : (cm_u8.val &&& conn.COLD_DEFERRED.val) = ((cm_u8.bv : BitVec 8) &&& 4#8).toNat := by
      rw [hbv_val cm_u8, hbv_val conn.COLD_DEFERRED, hdef_bv, BitVec.toNat_and]
    have hv2 : (c.cold_mask.val &&& conn.COLD_DEFERRED.val) = (v &&& 4#8).toNat := by
      rw [hbv_val c.cold_mask, hbv_val conn.COLD_DEFERRED, hdef_bv, BitVec.toNat_and]
    rw [hv1, hv2, hbv]
  · constructor
    · intro hct
      have hct_b : btx = true := by
        unfold coldTx at hct
        dsimp only at hct
        dsimp only [btx]
        cases hhl : c.hop_limit <;> cases hee : c.ecn.enabled <;>
          cases hae : c.agreed.ecn <;> cases halg : c.cc.algorithm <;>
          simp only [hhl, hee, hae, halg, Option.isSome, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, bne_iff_ne] at hct ⊢ <;>
          tauto
      have htx1 : tx_bv = 1#8 := by rw [htx_bv_eq, hct_b]; rfl
      have hrx1 : rx_bv &&& 1#8 = 0#8 := by rw [hrx_bv_eq]; cases brx <;> rfl
      have h41 : (4#8 : BitVec 8) &&& 1#8 = 0#8 := rfl
      have h11 : (1#8 : BitVec 8) &&& 1#8 = 1#8 := rfl
      have hbv : (cm_u8.bv : BitVec 8) &&& 1#8 = 1#8 := by
        rw [hcm_bv, htx1, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
          h11, hrx1, BitVec.and_assoc, h41]
        simp
      have hv1 : (cm_u8.val &&& conn.COLD_TX.val) = ((cm_u8.bv : BitVec 8) &&& 1#8).toNat := by
        rw [hbv_val cm_u8, hbv_val conn.COLD_TX, hct_bv, BitVec.toNat_and]
      rw [hv1, hbv]; decide
    · intro hcr
      have hcr_b : brx = true := by
        unfold coldRx at hcr
        dsimp only at hcr
        dsimp only [brx]
        cases hae : c.agreed.ecn <;> cases halg : c.cc.algorithm <;>
          simp only [hae, halg, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcr ⊢ <;>
          tauto
      have hrx2 : rx_bv = 2#8 := by rw [hrx_bv_eq, hcr_b]; rfl
      have htx2 : tx_bv &&& 2#8 = 0#8 := by rw [htx_bv_eq]; cases btx <;> rfl
      have h42 : (4#8 : BitVec 8) &&& 2#8 = 0#8 := rfl
      have h22 : (2#8 : BitVec 8) &&& 2#8 = 2#8 := rfl
      have hbv : (cm_u8.bv : BitVec 8) &&& 2#8 = 2#8 := by
        rw [hcm_bv, hrx2, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
          htx2, h22, BitVec.and_assoc, h42]
        simp
      have hv1 : (cm_u8.val &&& conn.COLD_RX.val) = ((cm_u8.bv : BitVec 8) &&& 2#8).toNat := by
        rw [hbv_val cm_u8, hbv_val conn.COLD_RX, hcr_bv, BitVec.toNat_and]
      rw [hv1, hbv]; decide

/-- `arrive.Conn.arrive_fin`: handles duplicate FIN (restarting 2MSL in `TimeWait`)
and first in-order FIN (`recv.next += 1`, `recv.fin := true`, `recv.early.clear`,
`refresh_cold_mask`, plus state transition + `arm_idle`/`enter_time_wait`). -/
theorem arrive_fin_spec (c : conn.Conn B E) (hrx_lim : c.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_fin iR iM eR eM c = ok c' ∧
      (c.recv.fin = true →
        (c.state = .TimeWait →
          ∃ tm : conn.Timers,
            c' = { c with
              state := .TimeWait, changed := true, ack_owed := true, timers := tm,
              keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
              reopen := { c.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.state ≠ .TimeWait → c' = { c with ack_owed := true })) ∧
      (c.recv.fin = false →
        ∃ next1 : U64, next1.val = c.recv.next.val + 1 ∧
        ∃ cm : U8,
          (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          let c1 : conn.Conn B E :=
            { c with
              cold_mask := cm,
              recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } } }
          ColdMaskSound c1 ∧
          (c.state = .Established →
            (c.idle = .Off → c' = { c1 with state := .CloseWait, ack_owed := true, changed := true }) ∧
            (c.idle = .On → ∃ idl w : U64,
              let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
              c' = { c2 with
                timers := { c1.timers with idle := idl, wake := w },
                keep_alive_at := keepAliveVal c2, user_timeout_at := userTimeoutVal c2 } ∧
              idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
              w.val = min c1.timers.retransmit.val
                (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val idl.val))))) ∧
          (c.state = .FinWait1 →
            ((c.send.fin = .None ∨ c.send.fin = .Queued) →
              (c.idle = .Off → c' = { c1 with state := .CloseWait, ack_owed := true, changed := true }) ∧
              (c.idle = .On → ∃ idl w : U64,
                let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
                c' = { c2 with
                  timers := { c1.timers with idle := idl, wake := w },
                  keep_alive_at := keepAliveVal c2, user_timeout_at := userTimeoutVal c2 } ∧
                idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
                w.val = min c1.timers.retransmit.val
                  (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val idl.val))))) ∧
            (∀ at', c.send.fin = .Sent at' →
              (c.send.una.val > at'.val →
                ∃ tm : conn.Timers,
                  c' = { c1 with
                    state := .TimeWait, ack_owed := true, changed := true, timers := tm,
                    keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
                    reopen := { c1.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
                  tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
                  tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
                  tm.wake = tm.time_wait) ∧
              (¬ (c.send.una.val > at'.val) →
                (c.idle = .Off → c' = { c1 with state := .Closing, ack_owed := true, changed := true }) ∧
                (c.idle = .On → ∃ idl w : U64,
                  let c2 := { c1 with state := .Closing, ack_owed := true, changed := true }
                  c' = { c2 with
                    timers := { c1.timers with idle := idl, wake := w },
                    keep_alive_at := keepAliveVal c2, user_timeout_at := userTimeoutVal c2 } ∧
                  idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
                  w.val = min c1.timers.retransmit.val
                    (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val idl.val))))))) ∧
          (c.state = .FinWait2 →
            ∃ tm : conn.Timers,
              c' = { c1 with
                state := .TimeWait, ack_owed := true, changed := true, timers := tm,
                keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
                reopen := { c1.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
              tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
              tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
              tm.wake = tm.time_wait) ∧
          ((c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait) →
            c' = { c1 with ack_owed := true, changed := true })) := by
  unfold arrive.Conn.arrive_fin
  have hse_ack : ∀ st, c.state = st →
      ({ c with state := st, ack_owed := true } : conn.Conn B E) = { c with ack_owed := true } :=
    fun _ h => by rw [← h]
  have hse_id : ∀ st, c.state = st → ({ c with state := st } : conn.Conn B E) = c :=
    fun _ h => by rw [← h]
  cases hrf : c.recv.fin with
  | true =>
    simp only [hrf, ↓reduceIte]
    split
    all_goals (
      rename_i hst
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true])
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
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
      (UScalar.add_spec (x := c.recv.next) (y := 1#u64) (by rw [hmax, h1v]; omega))
    let c0 : conn.Conn B E :=
      { c with recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } } }
    obtain ⟨cm, hrcm, hdef, hcms⟩ := refresh_cold_mask_spec iR iM eR eM c0
    let c1 : conn.Conn B E :=
      { c with
        cold_mask := cm,
        recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } } }
    have hc1_eq : ({ c0 with cold_mask := cm } : conn.Conn B E) = c1 := rfl
    have hc1_st : c1.state = c.state := rfl
    have hc1_fin : c1.send.fin = c.send.fin := rfl
    have hc1_una : c1.send.una = c.send.una := rfl
    have hc1_idle : c1.idle = c.idle := rfl
    have hc1_now : c1.now = c.now := rfl
    simp only [hrf, Bool.false_eq_true, ↓reduceIte]
    rw [hadd, bind_ok, assemble.Runs.clear, bind_ok, hrcm, bind_ok, hc1_eq]
    split
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
      · refine ⟨{ c1 with state := .CloseWait, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
        obtain ⟨idl, w, harm, -, -⟩ := arm_idle_general_spec iR iM eR eM c2
        refine ⟨{ c2 with
            timers := { c2.timers with idle := idl, wake := w },
            keep_alive_at := keepAliveVal c2,
            user_timeout_at := userTimeoutVal c2 }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]
        have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
          rw [hc1_idle, hid]
        rw [hm_on, bind_ok]; simp only [↓reduceIte]
        exact harm
    · rename_i hst; rw [hc1_st] at hst
      rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
      · refine ⟨{ c1 with state := .CloseWait, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms,
            (fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
        obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
        refine ⟨_, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms,
            (fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]
        have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
          rw [hc1_idle, hid]
        rw [hm_on, bind_ok]; simp only [↓reduceIte]
        exact harm
    · rename_i hst; rw [hc1_st] at hst
      split
      · rename_i hfin; rw [hc1_fin] at hfin
        rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
        · refine ⟨{ c1 with state := .CloseWait, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
          obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          rw [idle_on_spec]
          have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hc1_idle, hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          exact harm
      · rename_i hfin; rw [hc1_fin] at hfin
        rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
        · refine ⟨{ c1 with state := .CloseWait, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
          obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          rw [idle_on_spec]
          have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hc1_idle, hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          exact harm
      · rename_i at' hfin; rw [hc1_fin] at hfin
        by_cases hgt : c.send.una > at'
        · have hgtv : c.send.una.val > at'.val := hgt
          obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ :=
            enter_time_wait_spec iR iM eR eM { c1 with ack_owed := true, changed := true } c.now
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                (fun at0 hat0 => by
                  rw [hfin] at hat0; cases hat0
                  exact ⟨(fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), (fun h => absurd hgtv h)⟩)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [hc1_una, hgt, decide_true, ↓reduceIte, bind_ok, hc1_now]
          exact htw
        · have hngtv : ¬ (c.send.una.val > at'.val) := hgt
          rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
          · refine ⟨{ c1 with state := .Closing, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
              (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
                (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                  (fun at0 hat0 => by
                    rw [hfin] at hat0; cases hat0
                    exact ⟨(fun h => absurd h hngtv), (fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩)⟩)⟩),
                (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
            simp only [hc1_una, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
          · let c2 := { c1 with state := .Closing, ack_owed := true, changed := true }
            obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
            refine ⟨_, ?_, (fun h => by cases h),
              (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
                (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                  (fun at0 hat0 => by
                    rw [hfin] at hat0; cases hat0
                    exact ⟨(fun h => absurd h hngtv), (fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩)⟩)⟩),
                (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
            simp only [hc1_una, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [idle_on_spec]
            have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
              rw [hc1_idle, hid]
            rw [hm_on, bind_ok]; simp only [↓reduceIte]
            exact harm
    · rename_i hst; rw [hc1_st] at hst
      obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ :=
        enter_time_wait_spec iR iM eR eM { c1 with ack_owed := true, changed := true } c.now
      refine ⟨_, ?_, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩),
          (fun h => by rw [hst] at h; rcases h with h | h | h | h <;> cases h)⟩)⟩
      rw [hc1_now]; exact htw
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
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

end conn

section host
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `Tcp.row_would_owe_reset` on a Phase 3 or Phase 2 row (`IsClosingState` or
`IsOpenDataState`): `false` on `<RST>`, else `time_wait_due ∨ (reached retransmit ∧ max > una) ∨ reached user_timeout_at`. -/
theorem row_would_owe_reset_phase3_spec (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (row : conn.Conn Bf Rn) (seg : arrive.Seg) (now : U64)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hst : IsClosingState row.state ∨ IsOpenDataState row.state) :
    Tcp.row_would_owe_reset mem s at_ seg now =
      ok (!((seg.flags &&& arrive.RST) != 0#u8) &&
        (isTimeWaitDue row now ||
          (decide (row.timers.retransmit.val < seq.FAR.val ∧ row.timers.retransmit.val ≤ now.val) &&
            decide (row.send.una.val < row.send.max.val)) ||
          decide (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now.val))) := by
  unfold Tcp.row_would_owe_reset
  rw [hrow, bind_ok]
  dsimp only
  rw [arrive_has_spec, bind_ok]
  cases hrst : ((seg.flags &&& arrive.RST) != 0#u8)
  · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
    rw [time_wait_due_spec, bind_ok]
    have hreach : ∀ a : U64, seq.reached a now =
        ok (decide (a.val < seq.FAR.val ∧ a.val ≤ now.val)) := fun a => by
      unfold seq.reached
      by_cases h1 : a < seq.FAR <;> by_cases h2 : now ≥ a
      · have h1v : a.val < seq.FAR.val := h1; have h2v : a.val ≤ now.val := h2; simp [h1, h2, h1v, h2v]
      · have h2v : ¬ (a.val ≤ now.val) := h2; simp [h1, h2, h2v]
      · have h1v : ¬ (a.val < seq.FAR.val) := h1; simp [h1, h2, h1v]
      · have h1v : ¬ (a.val < seq.FAR.val) := h1; simp [h1, h2, h1v]
    rw [hreach row.timers.retransmit, bind_ok, hreach row.user_timeout_at, bind_ok]
    cases isTimeWaitDue row now <;>
      cases decide (row.timers.retransmit.val < seq.FAR.val ∧ row.timers.retransmit.val ≤ now.val) <;>
      cases decide (row.send.una.val < row.send.max.val) <;>
      cases decide (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ now.val) <;>
      rcases hst with h | h <;> cases hs : row.state <;>
      simp [IsClosingState, IsOpenDataState, hs] at h ⊢
  · simp

end host

end TcpLayerTopCloseArriveSpec
