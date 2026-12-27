module
public import Http1Engine.Effect.Rules.Shared
import all FictionetEngineHttp1.Groups.connection_Rules_slot
@[expose] public section

/-! # Effect lemma for `connection.Rules.slot` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok usub_ok uadd_ok)

namespace Http1EngineRules

set_option autoImplicit false

/-- Exact run relation of `connection.Rules.slot`. -/
inductive SlotRun {P : Usize} (r : connection.Rules P) (o a : Usize) : Prop where
  | inRange (x : Usize) (hadd : r.start + o = ok x) (hlt : x < P) (ha : a = x)
  | wrap (x : Usize) (hadd : r.start + o = ok x) (hge : ¬ x < P) (hsub : x - P = ok a)

/-- Two-way effect lemma for `connection.Rules.slot`. -/
theorem slot_iff {P : Usize} (r : connection.Rules P) (o a : Usize) :
    connection.Rules.slot r o = ok a ↔ SlotRun r o a := by
  unfold connection.Rules.slot
  constructor
  · intro h
    ok_simp h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · exact .inRange x hx ‹_› (ok_eq_ok.mp h).symm
    · exact .wrap x hx ‹_› h
  · intro h
    cases h with
    | inRange x hadd hlt ha => rw [hadd, Std.bind_ok]; simp [hlt, ha]
    | wrap x hadd hge hsub => rw [hadd, Std.bind_ok]; simp [hge, hsub]

theorem slot_ok {P : Usize} (r : connection.Rules P) (o : Usize) (a : Usize)
    (hs : r.start.val < P.val) (ho : o.val ≤ P.val) (h : connection.Rules.slot r o = ok a) :
    a.val = (r.start.val + o.val) % P.val ∧ a.val < P.val := by
  cases (slot_iff r o a).mp h with
  | inRange x hadd hlt ha =>
    subst ha
    have ex := uadd_ok hadd
    have hl : a.val < P.val := by simpa using hlt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | wrap x hadd hge hsub =>
    have ex := uadd_ok hadd
    have hl : ¬ x.val < P.val := by simpa using hge
    have e := usub_ok hsub
    have hP : (r.start.val + o.val) % P.val = r.start.val + o.val - P.val := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- `slot`: the row `off` places after `start`, around the ring. -/
theorem slot_val {P : Usize} {r : connection.Rules P} {off at_ : Usize} (hs : r.start.val < P.val)
    (ho : off.val ≤ P.val) (h : connection.Rules.slot r off = ok at_) :
    at_.val = (r.start.val + off.val) % P.val :=
  (slot_ok r off at_ hs ho h).1

end Http1EngineRules
