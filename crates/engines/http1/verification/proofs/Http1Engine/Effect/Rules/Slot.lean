module
public import Http1Engine.Effect.Rules.Shared
import Library
import all FictionetEngineHttp1.Groups.connection_ring_slot
import all FictionetEngineHttp1.Groups.connection_Rules_slot
@[expose] public section

/-! # Effect lemma for `connection.Rules.slot` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok usub_ok uadd_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Small rings add first. Larger rings measure the distance to the end first. -/
inductive SlotRun (r : connection.Rules P) (o a : Usize) : Prop where
  | inRange (small : P.val ≤ Usize.max / 2 + 1) (add : r.start + o = ok a) (lt : a < P)
  | wrap (small : P.val ≤ Usize.max / 2 + 1) (x : Usize) (add : r.start + o = ok x)
      (ge : ¬ x < P) (sub : x - P = ok a)
  | beforeEnd (large : ¬ P.val ≤ Usize.max / 2 + 1) (left : Usize) (sub : P - r.start = ok left)
      (lt : o < left) (add : r.start + o = ok a)
  | pastEnd (large : ¬ P.val ≤ Usize.max / 2 + 1) (left : Usize) (sub : P - r.start = ok left)
      (ge : ¬ o < left) (diff : o - left = ok a)

/-- After evaluating the constant capacity test, small rings use the original sum. -/
@[simp] theorem ring_slot_eq (capacity start offset : Usize) :
    connection.ring_slot capacity start offset =
      (if capacity.val ≤ Usize.max / 2 + 1 then do
        let pos ← start + offset
        if pos < capacity then ok pos else pos - capacity
      else do
        let left ← capacity - start
        if offset < left then start + offset else offset - left) := by
  obtain ⟨q, div, half⟩ := Library.ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  rw [show core.num.Usize.MAX.val = Usize.max by scalar_tac, show (2#usize).val = 2 by rfl] at half
  obtain ⟨limit, inc, value⟩ := Library.ok_of_spec
    (Usize.add_spec (x := q) (y := 1#usize) (by scalar_tac))
  rw [half, show (1#usize).val = 1 by rfl] at value
  simp only [connection.ring_slot, div, inc, bind_ok, UScalar.le_equiv, value]

theorem slot_iff (r : connection.Rules P) (o a : Usize) :
    connection.Rules.slot r o = ok a ↔ SlotRun r o a := by
  rw [connection.Rules.slot, ring_slot_eq]
  constructor
  · intro h
    split at h
    · obtain ⟨x, add, step⟩ := bind_eq_ok.mp h
      split at step
      · cases ok_eq_ok.mp step
        exact .inRange ‹_› add ‹_›
      · exact .wrap ‹_› x add ‹_› step
    · obtain ⟨left, sub, step⟩ := bind_eq_ok.mp h
      split at step
      · exact .beforeEnd ‹_› left sub ‹_› step
      · exact .pastEnd ‹_› left sub ‹_› step
  · intro h
    cases h with
    | inRange small add lt => simp only [small, add, bind_ok, lt, ↓reduceIte]
    | wrap small _ add ge sub => simp only [small, add, bind_ok, ge, ↓reduceIte, sub]
    | beforeEnd large _ sub lt add => simp only [large, sub, bind_ok, lt, ↓reduceIte, add]
    | pastEnd large _ sub ge diff => simp only [large, sub, bind_ok, ge, ↓reduceIte, diff]

/-- Even a full turn fits. For the small path the largest possible sum
is twice the capacity minus one. -/
theorem slot_returns (r : connection.Rules P) (o : Usize)
    (hs : r.start.val < P.val) (ho : o.val ≤ P.val) :
    ∃ a, connection.Rules.slot r o = ok a := by
  by_cases small : P.val ≤ Usize.max / 2 + 1
  · have odd : Usize.max / 2 * 2 + 1 = Usize.max := by
      rcases System.Platform.numBits_eq with e | e <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, e]
    obtain ⟨x, add, _⟩ := Library.ok_of_spec
      (Usize.add_spec (x := r.start) (y := o) (by scalar_tac))
    by_cases lt : x < P
    · exact ⟨_, (slot_iff _ _ _).mpr (.inRange small add lt)⟩
    obtain ⟨_, sub, _⟩ := Library.ok_of_spec (Usize.sub_spec (x := x) (y := P) (by scalar_tac))
    exact ⟨_, (slot_iff _ _ _).mpr (.wrap small x add lt sub)⟩
  obtain ⟨left, sub, size⟩ := Library.ok_of_spec (Usize.sub_spec (x := P) (y := r.start) hs.le)
  by_cases lt : o < left
  · obtain ⟨_, add, _⟩ := Library.ok_of_spec
      (Usize.add_spec (x := r.start) (y := o) (by scalar_tac))
    exact ⟨_, (slot_iff _ _ _).mpr (.beforeEnd small left sub lt add)⟩
  obtain ⟨_, diff, _⟩ := Library.ok_of_spec (Usize.sub_spec (x := o) (y := left) (by scalar_tac))
  exact ⟨_, (slot_iff _ _ _).mpr (.pastEnd small left sub lt diff)⟩

/-- Both paths compute the original expression in unbounded arithmetic. -/
theorem slot_math {r : connection.Rules P} {o a : Usize}
    (h : connection.Rules.slot r o = ok a) :
    a.val = if r.start.val + o.val < P.val then r.start.val + o.val
      else r.start.val + o.val - P.val := by
  cases (slot_iff r o a).mp h with
  | inRange _ add lt =>
    have := uadd_ok add
    split <;> scalar_tac
  | wrap _ _ add ge sub =>
    have := uadd_ok add
    have := usub_ok sub
    split <;> scalar_tac
  | beforeEnd _ _ sub lt add =>
    have := usub_ok sub
    have := uadd_ok add
    split <;> scalar_tac
  | pastEnd _ _ sub ge diff =>
    have := usub_ok sub
    have := usub_ok diff
    split <;> scalar_tac

theorem slot_ok (r : connection.Rules P) (o : Usize) (a : Usize)
    (hs : r.start.val < P.val) (ho : o.val ≤ P.val) (h : connection.Rules.slot r o = ok a) :
    a.val = (r.start.val + o.val) % P.val ∧ a.val < P.val := by
  have eq := (slot_math h).trans (mod_two _ _ (by omega)).symm
  exact ⟨eq, eq ▸ Nat.mod_lt _ (by omega)⟩

/-- `slot`: the row `off` places after `start`, around the ring. -/
theorem slot_val {r : connection.Rules P} {off at_ : Usize} (hs : r.start.val < P.val)
    (ho : off.val ≤ P.val) (h : connection.Rules.slot r off = ok at_) :
    at_.val = (r.start.val + off.val) % P.val :=
  (slot_ok r off at_ hs ho h).1

end Http1EngineRules
