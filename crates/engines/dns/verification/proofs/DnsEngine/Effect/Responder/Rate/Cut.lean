import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `responder::rate::cut`, the one place proofs read it

`cut octets bits` keeps the first `bits` bits of the octets, the highest of each octet first, and clears the others. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- `new` is the octet `old` at place `j` with the bits past the first `bits` of all octets cleared. -/
def Cut (bits j : Nat) (old new : U8) : Prop :=
  ∀ k < 8, new.val.testBit k = (decide (8 * j + (7 - k) < bits) && old.val.testBit k)

private theorem mask_bit : ∀ s < 8, 0 < s → ∀ k < 8, ((65280 >>> s) % 256).testBit k = decide (7 - k < s) := by decide

/-- One turn of the loop writes the octet at `at`. -/
private theorem turn {N : Usize} (octets out : Array U8 N) {bits «at» first i : Usize} (below : «at».val < N.val)
    (isFirst : first.val = «at».val * 8) (isLast : i.val = first.val + 8) (cleared : out.val[«at».val]! = 0#u8) :
    (if i <= bits then do
        let i1 ← Array.index_usize octets «at»
        Array.update out «at» i1
      else if first < bits then do
        let i1 ← bits - first
        let i2 ← 65280#u16 >>> i1
        let mask ← lift (UScalar.cast .U8 i2)
        let i3 ← Array.index_usize octets «at»
        let i4 ← lift (i3 &&& mask)
        Array.update out «at» i4
      else ok out) ⦃ out1 =>
        (∀ j, j ≠ «at».val → out1.val[j]! = out.val[j]!) ∧ Cut bits.val «at».val octets.val[«at».val]! out1.val[«at».val]! ⦄ := by
  split
  · step*
    refine ⟨fun j other => by simp_all, fun k low => ?_⟩
    simp_all
    omega
  · split
    · step*
      refine ⟨fun j other => by simp_all, fun k low => ?_⟩
      have kept := mask_bit (bits.val - «at».val * 8) (by scalar_tac) (by scalar_tac) k low
      simp_all
      grind
    · refine (WP.spec_ok _).mpr ⟨fun _ _ => rfl, fun k low => ?_⟩
      simp_all
      omega

private theorem cut_loop_spec {N : Usize} (octets out : Array U8 N) (bits «at» : Usize) (room : 8 * N.val + 8 ≤ Usize.max)
    (cleared : ∀ j, «at».val ≤ j → j < N.val → out.val[j]! = 0#u8) :
    responder.rate.cut_loop octets bits out «at» ⦃ after =>
      (∀ j < «at».val, after.val[j]! = out.val[j]!) ∧ ∀ j, «at».val ≤ j → j < N.val → Cut bits.val j octets.val[j]! after.val[j]! ⦄ := by
  rw [responder.rate.cut_loop]
  split
  · step*
    step with turn octets out
    step
    step with cut_loop_spec octets
    grind
  · exact (WP.spec_ok _).mpr ⟨fun _ _ => rfl, fun j _ _ => by scalar_tac⟩
termination_by N.val - «at».val
decreasing_by all_goals scalar_tac

/-- What `cut` answers. -/
theorem cut_ok {N : Usize} (octets : Array U8 N) (bits : U8) (room : 8 * N.val + 8 ≤ Usize.max) :
    ∃ out, responder.rate.cut octets bits = ok out ∧ ∀ j < N.val, Cut bits.val j octets.val[j]! out.val[j]! := by
  obtain ⟨out, run, -, all⟩ := Lib.ok_of_spec (cut_loop_spec octets (Array.repeat N 0#u8) (UScalar.cast .Usize bits) 0#usize room (by simp_all))
  exact ⟨out, by simpa [responder.rate.cut, lift] using run, by simpa using all⟩

end DnsEffect.Responder.Rate
