import FictionetEngineDns
import DnsEngine.Effect.Lib.Search

/-! # `names::Name::same_octets`, the one place proofs read it

It compares two names octet for octet. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Names

/-- `same_octets` tells whether two names are the same octets. -/
theorem same_octets_iff {a b : names.Name} {same : Bool} (run : names.Name.same_octets a b = ok same) :
    same = true ↔ a.wire.val.take a.len.val = b.wire.val.take b.len.val := by
  have short : ∀ nm : names.Name, nm.len.val ≤ nm.wire.val.length := fun nm => by
    rw [nm.wire.property]; scalar_tac
  have shortA := short a
  have shortB := short b
  simp only [names.Name.same_octets] at run
  split at run
  · rename_i other
    obtain rfl := ok_inj run
    refine iff_of_false nofun fun is_ => ?_
    have := congrArg List.length is_
    simp only [List.length_take] at this
    exact bne_iff_ne.1 other (UScalar.eq_of_val_eq (by omega))
  rename_i length
  have length : a.len = b.len := by_contra fun other => length (bne_iff_ne.2 other)
  have size : (UScalar.cast .Usize a.len).val = a.len.val := by scalar_tac
  rw [← length] at shortB ⊢
  have found := searched (n := UScalar.cast .Usize a.len) (hit := fun _ => false) (miss := true)
    (fits := fun j => a.wire.val[j]? ≠ b.wire.val[j]?)
    (loop := names.Name.same_octets_loop a.len a.wire b.wire)
    (fun i r below run => by
      have inA : i.val < a.wire.val.length := by omega
      have inB : i.val < b.wire.val.length := by omega
      rw [names.Name.same_octets_loop.eq_def] at run
      simp only [lift, bind_ok, UScalar.lt_equiv, below, ↓reduceIte,
        (array_index_iff _ _ _).2 (List.getElem?_eq_getElem inA),
        (array_index_iff _ _ _).2 (List.getElem?_eq_getElem inB)] at run
      simp only [List.getElem?_eq_getElem inA, List.getElem?_eq_getElem inB, ne_eq, Option.some.injEq]
      split at run
      · rename_i differ
        exact .inl ⟨bne_iff_ne.1 differ, (ok_inj run).symm⟩
      · rename_i alike
        exact .inr ⟨fun differ => alike (bne_iff_ne.2 differ), bind_ok_inv run⟩)
    (fun i r past run => by
      rw [names.Name.same_octets_loop.eq_def] at run
      simpa only [lift, bind_ok, UScalar.lt_equiv, Nat.not_lt.2 past, ↓reduceIte, ok.injEq,
        eq_comm] using run) run
  rcases found with ⟨k, -, below, differ, -, rfl⟩ | ⟨alike, rfl⟩
  · refine iff_of_false nofun fun is_ => differ ?_
    have := congrArg (·[k.val]?) is_
    simpa [List.getElem?_take, size ▸ below] using this
  · refine iff_of_true rfl (List.ext_getElem? fun j => ?_)
    simp only [List.getElem?_take]
    split
    · exact not_not.1 (alike j j.zero_le (by omega))
    · rfl

private theorem same_octets_loop_returns (len : U8) (a b : Array U8 255#usize) (i : Usize) :
    names.Name.same_octets_loop len a b i ⦃ _ => True ⦄ := by
  unfold names.Name.same_octets_loop
  step*
termination_by len.val - i.val
decreasing_by scalar_decr_tac

theorem same_octets_returns (a b : names.Name) : names.Name.same_octets a b ⦃ _ => True ⦄ := by
  unfold names.Name.same_octets
  split
  · simp
  · exact same_octets_loop_returns a.len a.wire b.wire 0#usize

end DnsEffect.Names
