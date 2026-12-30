import FictionetEngineDhcp.Groups.contains_loop
import DhcpEngine.Effect.Values.ValidLoops
import Library

/-! # The last word of the acceptable server list -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

/-- This includes a list ending three bytes below the largest slice size.
There is no next word to read, even if advancing would overflow. -/
theorem contains_end (xs : Slice U8) (server : U32) :
    contains_loop xs server xs.len = ok false := by
  rw [contains_loop]
  obtain ⟨n, sub, hv, -⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := xs.len) (y := xs.len) (by simp))
  have short : ¬ n ≥ 4#usize := by scalar_tac
  simp only [sub, bind_ok, short, ↓reduceIte]

private theorem scan_returns (xs : Slice U8) (server : U32) (i : Usize)
    (inside : i.val ≤ xs.val.length) :
    ∃ b, contains_loop xs server i = ok b := by
  by_cases last : i = xs.len
  · subst i
    exact ⟨false, contains_end xs server⟩
  obtain ⟨n, sub, hv, -⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := xs.len) (y := i) inside)
  rw [contains_loop]
  simp only [sub, bind_ok]
  split
  · obtain ⟨v, be, -⟩ := DhcpEngineValues.values_be32_spec xs i (by scalar_tac)
    rw [be, bind_ok]
    split
    · exact ⟨_, rfl⟩
    obtain ⟨j, add, jv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 4#usize) (by scalar_tac))
    rw [add, bind_ok]
    exact scan_returns xs server j (by scalar_tac)
  · exact ⟨_, rfl⟩
termination_by xs.val.length - i.val
decreasing_by scalar_tac

theorem contains_returns (xs : Slice U8) (server : U32) :
    ∃ b, fictionet_engine_dhcp.contains xs server = ok b :=
  scan_returns xs server 0#usize (by simp)

end DhcpReturns
