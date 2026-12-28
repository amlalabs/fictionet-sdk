import NetProofs.Acceptance.OpenCalls
import NetProofs.Top.Calls.BindUdpRow
import StackProofs.Top.Glue.PollNetTraceUdpRowWidth

/-! # What a refused `bind_udp` leaves

The clause of `RefusalsMeet` on `bind_udp`, with the clause's own text, for the call that runs. The two on TCP are
not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

/-- An index of a slice, as the native code counts it. -/
private theorem index_of {α : Type} {s : Slice α} {i : Nat} {e : α} (here : s.val[i]? = some e) :
    ∃ j : Usize, j.val = i := by
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have most := s.property
  exact ⟨Usize.ofNatCore i (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

private theorem freed_of_turned {h : sockets.UdpHandle} {entries final : Slice sockets.UdpEntry}
    {old new : sockets.UdpEntry} (turned : UdpRowTurned .Free n.sockets.udp left.sockets.udp h entries final old new) :
    UdpFreed n left := by
  refine ⟨entries, final, (UScalar.cast .Usize h.row : Usize).val, old, new, turned.read, turned.left,
    (slice_getElem?_eq_val _ _).symm.trans turned.was, (slice_getElem?_eq_val _ _).symm.trans turned.now,
    turned.unnamed, turned.state, turned.grown, fun i e here named => ?_⟩
  obtain ⟨j, rfl⟩ := index_of here
  by_cases same : j = UScalar.cast .Usize h.row
  · have was := (slice_getElem?_eq_val _ _).symm.trans (same ▸ turned.was)
    cases was.symm.trans here
    exact absurd named turned.unnamed
  · have beside := turned.others j same
    rw [slice_getElem?_eq_val, slice_getElem?_eq_val, UdpRowBeside, here, Option.map_some] at beside
    rcases beside with kept | ⟨_, _, was, _⟩
    · obtain ⟨e', there, eq⟩ := Option.map_eq_some_iff.mp kept
      obtain ⟨state, more⟩ := Prod.mk.inj eq
      exact ⟨e', there, state.trans named, (Prod.mk.inj more).2⟩
    · cases (Prod.mk.inj (Option.some.inj was)).1.symm.trans named

/-- "The row is free again then", and "`Full` when no row is free". -/
theorem bind_udp_with_refuses {T : Type} {into : core.convert.Into T LocalEnd} {at_ : T}
    {e : BindError} {options : UdpOptions} (reached : Reached n)
    (ran : nativeOpens.bindUdpWith p into n at_ options = ok (.Err e, left)) :
    (e ≠ .Full → UdpFreed n left) ∧ (e = .Full → ¬ UdpRoom n) := by
  obtain ⟨dev, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨m, reached, fits⟩ := public_net_udp_rows_fit start calls
  refine ⟨fun other => ?_, fun full ⟨entries, free, read, held, state, room⟩ => ?_⟩
  · obtain ⟨_, _, _, _, _, turned⟩ := bind_udp_with_refused reached ran other
    exact freed_of_turned turned
  · obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp held
    obtain ⟨j, rfl⟩ := index_of here
    obtain ⟨_, again, length, _⟩ := (udp_table_of reached).backing
    cases Library.ok_inj (again.symm.trans read)
    have inside : j.val < entries.length := (List.getElem?_eq_some_iff.mp here).1
    rw [length] at inside
    have row : (UScalar.cast .Usize (UScalar.cast .U32 j : U32) : Usize) = j := UScalar.eq_of_val_eq (by
      rw [U32.cast_Usize_val_eq, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_trans inside fits))
    exact bind_udp_with_finds (r := UScalar.cast .U32 j) reached read
      (by rw [row]; exact (slice_getElem?_eq_val _ _).trans here) state room ran full

#print axioms bind_udp_with_refuses

end NetAccept
