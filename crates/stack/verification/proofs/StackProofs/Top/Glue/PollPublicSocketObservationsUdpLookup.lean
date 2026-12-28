import StackProofs.Top.Glue.PollPublicSocketObservationsUdpState

/-! # Which entry and row a UDP handle selects -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A handle's row as an index. -/
private theorem socketRow_val (x : U32) : (UScalar.cast .Usize x : Usize).val = x.val := by
  have bound : x.val < 2 ^ 32 := x.hBounds
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalarTy.numBits, h]; omega
  | inr h => simp [UScalarTy.numBits, h]; omega

/-- What the native lookup answers for any handle. It compares the tag of the
entry on the handle's row: it refuses a row past the end and another tag, the
tag of a removed socket among them. -/
theorem udpSockets_lookup
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (table : UdpSocks) (handle : sockets.UdpHandle) :
    ∃ entries, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries ∧
      ((sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()) ∧
          ∀ entry, entries.val[handle.row.val]? = some entry → entry.tag ≠ handle.tag) ∨
        ∃ slot entry, sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot) ∧
          slot.val = handle.row.val ∧ entries.val[slot.val]? = some entry ∧ entry.tag = handle.tag) := by
  obtain ⟨entries, _, read, _, _⟩ := entriesLaw table.entries
  refine ⟨entries, read, ?_⟩
  have row := socketRow_val handle.row
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry) entries
      (UScalar.cast .Usize handle.row) = ok entries.val[handle.row.val]? := by rw [← row]; rfl
  unfold sockets.udp.UdpSockets.row_of
  simp only [lift, Std.bind_ok, read, get]
  cases found : entries.val[handle.row.val]? with
  | none => exact .inl ⟨rfl, fun _ no => by cases no⟩
  | some entry =>
    by_cases tag : entry.tag = handle.tag
    · exact .inr ⟨_, entry, by simp only [tag, ↓reduceIte], row, by rw [row]; exact found, tag⟩
    · refine .inl ⟨by simp only [tag, ↓reduceIte], fun other at_ => ?_⟩
      cases at_
      exact tag

end StackGlue.Poll
