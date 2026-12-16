import StorageLaws
import Library
import FictionetStack.Groups.sockets_udp_UdpSockets
import FictionetStack.Groups.sockets_Use

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- Slice `Usize` lookup equals underlying list lookup at `i.val`. -/
theorem slice_getElem?_eq_val {α : Type} (s : Slice α) (i : Usize) :
    s[i]? = s.val[i.val]? := rfl

/-- `List.set_opt` with `some x` equals `List.set`. -/
theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih => cases i <;> simp [List.set_opt, ih]

/-- Lookup at the written index of `Slice.set_opt s i (some x)`. -/
theorem slice_set_opt_some_getElem?_self {α : Type} (s : Slice α) (i : Usize) (x : α)
    (hi : i.val < s.val.length) : (s.set_opt i (some x))[i]? = some x := by
  rw [slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_self hi

/-- Lookup at any distinct index of `Slice.set_opt s i (some x)`. -/
theorem slice_set_opt_some_getElem?_ne {α : Type} (s : Slice α) (i j : Usize) (x : α)
    (hne : i ≠ j) : (s.set_opt i (some x))[j]? = s[j]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_ne (fun h => hne (UScalar.eq_of_val_eq h))

/-- UDP layer `memory.Memory` projected from `sockets.UdpMemory`. -/
abbrev udpMemOf {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

/-- UDP socket-table `layer.Rows` projected from `sockets.UdpMemory`. -/
abbrev udpRowsOf {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Number of `Use.Named` entries in a list of UDP entries. -/
def udpNamedCount : List sockets.UdpEntry → Nat
  | [] => 0
  | e :: rest => (match e.state with | .Named => 1 | _ => 0) + udpNamedCount rest

end StackGlue.Poll
