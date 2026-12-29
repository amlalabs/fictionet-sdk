import LinkLayer.Lemmas.PlacesAttr
import RfcFormLinkCalls.Memory

/-! # The places of a host's memory, read and written

A storage that keeps the laws shows its places as a list, `val`, and as a slice, `to_slice`. `back` writes a slice of the
same length into it, and `val` then shows that slice (`back_val`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace Link.Calls

section Storage

variable {X T : Type} {asRef : core.convert.AsRef X (Slice T)} {asMut : core.convert.AsMut X (Slice T)}

/-- The places as the slice that `as_ref` lends. -/
def placesSlice (asRef : core.convert.AsRef X (Slice T)) (storage : X) : Slice T :=
  match (asRef.as_ref storage).match with
  | .ok lent => lent
  | _ => Slice.new T

theorem placesSlice_val (asRef : core.convert.AsRef X (Slice T)) (storage : X) :
    (placesSlice asRef storage).val = placesOf asRef storage := by
  unfold placesSlice placesOf
  split <;> simp_all

theorem placesSlice_length (asRef : core.convert.AsRef X (Slice T)) (storage : X) :
    (placesSlice asRef storage).length = (placesOf asRef storage).length :=
  congrArg List.length (placesSlice_val asRef storage)

theorem placesSlice_len (asRef : core.convert.AsRef X (Slice T)) (storage : X) :
    (placesSlice asRef storage).len.val = (placesOf asRef storage).length :=
  placesSlice_length asRef storage

theorem placesOf_length_le (asRef : core.convert.AsRef X (Slice T)) (storage : X) :
    (placesOf asRef storage).length ≤ Usize.max :=
  placesSlice_length asRef storage ▸ (placesSlice asRef storage).property

/-- The storage with the slice that `as_mut` lent written back. -/
def placesBack (asMut : core.convert.AsMut X (Slice T)) (storage : X) : Slice T → X :=
  match (asMut.as_mut storage).match with
  | .ok lent => lent.2
  | _ => fun _ => storage

theorem as_ref_places (lawful : Machines.Storage.SliceLawful asRef asMut) (storage : X) :
    asRef.as_ref storage = ok (placesSlice asRef storage) := by
  obtain ⟨_, _, read, -, -⟩ := lawful storage
  simp only [placesSlice, read, Result.match.ok]

theorem as_mut_places (lawful : Machines.Storage.SliceLawful asRef asMut) (storage : X) :
    asMut.as_mut storage = ok (placesSlice asRef storage, placesBack asMut storage) := by
  obtain ⟨_, _, read, lent, -⟩ := lawful storage
  simp only [placesSlice, read, Result.match.ok, placesBack, lent]

theorem placesOf_back (lawful : Machines.Storage.SliceLawful asRef asMut) (storage : X) (new : Slice T)
    (same : new.val.length = (placesOf asRef storage).length) :
    placesOf asRef (placesBack asMut storage new) = new.val := by
  obtain ⟨_, _, read, lent, shows⟩ := lawful storage
  simp only [placesOf, read, Result.match.ok] at same
  simp only [placesOf, placesBack, lent, Result.match.ok, shows new same]

end Storage

namespace LinkMemory

variable {m : LinkMemory}

/-- The IPv6 side of the link's state. -/
abbrev NdState (m : LinkMemory) := nd.Nd m.M (Std.Array U32 4#usize) m.Neighbours (Std.Array nd.Own 4#usize)
  m.Neighbours6 (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) m.Notices

/-- The places for neighbours. -/
abbrev Neighbours.val (x : m.Neighbours) : List Neighbour := placesOf m.neighboursRef x

/-- The places for neighbours, as the slice the link reads. -/
abbrev Neighbours.to_slice (x : m.Neighbours) : Slice Neighbour := placesSlice m.neighboursRef x

/-- The storage with its places for neighbours written. -/
abbrev Neighbours.back (x : m.Neighbours) (new : Slice Neighbour) : m.Neighbours := placesBack m.neighboursMut x new

@[simp] theorem nb_slice_val (x : m.Neighbours) : x.to_slice.val = x.val := placesSlice_val m.neighboursRef x

@[simp, scalar_tac x.to_slice.length] theorem nb_slice_length (x : m.Neighbours) : x.to_slice.length = x.val.length :=
  placesSlice_length m.neighboursRef x

@[simp, scalar_tac x.to_slice.len] theorem nb_slice_len (x : m.Neighbours) : x.to_slice.len.val = x.val.length :=
  placesSlice_len m.neighboursRef x

@[scalar_tac x.val] theorem nb_length_le (x : m.Neighbours) : x.val.length ≤ Usize.max := placesOf_length_le m.neighboursRef x

@[simp, link_places] theorem neighbours_ref (x : m.Neighbours) : m.neighboursRef.as_ref x = ok x.to_slice := as_ref_places m.neighboursLaw x

@[simp, link_places] theorem neighbours_mut (x : m.Neighbours) : m.neighboursMut.as_mut x = ok (x.to_slice, x.back) := as_mut_places m.neighboursLaw x

@[simp] theorem Neighbours.back_val (x : m.Neighbours) (new : Slice Neighbour) (same : new.val.length = x.val.length) :
    (x.back new).val = new.val := placesOf_back m.neighboursLaw x new same

/-- The places for IPv6 neighbours. -/
abbrev Neighbours6.val (x : m.Neighbours6) : List nd.Neighbour6 := placesOf m.neighbours6Ref x

/-- The places for IPv6 neighbours, as the slice the link reads. -/
abbrev Neighbours6.to_slice (x : m.Neighbours6) : Slice nd.Neighbour6 := placesSlice m.neighbours6Ref x

/-- The storage with its places for IPv6 neighbours written. -/
abbrev Neighbours6.back (x : m.Neighbours6) (new : Slice nd.Neighbour6) : m.Neighbours6 := placesBack m.neighbours6Mut x new

@[simp] theorem cache_slice_val (x : m.Neighbours6) : x.to_slice.val = x.val := placesSlice_val m.neighbours6Ref x

@[simp, scalar_tac x.to_slice.length] theorem cache_slice_length (x : m.Neighbours6) : x.to_slice.length = x.val.length :=
  placesSlice_length m.neighbours6Ref x

@[simp, scalar_tac x.to_slice.len] theorem cache_slice_len (x : m.Neighbours6) : x.to_slice.len.val = x.val.length :=
  placesSlice_len m.neighbours6Ref x

@[scalar_tac x.val] theorem cache_length_le (x : m.Neighbours6) : x.val.length ≤ Usize.max := placesOf_length_le m.neighbours6Ref x

@[simp, link_places] theorem neighbours6_ref (x : m.Neighbours6) : m.neighbours6Ref.as_ref x = ok x.to_slice := as_ref_places m.neighbours6Law x

@[simp, link_places] theorem neighbours6_mut (x : m.Neighbours6) : m.neighbours6Mut.as_mut x = ok (x.to_slice, x.back) := as_mut_places m.neighbours6Law x

@[simp] theorem Neighbours6.back_val (x : m.Neighbours6) (new : Slice nd.Neighbour6) (same : new.val.length = x.val.length) :
    (x.back new).val = new.val := placesOf_back m.neighbours6Law x new same

/-- The places for notices. -/
abbrev Notices.val (x : m.Notices) : List OwedUp := placesOf m.noticesRef x

/-- The places for notices, as the slice the link reads. -/
abbrev Notices.to_slice (x : m.Notices) : Slice OwedUp := placesSlice m.noticesRef x

/-- The storage with its places for notices written. -/
abbrev Notices.back (x : m.Notices) (new : Slice OwedUp) : m.Notices := placesBack m.noticesMut x new

@[simp] theorem up_slice_val (x : m.Notices) : x.to_slice.val = x.val := placesSlice_val m.noticesRef x

@[simp, scalar_tac x.to_slice.length] theorem up_slice_length (x : m.Notices) : x.to_slice.length = x.val.length :=
  placesSlice_length m.noticesRef x

@[simp, scalar_tac x.to_slice.len] theorem up_slice_len (x : m.Notices) : x.to_slice.len.val = x.val.length :=
  placesSlice_len m.noticesRef x

@[scalar_tac x.val] theorem up_length_le (x : m.Notices) : x.val.length ≤ Usize.max := placesOf_length_le m.noticesRef x

@[simp, link_places] theorem notices_ref (x : m.Notices) : m.noticesRef.as_ref x = ok x.to_slice := as_ref_places m.noticesLaw x

@[simp, link_places] theorem notices_mut (x : m.Notices) : m.noticesMut.as_mut x = ok (x.to_slice, x.back) := as_mut_places m.noticesLaw x

@[simp] theorem Notices.back_val (x : m.Notices) (new : Slice OwedUp) (same : new.val.length = x.val.length) :
    (x.back new).val = new.val := placesOf_back m.noticesLaw x new same

end LinkMemory

end Link.Calls
