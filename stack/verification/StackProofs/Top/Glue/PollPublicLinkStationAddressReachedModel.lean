import LinkLayer.Inv.State.Memory
import LinkLayer.Effect.New
import LinkLayer.Effect.Advance

/-! # The station's Ethernet address as a setting that moves

The setter changes one field of the Link. A frame it wrote before has the address that
was set then, in its own octets. A record the Link only owes holds no address of the station: the
call that writes its frame reads the address set then.

`StationAddressReached changes frames link` is what holds at a Link reached by any calls. `changes`
is every setting in order with the Link clock it was made at, the first one being the constructor's.
`frames` is every Ethernet frame written, oldest first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

/-- An address the public setter and the constructor take on Ethernet: not zero, and no group. -/
def StationAddressAllowed (address : Std.Array U8 6#usize) : Prop :=
  LinkEffect.isInvalidEthAddress .Ethernet address = false

/-- The source address of an Ethernet frame. -/
def frameSource (octets : Slice U8) : List U8 := (octets.val.drop 6).take 6

/-- One setting, and the Link clock it was made at. -/
structure StationAddressChange where
  at_ : U64
  address : Std.Array U8 6#usize

/-- A frame the Link wrote, and which setting it was written under, counted from zero. -/
structure StationFrame where
  setting : Nat
  octets : Slice U8

/-- The Link after the settings `changes`, having written `frames`. -/
structure StationAddressReached (changes : List StationAddressChange) (frames : List StationFrame)
    (link : ArrayLink) : Prop where
  current : ∃ earlier last, changes = earlier ++ [last] ∧ link.address = last.address ∧
    last.at_.val ≤ link.now.val
  written : ∀ frame ∈ frames, ∃ change, changes[frame.setting]? = some change ∧
    frameSource frame.octets = change.address.val

/-- The Link with the Ethernet address `address` and everything else kept. -/
abbrev withStationAddress (link : ArrayLink) (address : Std.Array U8 6#usize) : ArrayLink :=
  { link with address }

/-- A call that keeps the address and does not turn the clock back. -/
structure StationLater (before after : ArrayLink) : Prop where
  address : after.address = before.address
  now : before.now.val ≤ after.now.val

theorem StationLater.refl (link : ArrayLink) : StationLater link link := ⟨rfl, Nat.le_refl _⟩

theorem StationLater.trans {a b c : ArrayLink} (first : StationLater a b) (next : StationLater b c) :
    StationLater a c := ⟨next.address.trans first.address, first.now.trans next.now⟩

/-- The constructor's setting. -/
theorem stationAddressReached_start (link : ArrayLink) :
    StationAddressReached [⟨link.now, link.address⟩] [] link where
  current := ⟨[], _, rfl, rfl, Nat.le_refl _⟩
  written := fun _ none_ => by cases none_

namespace StationAddressReached

variable {changes : List StationAddressChange} {frames : List StationFrame} {link next : ArrayLink}

/-- The setter adds one setting, made at the Link's clock. The frames written before keep theirs. -/
theorem set (reached : StationAddressReached changes frames link) (address : Std.Array U8 6#usize) :
    StationAddressReached (changes ++ [⟨link.now, address⟩]) frames (withStationAddress link address) where
  current := ⟨changes, _, rfl, rfl, Nat.le_refl _⟩
  written := fun frame held =>
    have ⟨change, read, source⟩ := reached.written frame held
    have within := (List.getElem?_eq_some_iff.mp read).1
    ⟨change, by rw [List.getElem?_append_left within]; exact read, source⟩

/-- A call that writes no frame. -/
theorem step (reached : StationAddressReached changes frames link) (later : StationLater link next) :
    StationAddressReached changes frames next where
  current :=
    have ⟨earlier, last, same, address, made⟩ := reached.current
    ⟨earlier, last, same, later.address.trans address, made.trans later.now⟩
  written := reached.written

/-- A frame with the address set now is one more frame of the last setting. -/
theorem write (reached : StationAddressReached changes frames link) {octets : Slice U8}
    (source : frameSource octets = link.address.val) :
    StationAddressReached changes (frames ++ [⟨changes.length - 1, octets⟩]) link where
  current := reached.current
  written := fun frame held => by
    rcases List.mem_append.mp held with old | new
    · exact reached.written frame old
    · obtain ⟨earlier, last, rfl, address, _⟩ := reached.current
      cases List.mem_singleton.mp new
      exact ⟨last, by simp, source.trans (congrArg _ address)⟩

/-- With the constructor's setting alone, the address and every frame have it: the fixed reading. -/
theorem fixed {clock : U64} {address : Std.Array U8 6#usize}
    (reached : StationAddressReached [⟨clock, address⟩] frames link) :
    link.address = address ∧ ∀ frame ∈ frames, frameSource frame.octets = address.val := by
  constructor
  · obtain ⟨earlier, last, same, current, _⟩ := reached.current
    cases earlier with
    | nil => cases same; exact current
    | cons _ tail => simp at same
  · intro frame held
    obtain ⟨change, read, source⟩ := reached.written frame held
    have first := List.mem_of_getElem? read
    cases List.mem_singleton.mp first
    exact source

/-- If every setting was an allowed one, so is the address set now. -/
theorem allowed (reached : StationAddressReached changes frames link)
    (each : ∀ change ∈ changes, StationAddressAllowed change.address) : StationAddressAllowed link.address := by
  obtain ⟨_, last, rfl, current, _⟩ := reached.current
  rw [current]
  exact each last (by simp)

end StationAddressReached

end StackGlue.Poll
