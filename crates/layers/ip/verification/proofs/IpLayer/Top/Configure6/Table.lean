import IpLayer.Effect.Apply6Loop
import IpLayer.Effect.Apply6

/-! # The IPv6 addresses a caller configures: what IP keeps of them and which it holds

`Ip::configure6` keeps the first eight addresses given with what the link reported of each
(`ConfiguredTable`), and holds those `heldSix` names. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend

set_option autoImplicit false

namespace IpLayerSix

/-- What IP's own table `six` holds as the link's report of `address`, whether unique, whether
deprecated, and whether a duplicate: that of its first place, and none when it has none. -/
def reportedSix (six : Configured6) (address : U128) : Bool × Bool × Bool :=
  (((placesOf six).find? fun place => decide (place.1.address = address)).map (·.2)).getD (false, false, false)

/-- The table of the first `count` addresses of `addrs`, each with what the link reported of it
in the table `old`. -/
structure ConfiguredTable (addrs : Slice Cidr6) (old six : Configured6) (count : Usize) : Prop where
  addresses : six.addresses.val.take count.val = addrs.val.take count.val
  assigned : six.assigned.val.take count.val =
    (addrs.val.take count.val).map fun cidr => (reportedSix old cidr.address).1
  deprecated : six.deprecated.val.take count.val =
    (addrs.val.take count.val).map fun cidr => (reportedSix old cidr.address).2.1
  duplicate : six.duplicate.val.take count.val =
    (addrs.val.take count.val).map fun cidr => (reportedSix old cidr.address).2.2

/-- An address `Host::add6` takes: one a host may hold. -/
def addsSix (cidr : Cidr6) : Bool := decide (Addr6Ok cidr)

/-- The addresses `Ip::apply6` installs from the table `six` into `room` places:
those reported unique, the preferred before the deprecated, each in the order
configured, as many as there are places for. -/
def installedSix (six : Configured6) (room : Nat) : List Cidr6 :=
  ((assignedFrom six 0).filter addsSix).take room

/-- The addresses held of those `asked`, in `room` places: the ones the link reported unique in
`old` ("an address on which the Duplicate Address Detection procedure is applied is said to be
tentative until the procedure has completed successfully", RFC 4862 5.4), the preferred ones before
the deprecated ones ("a deprecated address SHOULD NOT be used to initiate new communications",
5.5.4), each in the order given. An address not configured before is not reported unique yet. -/
def heldSix (old : Configured6) (room : Nat) (asked : List Cidr6) : List Cidr6 :=
  ((asked.filter fun cidr => (reportedSix old cidr.address).1 = true ∧ (reportedSix old cidr.address).2.1 = false) ++
    asked.filter fun cidr => (reportedSix old cidr.address).1 = true ∧ (reportedSix old cidr.address).2.1 = true).take room

/-- The places of a configured table: each address with what was reported of it. -/
private theorem ConfiguredTable.places {addrs : Slice Cidr6} {old six : Configured6}
    (table : ConfiguredTable addrs old six six.len) :
    placesOf six = (addrs.val.take six.len.val).map fun cidr => (cidr, reportedSix old cidr.address) := by
  have zipped (list : List Cidr6) : list.zip ((list.map fun cidr => (reportedSix old cidr.address).1).zip
      ((list.map fun cidr => (reportedSix old cidr.address).2.1).zip
        (list.map fun cidr => (reportedSix old cidr.address).2.2))) =
      list.map fun cidr => (cidr, reportedSix old cidr.address) := by
    induction list with
    | nil => rfl
    | cons cidr rest ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  rw [placesOf, table.addresses, table.assigned, table.deprecated, table.duplicate]
  exact zipped _

/-- From a configured table of addresses a host may hold, those installed are `heldSix` of the
addresses given. -/
theorem ConfiguredTable.installed {addrs : Slice Cidr6} {old six : Configured6}
    (table : ConfiguredTable addrs old six six.len) (room : Nat) (good : ∀ cidr ∈ addrs.val, Addr6Ok cidr) :
    installedSix six room = heldSix old room (addrs.val.take six.len.val) := by
  have one (dep : Bool) : holdFrom six dep 0 =
      (addrs.val.take six.len.val).filter fun cidr =>
        (reportedSix old cidr.address).1 = true ∧ (reportedSix old cidr.address).2.1 = dep := by
    rw [holdFrom, table.places, List.drop_zero, List.filter_map, List.map_map]
    simp only [Function.comp_def, List.map_id']
    refine List.filter_congr fun cidr _ => ?_
    rcases reportedSix old cidr.address with ⟨unique, deprecated, dup⟩
    cases unique <;> cases deprecated <;> cases dep <;> rfl
  rw [installedSix, assignedFrom, one, one, heldSix, List.filter_eq_self.mpr]
  intro cidr inside
  refine decide_eq_true (good cidr ?_)
  rcases List.mem_append.mp inside with h | h <;> exact List.mem_of_mem_take (List.mem_filter.mp h).1

end IpLayerSix
