import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Top.Broadcasts
import LinkLayer.Effect.HeaderFrame
import LinkLayer.Inv.State.NewTick.Places
import LinkLayer.Top.LimitKept
import LinkLayer.Top.Refused
import LinkLayer.Top.StationKept

/-! # What a program knows of a link between two calls

`reading link` says it: what `Link::new` was given, what the setters set since, and the time the link has reached. A new link
has the reading of what it was made from (`reading_new`), the public reads answer from it, each setter changes its own part,
and every other call leaves all but the time, which does not go back (`Later`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

/-- How many places the tables of neighbors have. -/
structure TablePlaces where
  /-- For the neighbors that ARP looks up. -/
  neighbours : Nat
  /-- For the neighbors of IPv6, the Neighbor Cache. -/
  neighbours6 : Nat

/-- What a program knows of a link. -/
structure Reading where
  medium : Medium
  /-- The hardware address of the station. On bare IP nothing reads it. -/
  address : Std.Array U8 6#usize
  /-- The MTU of the device. -/
  mtu : U32
  /-- The longest frame that the link takes, a setting of the program for which the rules have no word. -/
  limit : Usize
  /-- As many as the memory given to `Link::new` has: a setting of the program too. -/
  places : TablePlaces
  /-- The time that the link has reached. -/
  clock : U64

variable {lm : _root_.Link.Calls.LinkMemory}

def reading (s : lm.State) : Reading where
  medium := s.medium
  address := s.address
  mtu := s.device_mtu
  limit := s.receive_limit
  places := ⟨s.neighbours.val.length, s.nd.cache.val.length⟩
  clock := s.now

/-- A new link is made for a device, with the memory it is given, at time 0. It takes a frame of any length. -/
theorem reading_new {config : memory.Config} {arenas : lm.Arenas} {medium address sources deviceMtu} {s : lm.State}
    (made : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s)) :
    reading s = { medium, address, mtu := deviceMtu, limit := core.num.Usize.MAX, clock := 0#u64
                  places := ⟨arenas.neighbours.val.length, arenas.neighbours6.val.length⟩ } := by
  have places := new_places made
  cases link_new_to_run _ _ _ _ _ _ _ _ made with
  | created _ _ _ _ _ _ _ _ _ _ _ fields =>
    simp only [reading, places.neighbours, places.neighbours6, fields.mediumEq, fields.addressEq,
      fields.deviceMtuEq, fields.receiveLimitEq, fields.nowEq]

/-! ## The public reads answer from it -/

theorem receive_limit_reads (s : lm.State) : Link.impl.receive_limit lm.mem s = ok (reading s).limit :=
  receive_limit_eq lm.mem s

theorem hardware_addr_reads (s : lm.State) :
    Link.hardware_addr lm.mem s = ok (match (reading s).medium with | .Ethernet => some (reading s).address | .Ip => none) :=
  LinkHardware.hardware_addr_spec lm.mem s

/-- Toward an IPv6 next hop a router may have set a smaller one. -/
theorem mtu_for_v4_reads (s : lm.State) (hop : Std.Array U8 4#usize) :
    Link.mtu_for lm.mem s (.V4 hop) = ok (reading s).mtu := mtu_for_v4 lm.mem s hop

/-- The medium is a public field. -/
theorem medium_reads (s : lm.State) : (reading s).medium = s.medium := rfl

/-- So is the Neighbor Cache. -/
theorem neighbours6_reads (s : lm.State) : (reading s).places.neighbours6 = s.nd.cache.val.length := rfl

/-! ## The calls -/

/-- What a program knows of `a` holds of `b`, and the time has not gone back. -/
def Later (a b : lm.State) : Prop :=
  reading b = { reading a with clock := (reading b).clock } ∧ (reading a).clock.val ≤ (reading b).clock.val

namespace Later

variable {a b c : lm.State}

theorem refl (link : lm.State) : Later link link := ⟨rfl, Nat.le_refl _⟩

theorem trans (first : Later a b) (next : Later b c) : Later a c :=
  ⟨by rw [next.1, first.1], first.2.trans next.2⟩

/-- What holds of a link whatever the time holds later. -/
theorem keeps {P : Reading → Prop} (later : Later a b) (any_time : ∀ {known clock}, P known → P { known with clock })
    (before : P (reading a)) : P (reading b) := later.1 ▸ any_time before

theorem medium (later : Later a b) : b.medium = a.medium :=
  later.keeps (P := (·.medium = a.medium)) id rfl

private theorem of (station : StationLater a b) (limit : b.receive_limit = a.receive_limit)
    (places : tablePlaces b = tablePlaces a) : Later a b := by
  obtain ⟨neighbours, neighbours6, -⟩ := tablePlaces_eq.mp places
  exact ⟨by rw [reading, reading, station.medium, station.address, station.device_mtu, limit, neighbours, neighbours6],
    station.2⟩

theorem advance {now} (ran : Link.advance lm.mem a now = ok b) : Later a b :=
  .of (.advance ran) (advance_keeps_receive_limit ran) ((placesKeeper _).advanced rfl ran)

theorem arrive {now frame answer} (ran : lm.takes.arrive a now frame = ok (answer, b)) : Later a b :=
  .of (.arrive ran) (arrive_keeps_receive_limit ran) (arrive_preserves (placesKeeper _) rfl ran)

theorem pull {now answer} (ran : lm.takes.pull a now = ok (answer, b)) : Later a b :=
  .of (.pull ran) (pull_keeps_receive_limit ran) (pull_preserves (placesKeeper _) rfl ran)

theorem prepare {now answer} (ran : lm.layer.prepare a now = ok (answer, b)) : Later a b :=
  .of (.prepare ran) (prepare_keeps_receive_limit ran) (prepare_preserves (placesKeeper _).sending rfl ran)

theorem emit {now} {out out' : Slice U8} (ran : lm.layer.emit a now out = ok (b, out')) : Later a b :=
  .of (.emit ran) (emit_keeps_receive_limit ran) (emit_preserves (placesKeeper _).sending rfl ran)

theorem want {now request} (ran : lm.layer.want a now request = ok b) : Later a b :=
  .of (.want ran) (want_keeps_receive_limit ran) (want_preserves (placesKeeper _).sending rfl ran)

theorem want_retry {now request answer} (ran : lm.layer.want_retry a now request = ok (answer, b)) : Later a b :=
  want (want_of_want_retry lm.mem ran)

theorem header {request answer} (ran : lm.layer.header a request = ok (answer, b)) : Later a b :=
  .of (.header ran) (header_keeps_receive_limit ran) (by rw [header_frame lm.mem ran]; rfl)

theorem send_to {request answer} (ran : Link.send_to lm.mem a request = ok (answer, b)) : Later a b :=
  header (header_of_send_to lm.mem _ _ _ _ ran).choose_spec

theorem wrap {now request} {out out' : Slice U8} (ran : lm.layer.wrap a now request out = ok (b, out')) : Later a b :=
  .of (.wrap ran) (wrap_keeps_receive_limit ran) (wrap_preserves (placesKeeper _).sending rfl ran)

theorem wrap_resolved {now request mac} {out out' : Slice U8}
    (ran : Link.wrap_resolved lm.mem a now request mac out = ok (b, out')) : Later a b :=
  .of (.wrap_resolved ran) (wrap_resolved_keeps_receive_limit ran) (wrap_resolved_preserves (placesKeeper _).sending rfl ran)

theorem learn {address mac now insert announced merged}
    (ran : Link.learn lm.mem a address mac now insert announced = ok (merged, b)) : Later a b :=
  .of (.learn ran) (learn_keeps_receive_limit ran) (learn_places ran)

theorem request {now asked} (ran : discovery.Link.request lm.mem a now asked = ok b) : Later a b :=
  .of (.request ran) (request_keeps_receive_limit ran) (request_step_kept ran).places

theorem refused {now why} (ran : lm.takes.refused a now why = ok b) : Later a b := link_refused ran ▸ .refl a

theorem address4 {request} (ran : Link.address4 lm.mem a request = ok b) : Later a b :=
  .of (.address4 ran) (address4_keeps_parts lm.mem ran).receive_limit (address4_step_kept ran).places

theorem set_ipv4_broadcasts {addresses} (ran : Link.set_ipv4_broadcasts lm.mem a addresses = ok b) : Later a b :=
  .of (.set_ipv4_broadcasts ran) (set_ipv4_broadcasts_keeps_receive_limit ran)
    (tablePlaces_eq.mpr ⟨set_ipv4_broadcasts_places ran, by rw [set_ipv4_broadcasts_frame ran], by rw [set_ipv4_broadcasts_frame ran]⟩)

end Later

/-- The setter of the limit sets it, and nothing else. -/
theorem set_receive_limit_reads {s s' : lm.State} {limit : Usize} (ran : Link.set_receive_limit lm.mem s limit = ok s') :
    reading s' = { reading s with limit } := by
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem s limit).symm.trans ran)
  rfl

/-- The setter of the hardware address sets it when it takes the address, and changes nothing else. -/
theorem set_hardware_addr_reads {s s' : lm.State} {given : Option (Std.Array U8 6#usize)} {taken : Bool}
    (ran : Link.set_hardware_addr lm.mem s given = ok (taken, s')) :
    reading s' = { reading s with address := if taken then given.getD (reading s).address else (reading s).address } := by
  rw [LinkHardware.set_hardware_addr_spec] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  repeat' split
  all_goals simp_all [reading]

-- Outside this file the reading stays closed.
attribute [irreducible] reading

#print axioms reading_new
#print axioms Later.pull

end LinkLayerTop
