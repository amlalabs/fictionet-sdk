import LayerLinkAcceptance.Start
import RfcFormLinkCalls.Requested

/-! # Links that `RequestRule` refuses

Each is asked for one address on a new Ethernet link. `deaf` drops the request, `untested` assigns a unicast address with
no test, `takesLoopback` takes ::1, and `silent` assigns an anycast address and does not tell IP. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open Link.Calls Link.Nd Link.Nd.Host

set_option autoImplicit false

namespace LinkRequested

/-- A link's answer to a request. -/
abbrev Request := LinkMemory.owned.State → U64 → fictionet_interface_packets.AddressRequest → Result LinkMemory.owned.State

/-- fd00::1. -/
def unique : U128 := 0xfd000000000000000000000000000001#u128

/-- The row of an assigned address. -/
def assignedRow (address : U128) (anycast : Bool) : nd.Own :=
  { nd.NO_OWN with address, anycast, state := .Assigned }

/-- `s` with that row alone. -/
def holding (s : LinkMemory.owned.State) (address : U128) (anycast : Bool) : LinkMemory.owned.State :=
  { s with nd := { s.nd with own := s.nd.own.set 0#usize (assignedRow address anycast), own_len := 1#usize } }

theorem holding_addresses (s : LinkMemory.owned.State) (address : U128) (anycast : Bool) :
    ownAddresses (holding s address anycast) = [⟨ip6Of address, anycast, .assigned false, none, none⟩] := by
  have long : 0 < s.nd.own.val.length := by have := s.nd.own.property; simp_all
  have first : (s.nd.own.val.set 0 (assignedRow address anycast)).take 1 = [assignedRow address anycast] := by
    cases held : s.nd.own.val with
    | nil => rw [held] at long; exact absurd long (by decide)
    | cons _ _ => simp
  have rows : ownRows (holding s address anycast) = [assignedRow address anycast] := by
    simpa [ownRows, holding] using first
  rw [ownAddresses, rows]
  simp [ownOf, assignedRow]

private theorem ip6Of_toList (address : U128) : (ip6Of address).toList = linkBytes16 address := by
  have long : (linkBytes16 address).length = 16 := by simp [linkBytes16, Wire.beBytes]
  apply List.ext_getElem
  · simp [long]
  · intro k _ _
    simp [ip6Of, List.getD_eq_getElem?_getD, long]

private theorem ip6_unique {found : Ip6} {address : U128} (is : found.toList = linkBytes16 address) :
    found = ip6Of address :=
  Vector.toList_inj.mp (is.trans (ip6Of_toList address).symm)

/-- What the rule says of a new link that is asked for `address`. -/
theorem on_new_link {request : Request} (rule : RequestRule request) (address : U128) (anycast : Bool) :
    ∃ s s', LinkLayerAcceptance.Started s ∧ request s 0#u64 (.Install address anycast none none) = ok s' ∧
      ∃ reports, AddressRequestAllowed 1 0 [] (.install (linkBytes16 address) anycast none none) (ownAddresses s') reports ∧
        reportsOwed s' = reports := by
  obtain ⟨s, made, start⟩ := LinkLayerAcceptance.started
  obtain ⟨s', ran, ⟨carried, _⟩⟩ := rule s 0#u64 (.Install address anycast none none) (.new made)
  have rows : ownRows s = [] := by simp [ownRows, start.own_len]
  have none_ : ownAddresses s = [] := by simp [ownAddresses, rows]
  have carries : Carries s (.Install address anycast none none) := by
    refine ⟨by rw [start.device_mtu]; simp [minLinkMtu, MTU], rfl, rfl, ?_⟩
    have := s.nd.own.property
    rw [rows]
    simp_all
  obtain ⟨reports, allowed, told⟩ := carried carries
  have transmits : transmitsOf s = 1 := by
    simp [transmitsOf, start.medium, start.dad_transmits, nd.DUP_ADDR_DETECT_TRANSMITS]
  have owed : reportsOwed s = [] := by simp [reportsOwed, start.owed_up_len]
  have room : s.owed_up_len.val < s.upward_notices.val := by
    rw [start.owed_up_len, start.upward_notices]
    simp [memory.Config.DEFAULT, OWED_UP]
  rw [transmits, none_] at allowed
  rw [ite_eq_left room, owed, List.nil_append] at told
  exact ⟨s, s', start, ran, reports, allowed, told⟩

/-- An address that a host can have: its row, and what IP is told. -/
theorem taken {address : U128} {anycast : Bool} {own : List OwnAddress} {reports : List StackBoundary.AddressReport}
    (allowed : AddressRequestAllowed 1 0 [] (.install (linkBytes16 address) anycast none none) own reports)
    (usable : isUnspecified (ip6Of address) = false ∧ isLoopback (ip6Of address) = false ∧
      isMulticast (ip6Of address) = false) :
    if NeedsDad 1 anycast then own = [⟨ip6Of address, anycast, .tentative ⟨0, 0⟩, none, none⟩] ∧ reports = []
    else own = [⟨ip6Of address, anycast, .assigned false, none, none⟩] ∧ reports = [.assigned (linkBytes16 address)] := by
  rcases allowed with ⟨found, is, _, _, _, done⟩ | ⟨no, _⟩
  · obtain rfl := ip6_unique is
    simpa [without, Host.lifetimeOf, expiration] using done
  · exact absurd ⟨ip6Of address, ip6Of_toList address, usable⟩ no

def deaf : Request := fun s _ _ => ok s

theorem deaf_refuted : ¬ RequestRule deaf := by
  intro rule
  obtain ⟨s, _, start, ran, _, allowed, _⟩ := on_new_link rule unique false
  obtain rfl := Result.ok_injective ran
  have rows := (taken allowed (by decide)).1
  simp [ownAddresses, ownRows, start.own_len] at rows

def untested : Request := fun s _ asked =>
  match asked with
  | .Install address anycast _ _ => ok (holding s address anycast)
  | .Withdraw _ => ok s

theorem untested_refuted : ¬ RequestRule untested := by
  intro rule
  obtain ⟨s, _, _, ran, _, allowed, _⟩ := on_new_link rule unique false
  obtain rfl := Result.ok_injective ran
  have rows := (taken allowed (by decide)).1
  rw [holding_addresses] at rows
  simp at rows

/-- `untested` takes every address, ::1 too. -/
theorem takesLoopback_refuted : ¬ RequestRule untested := by
  intro rule
  obtain ⟨s, _, _, ran, _, allowed, _⟩ := on_new_link rule 1#u128 true
  obtain rfl := Result.ok_injective ran
  rw [holding_addresses] at allowed
  rcases allowed with ⟨found, is, _, not_, _⟩ | ⟨_, rows, _⟩
  · obtain rfl := ip6_unique is
    exact absurd not_ (by decide)
  · exact absurd rows (by simp)

/-- `untested` tells IP nothing. -/
theorem silent_refuted : ¬ RequestRule untested := by
  intro rule
  obtain ⟨s, _, start, ran, _, allowed, told⟩ := on_new_link rule unique true
  obtain rfl := Result.ok_injective ran
  have reports := (taken allowed (by decide)).2
  rw [reports] at told
  simp [reportsOwed, holding, start.owed_up_len] at told

end LinkRequested

#print axioms LinkRequested.deaf_refuted
#print axioms LinkRequested.untested_refuted
#print axioms LinkRequested.takesLoopback_refuted
#print axioms LinkRequested.silent_refuted
