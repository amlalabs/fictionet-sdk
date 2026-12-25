import LayerLinkAcceptance.ReachedCalled
import LinkLayer.Top.Install
import RfcFormLinkCalls.Requested

/-! # The link that ships installs and withdraws IPv6 addresses by RFC 4862 -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReady

set_option autoImplicit false

namespace Link.Calls

open Link.Nd Link.Nd.Host

private theorem ip6_eq (a : U128) : Link.Calls.ip6Of a = LinkLayerState.ip6Of a := by
  apply Vector.ext
  intro i low
  simp only [Link.Calls.ip6Of, LinkLayerState.ip6Of, ip6At, Vector.getElem_ofFn, Nat.zero_add]
  rfl

private theorem octets (a : U128) : (Link.Calls.ip6Of a).toList = linkBytes16 a := by
  rw [ip6_eq]; exact ip6Of_toList a

private theorem same_address (a : U128) {b : Ip6} (same : b.toList = linkBytes16 a) : b = Link.Calls.ip6Of a := by
  rw [← octets] at same
  exact Vector.toList_inj.mp same

private theorem own_address {row : nd.Own} {own : OwnAddress} (is : ownOf row = some own) :
    own.address = Link.Calls.ip6Of row.address := by
  unfold ownOf at is
  cases state : row.state <;> rw [state] at is <;> cases is <;> rfl

/-- The addresses without `address` are those of the rows without it. -/
private theorem own_without (address : U128) (rows : List nd.Own) :
    (rows.filter fun row => row.address != address).filterMap ownOf =
      without (rows.filterMap ownOf) (Link.Calls.ip6Of address) := by
  unfold without
  rw [List.filterMap_filter, List.filter_filterMap]
  refine List.filterMap_congr fun row _ => ?_
  cases is : ownOf row with
  | none => by_cases same : row.address = address <;> simp [same]
  | some own =>
    have named := own_address is
    by_cases same : row.address = address
    · simp [same, named, Option.filter]
    · have other : Link.Calls.ip6Of row.address ≠ Link.Calls.ip6Of address := fun eq =>
        same (ip6Of_inj (by rw [← ip6_eq, ← ip6_eq, eq]))
      simp [same, named, other, Option.filter]

/-- A report in the queue, as the RFC side reads it. -/
private def reportOf : OwedUp → Option StackBoundary.AddressReport
  | .Address report => some (linkAddressReportOf report)
  | _ => none

private theorem reports_eq (s : LinkOfArrays) : reportsOwed s = (toldUp s).filterMap reportOf := by
  have size : s.owed_up.val.length = 32 := s.owed_up.property
  unfold reportsOwed toldUp ringElems
  rw [List.filterMap_map, size]
  refine List.filterMap_congr fun k _ => ?_
  have inside : (s.owed_up_start.val + k) % 32 < s.owed_up.val.length := by rw [size]; exact Nat.mod_lt _ (by decide)
  simp only [Function.comp_apply]
  rw [LinkStationSend.getD_eq _ _ _ inside, List.getElem?_eq_getElem inside]
  cases s.owed_up.val[(s.owed_up_start.val + k) % 32] <;> rfl

private theorem reports_told {s s' : LinkOfArrays} {more : List OwedUp} (told : toldUp s' = tells s more) :
    reportsOwed s' = if s.owed_up_len.val < s.upward_notices.val then reportsOwed s ++ more.filterMap reportOf
      else reportsOwed s := by
  rw [reports_eq, reports_eq, told, tells]
  split
  · exact List.filterMap_append
  · rfl

/-- An address an interface can have, in the words of RFC 4291. -/
private theorem usable_iff (address : U128) :
    (∃ addr : Ip6, addr.toList = linkBytes16 address ∧ isUnspecified addr = false ∧ isLoopback addr = false ∧
      isMulticast addr = false) ↔ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff := by
  have zero : address = 0#u128 ↔ address.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  have one : address = 1#u128 ↔ address.val = 1 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  constructor
  · rintro ⟨addr, same, unspecified, loopback, multicast⟩
    obtain rfl := same_address address same
    rw [ip6_eq, isUnspecified_ip6Of, decide_eq_false_iff_not, zero] at unspecified
    rw [ip6_eq, isLoopback_ip6Of, decide_eq_false_iff_not, one] at loopback
    rw [ip6_eq, isMulticast_ip6Of, decide_eq_false_iff_not] at multicast
    exact ⟨by omega, multicast⟩
  · rintro ⟨above, unicast⟩
    refine ⟨Link.Calls.ip6Of address, octets address, ?_, ?_, ?_⟩
    · rw [ip6_eq, isUnspecified_ip6Of, decide_eq_false_iff_not, zero]; omega
    · rw [ip6_eq, isLoopback_ip6Of, decide_eq_false_iff_not, one]; omega
    · rw [ip6_eq, isMulticast_ip6Of, decide_eq_false_iff_not]; exact unicast

private theorem filter_eq (address : U128) (rows : List nd.Own) :
    rows.filter (fun row => decide (row.address ≠ address)) = rows.filter fun row => row.address != address :=
  List.filter_congr fun row _ => by by_cases same : row.address = address <;> simp [same]

private theorem withdrawn {s s' : LinkOfArrays} {t : U64} {address : U128} (left : Withdrawn s address s') :
    Requested s t (.Withdraw address) s' := by
  refine ⟨fun _ => ⟨[], .inl ⟨Link.Calls.ip6Of address, octets address, ?_, rfl⟩,
    reports_told ((told_of left.up).trans (tells_nil s).symm)⟩, fun no => absurd trivial no⟩
  unfold ownAddresses ownRows
  rw [left.rows, own_without]

private theorem installed {s s' : LinkOfArrays} {t : U64} {address : U128} {anycast : Bool}
    (transmits : s.nd.dad_transmits = 1#u8) (left : Installed s address anycast s') :
    Requested s t (.Install address anycast none none) s' := by
  have places : s.nd.own.val.length = 4 := s.nd.own.property
  have least : minLinkMtu = 1280 := rfl
  have carries : Carries s (.Install address anycast none none) ↔ 1280 ≤ s.device_mtu.val ∧
      ((s.nd.own.val.take s.nd.own_len.val).filter fun row => row.address != address).length < 4 := by
    simp only [Carries, ownRows]
    rw [filter_eq, places, least]
    simp
  constructor
  · intro carried
    obtain ⟨mtu, room⟩ := carries.mp carried
    rcases left.rows with ⟨⟨_, above, unicast⟩, _, row, new, rows⟩ | ⟨refused, rows⟩
    · obtain ⟨addr, same, valid⟩ := (usable_iff address).mpr ⟨above, unicast⟩
      obtain rfl := same_address address same
      have told := (left.told.resolve_right fun no => no.1.elim (fun h => h ⟨mtu, above, unicast⟩) (by omega)).2.2
      have own : ownAddresses s' = without (ownAddresses s) (Link.Calls.ip6Of address) ++ (ownOf row).toList := by
        unfold ownAddresses ownRows
        rw [rows, List.filterMap_append, own_without]
        cases is : ownOf row <;> simp [is]
      refine ⟨(newReport s.medium address anycast).filterMap reportOf, .inl ⟨_, same, valid.1, valid.2.1, valid.2.2, ?_⟩,
        reports_told told⟩
      obtain ⟨named, cast, state⟩ := new
      rw [own]
      unfold transmitsOf NeedsDad newReport ownOf
      rw [named, cast, transmits]
      cases medium : s.medium <;> cases anycast <;> simp only [medium] at state ⊢
      case Ethernet.false => rw [state.1]; simp [state.2, expiration, Host.lifetimeOf]
      all_goals rw [state]; simp [expiration, Host.lifetimeOf, reportOf, linkAddressReportOf]
    · have refused : ¬ (1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) :=
        refused.elim (fun no both => no ⟨mtu, both⟩) (by omega)
      have told := (left.told.resolve_left fun yes => refused yes.1.2).2
      refine ⟨[], .inr ⟨fun usable => refused ((usable_iff address).mp usable), ?_, rfl⟩,
        reports_told (told.trans (tells_nil s).symm)⟩
      unfold ownAddresses ownRows; rw [rows]
  · intro ignored
    have refused : ¬ (1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∨
        4 ≤ ((s.nd.own.val.take s.nd.own_len.val).filter fun row => row.address != address).length := by
      rw [carries] at ignored
      by_cases mtu : 1280 ≤ s.device_mtu.val
      · exact .inr (by by_contra room; exact ignored ⟨mtu, by omega⟩)
      · exact .inl fun yes => mtu yes.1
    have not_ : ∀ {p : Prop}, ¬ ((1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∧
        ((s.nd.own.val.take s.nd.own_len.val).filter fun row => row.address != address).length < 4 ∧ p) := fun yes =>
      refused.elim (fun no => no yes.1) (by have := yes.2.1; omega)
    have rows := (left.rows.resolve_left not_).2
    have told := (left.told.resolve_left not_).2
    exact ⟨by unfold ownAddresses ownRows; rw [rows], by rw [reports_eq, reports_eq, told]⟩

/-- **What a request for an IPv6 address does**, in every state public calls lead to and at every time. -/
theorem request_meets_rfc (s : LinkOfArrays) (t : U64) (asked : fictionet_interface_packets.AddressRequest)
    (reached : Reached s) :
    ∃ s', discovery.Link.request ArraysMemory s t asked = ok s' ∧ Requested s t asked s' := by
  obtain ⟨s', ran, left⟩ := reached.called.choose_spec.requested t asked
  refine ⟨s', ran, ?_⟩
  cases asked with
  | Withdraw address => exact withdrawn left
  | Install address anycast preferred valid =>
    cases preferred <;> cases valid
    case none.none => exact installed reached.called.choose_spec.ready.1.dad_transmits left
    all_goals
      obtain rfl : s' = s := left
      exact ⟨fun carried => by simp [Carries] at carried, fun _ => ⟨rfl, rfl⟩⟩

example : RequestRule (discovery.Link.request ArraysMemory) := request_meets_rfc

end Link.Calls
