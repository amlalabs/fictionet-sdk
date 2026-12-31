import IpLayer.Top.Given.Lists
import IpLayer.Top.Given.Split
import IpLayer.Top.HostAddresses
import StackProofs.Acceptance.WholeStack
import StackProofs.Effect.GivenReads
import StackProofs.Effect.Iface.Asked

/-! # The addresses a program gives, as IP holds them and as the text reads them

`IpGiven.fours` and `IpGiven.sixes` are the addresses of a list given, by family, as IP holds them;
`askedOf` is the text's reading of the same list. An address of the list that no host may hold by IP's
rule (`NotForHosts4`, `NotForHosts6`) is one the text's `NotForHosts` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackAccept

/-- The IPv4 addresses of a list given, as the text reads them. -/
theorem fours_asked (asked : List fictionet_core.addresses.Cidr) :
    (IpGiven.fours asked).map (fun c => (c.address.val, c.«prefix».val)) = askedOf asked false := by
  induction asked with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨address, len⟩ := c
    cases address <;> simpa [IpGiven.fours, askedOf, isV6, valueOf] using ih

theorem sixes_asked (asked : List fictionet_core.addresses.Cidr) :
    (IpGiven.sixes asked).map (fun c => (c.address.val, c.«prefix».val)) = askedOf asked true := by
  induction asked with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨address, len⟩ := c
    cases address <;> simpa [IpGiven.sixes, askedOf, isV6, valueOf] using ih

/-- What `split` gives holds the list's addresses, by family. -/
theorem split_takes {a : given.GivenAddrs} {v4 n4 v6 n6}
    (split : given.GivenAddrs.split a = ok (v4, n4, v6, n6)) :
    v4.val.take n4.val = IpGiven.fours a.list ∧ v6.val.take n6.val = IpGiven.sixes a.list := by
  obtain ⟨_, _, _, _, ran, four, -, -, six, -⟩ := IpGiven.given_addrs_split_spec a
  cases Library.ok_inj (ran.symm.trans split)
  exact ⟨four, six⟩

/-- The addresses an interface is asked for are those of the list it reads back, by family. -/
theorem heldBy_asked {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory} (on : ifaceOn! lm im) :
    ∃ cidrs, iface.InterfaceOf.ip_addrs lm.mem im.mem on = ok cidrs ∧ ∀ v6, heldBy on.cx.asked v6 = askedOf cidrs.val v6 := by
  obtain ⟨cidrs, read, given_⟩ := StackEffect.interface_ip_addrs_reads on
  obtain ⟨four, six⟩ := split_takes on.cx.asked_split
  refine ⟨cidrs, read, fun v6 => ?_⟩
  rw [given_]
  cases v6
  · exact (congrArg (List.map _) four).trans (fours_asked _)
  · exact (congrArg (List.map _) six).trans (sixes_asked _)

/-- The list `GivenAddrs::of` keeps is the one given. -/
theorem given_list {cidrs : Slice fictionet_core.addresses.Cidr} {addrs : given.GivenAddrs}
    (listed : given.GivenAddrs.of cidrs = ok (some addrs)) : addrs.list = cidrs.val := by
  rcases Nat.lt_or_ge 8 cidrs.length with long | short
  · rw [(IpGiven.given_addrs_of_spec cidrs).1 long] at listed
    cases Library.ok_inj listed
  · obtain ⟨a, listed', _, same⟩ := (IpGiven.given_addrs_of_spec cidrs).2 short
    cases Library.ok_inj (listed'.symm.trans listed)
    exact same

/-- Every address asked for is of one family. -/
theorem askedOf_lengths (asked : List fictionet_core.addresses.Cidr) :
    (askedOf asked true).length + (askedOf asked false).length = asked.length := by
  simp only [askedOf, List.length_map]
  induction asked with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.filter_cons]
    cases isV6 c.address <;> simp at ih ⊢ <;> omega

/-- The counts `split` gives are the numbers of addresses asked for, by family. -/
theorem split_lengths {a : given.GivenAddrs} {v4 n4 v6 n6}
    (split : given.GivenAddrs.split a = ok (v4, n4, v6, n6)) :
    (askedOf a.list false).length = min n4.val 8 ∧ (askedOf a.list true).length = min n6.val 8 := by
  obtain ⟨four, six⟩ := split_takes split
  have size4 : v4.val.length = 8 := v4.property
  have size6 : v6.val.length = 8 := v6.property
  rw [← fours_asked, ← sixes_asked, List.length_map, List.length_map, ← four, ← six, List.length_take,
    List.length_take, size4, size6]
  exact ⟨rfl, rfl⟩

/-- An IPv4 address IP holds of a list is an IPv4 address of the list. -/
theorem fours_mem {asked : List fictionet_core.addresses.Cidr} {c : Cidr4} (inside : c ∈ IpGiven.fours asked) :
    ∃ o len, (⟨.V4 o, len⟩ : fictionet_core.addresses.Cidr) ∈ asked ∧ c = ⟨core.num.U32.from_be_bytes o, len⟩ := by
  obtain ⟨given, held, made⟩ := List.mem_filterMap.mp inside
  obtain ⟨address, len⟩ := given
  cases address with
  | V4 o =>
    have same : some (⟨core.num.U32.from_be_bytes o, len⟩ : Cidr4) = some c := made
    exact ⟨o, len, held, (Option.some.inj same).symm⟩
  | V6 o =>
    have same : (none : Option Cidr4) = some c := made
    cases same

theorem sixes_mem {asked : List fictionet_core.addresses.Cidr} {c : Cidr6} (inside : c ∈ IpGiven.sixes asked) :
    ∃ o len, (⟨.V6 o, len⟩ : fictionet_core.addresses.Cidr) ∈ asked ∧ c = ⟨core.num.U128.from_be_bytes o, len⟩ := by
  obtain ⟨given, held, made⟩ := List.mem_filterMap.mp inside
  obtain ⟨address, len⟩ := given
  cases address with
  | V4 o =>
    have same : (none : Option Cidr6) = some c := made
    cases same
  | V6 o =>
    have same : some (⟨core.num.U128.from_be_bytes o, len⟩ : Cidr6) = some c := made
    exact ⟨o, len, held, (Option.some.inj same).symm⟩

/-- A network of IP's list whose broadcast address is `a` is one of the list given. -/
private theorem broadcast_of4 {asked : List fictionet_core.addresses.Cidr} {c : Cidr4} {a : Nat}
    (inside : c ∈ IpGiven.fours asked) (directed : IpLayerTop.BroadcastOf4 c a) :
    ∃ other ∈ asked, BroadcastOf other a := by
  obtain ⟨o, len, held, rfl⟩ := fours_mem inside
  exact ⟨_, held, And.intro rfl (And.intro directed.1 directed.2)⟩

/-- An IPv4 address of the list that IP says no host may hold is one the text names. -/
theorem notForHosts_of4 {asked : List fictionet_core.addresses.Cidr} {c : Cidr4} (inside : c ∈ IpGiven.fours asked)
    (no : IpLayerTop.NotForHosts4 (IpGiven.fours asked) c) : ∃ given ∈ asked, NotForHosts asked given := by
  obtain ⟨o, len, held, rfl⟩ := fours_mem inside
  refine ⟨_, held, ?_⟩
  rcases no with long | zero | loop | group | limited | linkLocal | ⟨other, there, directed⟩
  · exact Or.inl long
  · exact Or.inr (Or.inl zero)
  · exact Or.inr (Or.inr (Or.inl loop))
  · exact Or.inr (Or.inr (Or.inr (Or.inl group)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro rfl (And.intro limited.1 limited.2))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl linkLocal)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broadcast_of4 there directed))))))

/-- An IPv6 address of the list that IP says no host may hold is one the text names. -/
theorem notForHosts_of6 {asked : List fictionet_core.addresses.Cidr} {c : Cidr6} (inside : c ∈ IpGiven.sixes asked)
    (no : IpLayerTop.NotForHosts6 c) : ∃ given ∈ asked, NotForHosts asked given := by
  obtain ⟨o, len, held, rfl⟩ := sixes_mem inside
  refine ⟨_, held, ?_⟩
  rcases no with long | low | group
  · exact Or.inl long
  · exact Or.inr (Or.inl low)
  · exact Or.inr (Or.inr group)

end StackAccept
