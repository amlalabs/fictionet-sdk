import LinkLayer.Lemmas.Arp.Words
import LinkLayer.Lemmas.Progress.OwnTold
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.Form.Ethernet.Recover
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.TellsNone

/-! # What the link's fields say of the state of its rules

`EthernetReads` reads, off the fields of an Ethernet link, the state its rules reached: the addresses and
the broadcasts, the hardware address, the answers owed, and the questions asked. `BareIpReads` is the same
for a link on bare IP, whose relation keeps nothing of a hardware address or of broadcasts.

Three things do not read back exactly:

* The rules hold the link's IPv4 addresses, each once, in any order.
* A row that waits for a hardware address is a question of the rules once its request went out, not
  before. The rules keep a question until a packet of that sender comes or its address becomes a
  broadcast, so one can also outlive its row.
* The link drops an advertisement for an anycast address once it is late (RFC 4861 section 7.2.7), and
  the rules then still owe it. Such a history can no longer be completed in time. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The frames of its own that the link has still to send. -/
def owedFrames (s : lm.State) : List Owed := ringElems s.owed.val s.owed_start.val s.owed_len.val 8

/-- A link whose queue is empty has no frame of its own to send. -/
theorem owedFrames_nil {s : lm.State} (empty : s.owed_len.val = 0) : owedFrames s = [] := by
  simp [owedFrames, ringElems, empty]

/-- The IPv6 addresses the link was given, those found a duplicate included. -/
def givenOwn (s : lm.State) : List nd.Own := s.nd.own.val.take s.nd.own_len.val

/-- The state `cs` of the rules, read off an Ethernet link. -/
structure EthernetReads (s : lm.State) (cs : LinkConfigState) : Prop where
  addrs4 : cs.state.addrs4.Perm ((s.addresses.val.take s.addresses_len.val).map fun a => (0x0800, bytes4 a))
  addrs4_once : (s.addresses.val.take s.addresses_len.val).Nodup
  broadcasts : cs.broadcasts = readArpBroadcasts s
  hw : cs.address.hw = s.address.val.map _root_.Link.ofWire
  mac : cs.address.mac = macOf s.address
  replies : cs.state.arp.owed = [] ↔ owedArps (owedFrames s) = []
  advertisements : cs.state.nd.owedNa = [] → owedNds (owedFrames s) = []
  reports : s.owed_up_len.val = 0 → cs.state.nd.owedUp = []
  untimed : ∀ o ∈ cs.state.nd.own, o.validUntil = none
  own6 : ∀ a : U128, ip6Of a ∈ cs.state.nd.own.map (·.address) ↔
    ∃ o ∈ givenOwn s, o.address = a ∧ o.state ≠ .Duplicate
  assigned6 : ∀ a : U128, cs.state.nd.assigned (ip6Of a) = true ↔ ∃ o ∈ givenOwn s, o.address = a ∧ o.state = .Assigned
  unicast_of_no_anycast : (∀ entry ∈ cs.state.nd.own, entry.anycast = false) →
    ∀ o ∈ givenOwn s, o.state ≠ .Duplicate → o.anycast = false
  told6 : ∀ a : U128, .report (.assigned (bytes16 a)) ∈ cs.state.nd.owedUp ↔ LinkLayerTop.AssignedOwed s a
  duplicate6 : ∀ a : U128, ip6Of a ∈ cs.state.dups.map Prod.fst ↔
    ∃ o ∈ givenOwn s, o.address = a ∧ o.state = .Duplicate
  asked4 : ∀ n ∈ s.neighbours.val, LinkLearn.Waiting n → 0 < n.sent.val →
    ∃ at_, (bytes4 n.address, at_) ∈ cs.state.arp.unanswered
  asked6 : ∀ a : U128, a ≠ 0#u128 →
    ((∃ e, cs.state.nd.cache (ip6Of a) = some e ∧ e.reach = .incomplete) ↔
      ∃ n ∈ s.nd.cache.val, n.address = a ∧ n.failed = false ∧ n.entry.reach = .Incomplete)

/-- The fields say the same of the rules with any receive limit. -/
theorem EthernetReads.of_limited {s : lm.State} {cs : LinkConfigState} {limit : Usize} {now : U64}
    (reads : EthernetReads { LinkLayerTop.limited limit s with now } cs) : EthernetReads { s with now } cs := by
  rw [LinkLayerTop.limited] at reads
  cases reads
  constructor <;> assumption

/-- A link whose queue is empty owes no ARP reply. -/
theorem EthernetReads.replies_nil {s : lm.State} {cs : LinkConfigState} (reads : EthernetReads s cs)
    (empty : s.owed_len.val = 0) : cs.state.arp.owed = [] :=
  reads.replies.mpr (congrArg owedArps (owedFrames_nil empty))

/-- The state `cs` of the rules, read off a link on bare IP. -/
structure BareIpReads (s : lm.State) (cs : LinkConfigState) : Prop where
  addrs4 : cs.state.addrs4.Perm ((s.addresses.val.take s.addresses_len.val).map fun a => (0x0800, bytes4 a))
  addrs4_once : (s.addresses.val.take s.addresses_len.val).Nodup
  broadcasts : cs.broadcasts = readArpBroadcasts s
  replies : cs.state.arp.owed = []
  advertisements : cs.state.nd.owedNa = []
  nothing_owed : owedFrames s = []
  untimed : ∀ o ∈ cs.state.nd.own, o.validUntil = none
  own6 : cs.state.nd.own.map (·.address) = (givenOwn s).map fun o => ip6Of o.address
  all_assigned6 : ∀ own ∈ cs.state.nd.own, cs.state.nd.assigned own.address = true
  no_duplicate6 : cs.state.dups = []
  no_question6 : ∀ a, cs.state.nd.cache a = none

variable {c c₀ : _root_.Link.Calls.Config} {s : lm.State} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}
  {cs : LinkConfigState}

private theorem forall₂_nil_iff {α β : Type} {R : α → β → Prop} {a : List α} {b : List β}
    (rel : List.Forall₂ R a b) : b = [] ↔ a = [] := by
  cases rel <;> simp

/-- Each address of the rules is that of a row that is no duplicate, and is assigned only when the row is. -/
private theorem own_row (inv : StateInv c s cs.state) {entry : _root_.Link.Nd.Host.OwnAddress}
    (member : entry ∈ cs.state.nd.own) : ∃ o ∈ givenOwn s, entry.address = ip6Of o.address ∧ o.state ≠ .Duplicate ∧
      entry.validUntil = none ∧ ∀ d, entry.status = .assigned d → o.state = .Assigned := by
  rw [inv.own_eq] at member
  obtain ⟨o, given, read⟩ := List.mem_filterMap.mp member
  refine ⟨o, given, ?_⟩
  cases state : o.state <;> rw [state] at read <;> cases read <;> simp

/-- The rules have the address of each row that is no duplicate, and have it assigned when the row is. -/
private theorem row_own (inv : StateInv c s cs.state) {o : nd.Own} (given : o ∈ givenOwn s) (live : o.state ≠ .Duplicate) :
    ∃ entry ∈ cs.state.nd.own, entry.address = ip6Of o.address ∧ entry.anycast = o.anycast ∧
      (o.state = .Assigned → entry.status = .assigned false) := by
  rw [inv.own_eq]
  cases state : o.state with
  | Duplicate => exact absurd state live
  | Tentative =>
    exact ⟨⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩,
      List.mem_filterMap.mpr ⟨o, given, by rw [state]⟩, rfl, rfl, nofun⟩
  | Assigned =>
    exact ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩,
      List.mem_filterMap.mpr ⟨o, given, by rw [state]⟩, rfl, rfl, fun _ => rfl⟩

/-- An address is assigned in the rules when its row is. -/
private theorem assigned_reads (inv : StateInv c s cs.state) (a : U128) :
    cs.state.nd.assigned (ip6Of a) = true ↔ ∃ o ∈ givenOwn s, o.address = a ∧ o.state = .Assigned := by
  rw [LinkLayerProgress.assigned_iff]
  constructor
  · rintro ⟨entry, member, named, d, status⟩
    obtain ⟨o, given, same, -, -, assigned⟩ := own_row inv member
    exact ⟨o, given, ip6Of_inj (same.symm.trans named), assigned d status⟩
  · rintro ⟨o, given, rfl, state⟩
    obtain ⟨entry, member, named, -, assigned⟩ := row_own inv given (by simp [state])
    exact ⟨entry, member, named, false, assigned state⟩

/-- The rules owe IP the report that an address is assigned when it waits in Link's queue. -/
private theorem told_reads (inv : StateInv c s cs.state) (a : U128) :
    .report (.assigned (bytes16 a)) ∈ cs.state.nd.owedUp ↔ LinkLayerTop.AssignedOwed s a := by
  rw [inv.owed_up_eq, List.mem_map]
  constructor
  · rintro ⟨item, here, read⟩
    cases item with
    | Address report =>
      cases report with
      | Assigned b => exact bytes16_inj (StackBoundary.AddressReport.assigned.inj (_root_.Link.Calls.Up.report.inj read)) ▸ here
      | _ => cases read
    | _ => cases read
  · exact fun here => ⟨_, here, rfl⟩

theorem reads_of_stateInv (inv : StateInv c s cs.state)
    (hw : c.station.st.hw = cs.address.hw) (mac : c.station.recog.station = cs.address.mac)
    (directed : c.station.ipv4Broadcasts = cs.broadcasts) : EthernetReads s cs where
  addrs4 := inv.addrs4_perm
  addrs4_once := inv.addrs4_nodup
  broadcasts := directed.symm.trans inv.station_broadcasts
  hw := by rw [← hw]; exact inv.station_hw
  mac := by rw [← mac]; exact inv.station_mac
  replies := forall₂_nil_iff inv.owed_arp_rel
  advertisements none_ := by
    obtain ⟨dropped, live, perm, _, rows⟩ := inv.owed_nd_rel
    rw [none_] at perm
    exact (forall₂_nil_iff rows).mp (List.append_eq_nil_iff.mp perm.symm.eq_nil).2
  reports empty := by rw [inv.owed_up_eq, empty]; rfl
  untimed _ member := (own_row inv member).choose_spec.2.2.2.1
  own6 a := by
    constructor
    · intro found
      obtain ⟨entry, member, named⟩ := List.mem_map.mp found
      obtain ⟨o, given, same, live, -⟩ := own_row inv member
      exact ⟨o, given, ip6Of_inj (same.symm.trans named), live⟩
    · rintro ⟨o, given, rfl, live⟩
      obtain ⟨entry, member, named, -⟩ := row_own inv given live
      exact List.mem_map.mpr ⟨entry, member, named⟩
  assigned6 := assigned_reads inv
  unicast_of_no_anycast noAny o given live := by
    obtain ⟨entry, member, -, anycast, -⟩ := row_own inv given live
    exact anycast.symm.trans (noAny entry member)
  told6 := told_reads inv
  duplicate6 a := by
    constructor
    · intro found
      obtain ⟨⟨b, d⟩, member, named⟩ := List.mem_map.mp found
      cases named
      obtain ⟨o, given, state, same⟩ := (inv.dups_mem _).mp ⟨d, member⟩
      exact ⟨o, given, ip6Of_inj same, state⟩
    · rintro ⟨o, given, rfl, state⟩
      obtain ⟨d, member⟩ := (inv.dups_mem _).mpr ⟨o, given, state, rfl⟩
      exact List.mem_map.mpr ⟨_, member, rfl⟩
  asked4 n member open_ sent := by
    obtain ⟨last, history⟩ := ((inv.nb_arp_attempts n member (LinkLearn.waiting_iff.mpr open_)).2 sent).2
    exact ⟨_, history.on_record⟩
  asked6 a nonzero := by
    rw [inv.cache_eq]
    constructor
    · rintro ⟨e, read, waiting⟩
      obtain ⟨n, found, entry⟩ := Option.bind_eq_some_iff.mp read
      have member := List.mem_of_find?_eq_some found
      have named := List.find?_some found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at named
      cases failed : n.failed with
      | true => rw [failed] at entry; cases entry
      | false =>
        rw [failed] at entry
        cases entry
        refine ⟨n, member, ip6Of_inj named.2, failed, ?_⟩
        cases reach : n.entry.reach <;> simp [readEntry, readReach, reach] at waiting ⊢
    · rintro ⟨n, member, rfl, failed, reach⟩
      cases found : s.nd.cache.val.find? (fun m => m.address != 0#u128 && decide (ip6Of m.address = ip6Of n.address)) with
      | none =>
        have := List.find?_eq_none.mp found n member
        simp [nonzero] at this
      | some m =>
        have named := List.find?_some found
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at named
        have same : m = n := by
          obtain ⟨i, inside, at_⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some found)
          obtain ⟨j, inside', at'⟩ := List.getElem_of_mem member
          by_contra differ
          have other : i ≠ j := by rintro rfl; exact differ (at_.symm.trans at')
          exact inv.cache_nodup i j (by omega) (by omega) other m n
            (List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩) (List.getElem?_eq_some_iff.mpr ⟨inside', at'⟩)
            named.1 nonzero (ip6Of_inj named.2)
        subst same
        exact ⟨readEntry m.entry, by simp [failed], by simp [readEntry, readReach, reach]⟩

/-- Ethernet with IPv6, at the caller's clock. -/
theorem LinkClockRel.reads (rel : LinkClockRel c₀ s t l h) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ EthernetReads s cs := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, body.at_target.runs, { reads_of_stateInv body.at_target.inv rfl rfl rfl with }⟩

/-- Ethernet with IPv6, at the link's own clock. -/
theorem LinkConfigRel.reads (rel : LinkConfigRel c₀ s l h) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ EthernetReads s cs :=
  (LinkClockRel.of_linkConfigRel rel).reads

/-- With no advertisement left in the link the rules owe none, in every history that can still be
completed in time. -/
theorem LinkClockRel.no_advertisement_owed (rel : LinkClockRel c₀ s t l h)
    (none_ : owedNds (owedFrames s) = []) {later : Nat} (le : t.val ≤ later)
    (open_ : (linkConfigRfc c₀).Recoverable l later) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ cs.state.nd.owedNa = [] := by
  obtain ⟨cs, body⟩ := rel
  have facts := body.at_target
  refine ⟨cs, facts.runs, ?_⟩
  obtain ⟨dropped, live, perm, late, rows⟩ := facts.inv.owed_nd_rel
  have live_nil : live = [] := (forall₂_nil_iff rows).mpr none_
  have dropped_nil : dropped = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ member =>
    linkConfig_dropped_not_recoverable facts.inv facts.runs perm late member later le open_
  rw [dropped_nil, live_nil] at perm
  exact perm.eq_nil

/-- Ethernet without IPv6, at the caller's clock: it has no IPv6 address and owes no advertisement. -/
theorem DisabledV6EthClockRel.reads (rel : DisabledV6EthClockRel c₀ s t l h) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ EthernetReads s cs ∧
      cs.state.nd.owedNa = [] ∧ cs.state.nd.own = [] ∧ cs.state.dups = [] ∧ givenOwn s = [] := by
  obtain ⟨_, cs, body⟩ := rel
  have empty := body.inv.nd_empty
  have read := reads_of_stateInv (cs := { cs with state := shadowState cs.state }) body.inv.shadow rfl rfl rfl
  have len : s.nd.own_len = 0#usize := empty.own_len_zero
  exact ⟨cs, body.runs, { read with }, empty.q_owedNa_nil, empty.q_own_nil, empty.q_dups_nil,
    by simp [givenOwn, len]⟩

/-- With IPv6, the rules hold no IPv6 address but those of the link's rows. -/
theorem LinkConfigRel.own_from_rows (rel : LinkConfigRel c₀ s l h) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      ∀ own ∈ cs.state.nd.own, ∃ o ∈ givenOwn s, own.address = ip6Of o.address := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, body.runs, fun own here => have ⟨o, given, same, _⟩ := own_row body.inv here; ⟨o, given, same⟩⟩

/-- Ethernet without IPv6, at the link's own clock. -/
theorem DisabledV6EthConfigRel.reads (rel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ EthernetReads s cs ∧
      cs.state.nd.owedNa = [] ∧ cs.state.nd.own = [] ∧ cs.state.dups = [] ∧ givenOwn s = [] :=
  (DisabledV6EthClockRel.of_configRel rel).reads

/-- Bare IP. -/
theorem BareIpLogRel.reads {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ BareIpReads s cs := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  exact ⟨cs, body.runs, {
    addrs4 := inv.addrs4_perm
    addrs4_once := inv.addrs4_nodup
    broadcasts := inv.station_broadcasts
    replies := inv.arp_owed_nil
    advertisements := inv.nd_owedNa_nil
    nothing_owed := owedFrames_nil (by simp [inv.owed_len_zero])
    untimed := by rw [inv.own_eq]; exact List.forall_mem_map.mpr fun _ _ => rfl
    own6 := by rw [inv.own_eq, List.map_map]; rfl
    all_assigned6 own here := by
      refine LinkLayerProgress.assigned_iff.mpr ⟨own, here, rfl, false, ?_⟩
      rw [inv.own_eq] at here
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp here
      rfl
    no_duplicate6 := inv.dups_nil
    no_question6 := inv.nd_cache_none }⟩

end LinkLayerForm
