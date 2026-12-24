import LinkLayer.Lemmas.Arp.Words
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.Form.Ethernet.Recover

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

/-- The frames of its own that the link has still to send. -/
def owedFrames (s : ArrayLink) : List Owed := ringElems s.owed.val s.owed_start.val s.owed_len.val 8

/-- The IPv6 addresses the link was given, those found a duplicate included. -/
def givenOwn (s : ArrayLink) : List nd.Own := s.nd.own.val.take s.nd.own_len.val

/-- The state `cs` of the rules, read off an Ethernet link. -/
structure EthernetReads (s : ArrayLink) (cs : LinkConfigState) : Prop where
  addrs4 : cs.state.addrs4.Perm ((s.addresses.val.take s.addresses_len.val).map fun a => (0x0800, bytes4 a))
  addrs4_once : (s.addresses.val.take s.addresses_len.val).Nodup
  /-- A directed broadcast address ends in at least two one bits. -/
  broadcasts : ∀ a : U32, a.val % 4 = 3 →
    (bytes4 a ∈ cs.broadcasts ↔ a ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val)
  hw : cs.address.hw = s.address.val.map _root_.Link.ofWire
  mac : cs.address.mac = macOf s.address
  replies : cs.state.arp.owed = [] ↔ owedArps (owedFrames s) = []
  advertisements : cs.state.nd.owedNa = [] → owedNds (owedFrames s) = []
  own6 : ∀ a : U128, ip6Of a ∈ cs.state.nd.own.map (·.address) ↔
    ∃ o ∈ givenOwn s, o.address = a ∧ o.state ≠ .Duplicate
  duplicate6 : ∀ a : U128, ip6Of a ∈ cs.state.dups.map Prod.fst ↔
    ∃ o ∈ givenOwn s, o.address = a ∧ o.state = .Duplicate
  asked4 : ∀ n ∈ s.neighbours.val, LinkLearn.Waiting n → 0 < n.sent.val →
    ∃ at_, (bytes4 n.address, at_) ∈ cs.state.arp.unanswered
  asked6 : ∀ a : U128, a ≠ 0#u128 →
    ((∃ e, cs.state.nd.cache (ip6Of a) = some e ∧ e.reach = .incomplete) ↔
      ∃ n ∈ s.nd.cache.val, n.address = a ∧ n.failed = false ∧ n.entry.reach = .Incomplete)

/-- The state `cs` of the rules, read off a link on bare IP. -/
structure BareIpReads (s : ArrayLink) (cs : LinkConfigState) : Prop where
  addrs4 : cs.state.addrs4.Perm ((s.addresses.val.take s.addresses_len.val).map fun a => (0x0800, bytes4 a))
  addrs4_once : (s.addresses.val.take s.addresses_len.val).Nodup
  replies : cs.state.arp.owed = []
  advertisements : cs.state.nd.owedNa = []
  nothing_owed : owedFrames s = []
  own6 : cs.state.nd.own.map (·.address) = (givenOwn s).map fun o => ip6Of o.address
  no_duplicate6 : cs.state.dups = []
  no_question6 : ∀ a, cs.state.nd.cache a = none

variable {c c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}
  {cs : LinkConfigState}

private theorem low_bits (a : U32) : (a &&& 3#u32) = 3#u32 ↔ a.val % 4 = 3 := by
  have low : (a &&& 3#u32).val = a.val % 4 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.val 2
  rw [← low]
  exact ⟨fun eq => by rw [eq]; rfl, fun eq => UScalar.eq_of_val_eq (by rw [eq]; rfl)⟩

private theorem forall₂_nil_iff {α β : Type} {R : α → β → Prop} {a : List α} {b : List β}
    (rel : List.Forall₂ R a b) : b = [] ↔ a = [] := by
  cases rel <;> simp

private theorem reads_of_stateInv (inv : StateInv c s cs.state)
    (hw : c.station.st.hw = cs.address.hw) (mac : c.station.recog.station = cs.address.mac)
    (directed : c.station.ipv4Broadcasts = cs.broadcasts) : EthernetReads s cs where
  addrs4 := inv.addrs4_perm
  addrs4_once := inv.addrs4_nodup
  broadcasts a low := by rw [← directed]; exact inv.station_broadcasts a ((low_bits a).mpr low)
  hw := by rw [← hw]; exact inv.station_hw
  mac := by rw [← mac]; exact inv.station_mac
  replies := forall₂_nil_iff inv.owed_arp_rel
  advertisements none_ := by
    obtain ⟨dropped, live, perm, _, rows⟩ := inv.owed_nd_rel
    rw [none_] at perm
    exact (forall₂_nil_iff rows).mp (List.append_eq_nil_iff.mp perm.symm.eq_nil).2
  own6 a := by
    rw [inv.own_eq]
    constructor
    · intro found
      obtain ⟨entry, member, named⟩ := List.mem_map.mp found
      obtain ⟨o, given, read⟩ := List.mem_filterMap.mp member
      refine ⟨o, given, ip6Of_inj ?_, ?_⟩
      · rw [← named]; cases state : o.state <;> rw [state] at read <;> cases read <;> rfl
      · intro state; rw [state] at read; cases read
    · rintro ⟨o, given, rfl, state⟩
      cases kept : o.state with
      | Duplicate => exact absurd kept state
      | Tentative | Assigned =>
        exact List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨o, given, by rw [kept]⟩, rfl⟩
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
    obtain ⟨entry, found, _⟩ := List.mem_map.mp (List.mem_of_getLast? history.last_attempt)
    obtain ⟨held, same⟩ := List.mem_filter.mp found
    have same := (of_decide_eq_true same).1
    exact ⟨entry.2, by rw [← same]; exact held⟩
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
          have eight : s.nd.cache.val.length = 8 := s.nd.cache.property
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

/-- Ethernet without IPv6, at the link's own clock. -/
theorem DisabledV6EthConfigRel.reads (rel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ EthernetReads s cs ∧
      cs.state.nd.owedNa = [] ∧ cs.state.nd.own = [] ∧ cs.state.dups = [] ∧ givenOwn s = [] :=
  (DisabledV6EthClockRel.of_configRel rel).reads

/-- Bare IP. -/
theorem BareIpConfigRel.reads (rel : BareIpConfigRel c₀ s l h) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ BareIpReads s cs := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  exact ⟨cs, body.runs, {
    addrs4 := inv.addrs4_perm
    addrs4_once := inv.addrs4_nodup
    replies := inv.arp_owed_nil
    advertisements := inv.nd_owedNa_nil
    nothing_owed := by simp [owedFrames, inv.owed_len_zero, ringElems]
    own6 := by rw [inv.own_eq, List.map_map]; rfl
    no_duplicate6 := inv.dups_nil
    no_question6 := inv.nd_cache_none }⟩

end LinkLayerForm
