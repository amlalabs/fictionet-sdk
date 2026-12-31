import AddressOctets
import CidrFacts
import RouterAcceptance.Messages
import RouterProofs.Effect.Interface.Access
import RouterProofs.Effect.Interface.AddressScans
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Table.BroadcastPort
import RouterProofs.Effect.Table.NetworkFor
import RouterProofs.Effect.Table.SourceTowards

/-! # Port and address queries bridged to `RouterAccept.View`

Connects `interface.{at, holds, owns, has_unicast, network_of, broadcasts,
link_local, source_for}` and `table.Table.{port, broadcast_port, is_for_many,
network_for, source_towards}` to `View.{At, own, Has, Mine, Near, Broadcast,
BroadcastAnywhere, Own}`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Ways

/-! ## 1. Address octets, pure `kinds` contract, and port-address relation -/

/-- Raw 4- or 16-byte wire octets of a core address. -/
def addrOctets : fictionet_core.addresses.Address → Octets
  | .V4 a => a.val
  | .V6 a => a.val

theorem addrOctets_len (a : fictionet_core.addresses.Address) :
    (addrOctets a).length = match a with | .V4 _ => 4 | .V6 _ => 16 := by
  cases a with | V4 x => exact x.property | V6 x => exact x.property

theorem addrOctets_inj {a b : fictionet_core.addresses.Address}
    (h : addrOctets a = addrOctets b) : a = b := by
  cases a with
  | V4 x => cases b with
    | V4 y => exact congrArg fictionet_core.addresses.Address.V4 ((Array.eq_iff x y).mpr h)
    | V6 y => have hx : x.val.length = 4 := x.property; have hy : y.val.length = 16 := y.property; have hl := congrArg List.length h; dsimp only [addrOctets] at hl; omega
  | V6 x => cases b with
    | V4 y => have hx : x.val.length = 16 := x.property; have hy : y.val.length = 4 := y.property; have hl := congrArg List.length h; dsimp only [addrOctets] at hl; omega
    | V6 y => exact congrArg fictionet_core.addresses.Address.V6 ((Array.eq_iff x y).mpr h)

theorem sameAddr_iff (a b : fictionet_core.addresses.Address) :
    IpGiven.sameAddr a b = true ↔ addrOctets a = addrOctets b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases a <;> cases b <;> simp only [IpGiven.sameAddr, decide_eq_true_eq] at h
    · rw [h]
    · cases h
    · cases h
    · rw [h]
  · obtain rfl := addrOctets_inj h; cases a <;> simp only [IpGiven.sameAddr, decide_true]

/-- Semantic contract for the pure address predicates in `kinds.rs`. -/
structure KindsSpec : Prop where
  same : ∀ a b, ∃ r, kinds.same a b = ok r ∧ (r = true ↔ addrOctets a = addrOctets b)
  anycast_of : ∀ c : fictionet_core.addresses.Cidr, ∃ o, kinds.anycast_of c = ok o ∧
    ∀ b, o = some b ↔ AnycastOf (addrOctets c.address) c.length.val (addrOctets b)
  is_link_local : ∀ a, ∃ r, kinds.is_link_local a = ok r ∧ (r = true ↔ LinkLocal (addrOctets a))
  is_v4 : ∀ a, ∃ r, kinds.is_v4 a = ok r ∧ (r = true ↔ (addrOctets a).length = 4)
  cidr_contains : ∀ (c : fictionet_core.addresses.Cidr) (b : fictionet_core.addresses.Address),
    c.length.val ≤ 8 * (addrOctets c.address).length →
    ∃ r, fictionet_core.addresses.Cidr.contains c b = ok r ∧
      (r = true ↔ Covers (addrOctets c.address) c.length.val (addrOctets b))
  is_broadcast_of : ∀ (c : fictionet_core.addresses.Cidr) (b : fictionet_core.addresses.Address),
    ∃ r, kinds.is_broadcast_of c b = ok r ∧
      (r = true ↔ BroadcastOf (addrOctets c.address) c.length.val (addrOctets b))
  is_group : ∀ a, ∃ r, kinds.is_group a = ok r ∧ (r = true ↔ Group (addrOctets a))

/-- A `Cidr` entry on a router port matches a `RouterAccept` `IpCidr` with valid prefix length. -/
def CidrMatch (gc : fictionet_core.addresses.Cidr) (c : IpCidr) : Prop :=
  addrOctets gc.address = octetsOf c.address ∧ gc.length = c.length ∧
  gc.length.val ≤ 8 * (addrOctets gc.address).length

/-- Port-address correspondence between the router's port list and `v.ports`. -/
def PortsAddrsRel {D R : Type} (ports : List (interface.Port D)) (v : View R) : Prop :=
  ports.length = v.ports.length ∧
  ∀ (p : Nat), match (ports[p]?).bind (fun pt : interface.Port D => pt.used), (v.ports[p]?).join with
    | none, none => True
    | some (used : interface.Used D), some (set : PortSet) =>
        List.Forall₂ CidrMatch used.own.list set.addrs
    | _, _ => False

private theorem forall₂_cidrMatch_map {l1 : List fictionet_core.addresses.Cidr} {l2 : List IpCidr}
    (h : List.Forall₂ CidrMatch l1 l2) :
    l1.map (fun gc => addrOctets gc.address) = l2.map (octetsOf ·.address) := by
  induction h with | nil => rfl | cons hh _ ih => simp only [List.map_cons, hh.1, ih]

private theorem forall₂_cidrMatch_exists {l1 : List fictionet_core.addresses.Cidr} {l2 : List IpCidr}
    {P : Octets → Nat → Prop} (h : List.Forall₂ CidrMatch l1 l2) :
    (∃ gc ∈ l1, P (addrOctets gc.address) gc.length.val) ↔
      ∃ c ∈ l2, P (octetsOf c.address) c.length.val := by
  induction h with
  | nil => simp only [List.not_mem_nil, false_and, exists_false]
  | cons hh _ ih =>
    refine ⟨fun ⟨gc, hm, hp⟩ => ?_, fun ⟨c, hm, hp⟩ => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨_, List.mem_cons_self .., hh.1 ▸ hh.2.1 ▸ hp⟩
      · obtain ⟨c, hc, hpc⟩ := ih.mp ⟨gc, ht, hp⟩; exact ⟨c, List.mem_cons_of_mem _ hc, hpc⟩
    · rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨_, List.mem_cons_self .., hh.1.symm ▸ hh.2.1.symm ▸ hp⟩
      · obtain ⟨gc, hgc, hpg⟩ := ih.mpr ⟨c, ht, hp⟩; exact ⟨gc, List.mem_cons_of_mem _ hgc, hpg⟩

private theorem forall₂_cidrMatch_prefix_le {l1 : List fictionet_core.addresses.Cidr} {l2 : List IpCidr}
    (h : List.Forall₂ CidrMatch l1 l2) :
    ∀ gc ∈ l1, gc.length.val ≤ 8 * (addrOctets gc.address).length := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons hh _ ih =>
    intro gc hm
    rcases List.mem_cons.mp hm with rfl | ht
    · exact hh.2.2
    · exact ih gc ht

section RelLemmas

variable {D R : Type} {ports : List (interface.Port D)} {v : View R}

theorem portsAddrsRel_at_of_used (hrel : PortsAddrsRel ports v) {p : Nat} {used : interface.Used D}
    (hu : (ports[p]?).bind (·.used) = some used) :
    ∃ set, v.At p set ∧ List.Forall₂ CidrMatch used.own.list set.addrs := by
  have hp := hrel.2 p; rw [hu] at hp
  cases hv : v.ports[p]? with
  | none => simp only [hv, Option.join] at hp; exact hp.elim
  | some os => cases os with
    | none => simp only [hv, Option.join] at hp; exact hp.elim
    | some set => simp only [hv, Option.join] at hp; exact ⟨set, hv, hp⟩

theorem portsAddrsRel_used_of_at (hrel : PortsAddrsRel ports v) {p : Nat} {set : PortSet}
    (hat : v.At p set) :
    ∃ used, (ports[p]?).bind (·.used) = some used ∧ List.Forall₂ CidrMatch used.own.list set.addrs := by
  have hp := hrel.2 p
  have hj : (v.ports[p]?).join = some set := by simp only [View.At] at hat; rw [hat]; rfl
  rw [hj] at hp
  cases hu : (ports[p]?).bind (fun pt : interface.Port D => pt.used) with
  | none => rw [hu] at hp; exact hp.elim
  | some used => rw [hu] at hp; exact ⟨used, rfl, hp⟩

theorem portsAddrsRel_none_iff (hrel : PortsAddrsRel ports v) (p : Nat) :
    (ports[p]?).bind (·.used) = none ↔ ∀ set, ¬ v.At p set := by
  refine ⟨fun hn set hat => (by obtain ⟨_, hu, _⟩ := portsAddrsRel_used_of_at hrel hat; rw [hn] at hu; cases hu),
    fun hno => ?_⟩
  cases hu : (ports[p]?).bind (fun pt : interface.Port D => pt.used) with
  | none => rfl
  | some _ => obtain ⟨set, hat, _⟩ := portsAddrsRel_at_of_used hrel hu; exact (hno set hat).elim

theorem portsAddrsRel_own_of_used (hrel : PortsAddrsRel ports v) {p : Nat} {used : interface.Used D}
    (hu : (ports[p]?).bind (·.used) = some used) :
    used.own.list.map (fun gc => addrOctets gc.address) = v.own p := by
  obtain ⟨_, hat, hm⟩ := portsAddrsRel_at_of_used hrel hu; unfold View.own; rw [hat]; exact forall₂_cidrMatch_map hm

theorem portsAddrsRel_has_iff (hrel : PortsAddrsRel ports v) (p : Nat) (a : Octets) (n : Nat) :
    v.Has p a n ↔
      ∃ used, (ports[p]?).bind (·.used) = some used ∧
        ∃ gc ∈ used.own.list, addrOctets gc.address = a ∧ gc.length.val = n := by
  refine ⟨fun ⟨_, hat, c, hc, ha, hn⟩ => ?_, fun ⟨used, hu, gc, hgc, hga, hgn⟩ => ?_⟩
  · obtain ⟨used, hu, hm⟩ := portsAddrsRel_used_of_at hrel hat
    obtain ⟨gc, hgc, hga, hgn⟩ := (forall₂_cidrMatch_exists (P := fun x m => x = a ∧ m = n) hm).mpr ⟨c, hc, ha, hn⟩
    exact ⟨used, hu, gc, hgc, hga, hgn⟩
  · obtain ⟨set, hat, hm⟩ := portsAddrsRel_at_of_used hrel hu
    obtain ⟨c, hc, ha, hn⟩ := (forall₂_cidrMatch_exists (P := fun x m => x = a ∧ m = n) hm).mp ⟨gc, hgc, hga, hgn⟩
    exact ⟨set, hat, c, hc, ha, hn⟩

private theorem at_lt_length (hrel : PortsAddrsRel ports v) {p : Nat} {set : PortSet}
    (hat : v.At p set) : p < ports.length := by
  rw [hrel.1]; by_contra hge
  have hnone : v.ports[p]? = none := List.getElem?_eq_none (by omega)
  rw [View.At, hnone] at hat; cases hat

end RelLemmas

/-! ## 2. Indexed loop helpers -/

private theorem search_bool_ok (loop : Usize → Result Bool) (n : Usize) (P : Nat → Prop)
    (hdone : ∀ i : Usize, ¬ i < n → loop i = ok false)
    (hstep : ∀ i i1 : Usize, i < n → i + 1#usize = ok i1 →
      (P i.val ∧ loop i = ok true) ∨ (¬ P i.val ∧ loop i = loop i1)) :
    ∃ r, loop 0#usize = ok r ∧ (r = true ↔ ∃ q < n.val, P q) := by
  have hgen : ∀ start : Usize,
      ∃ r, loop start = ok r ∧ (r = true ↔ ∃ q, start.val ≤ q ∧ q < n.val ∧ P q) := by
    intro start; generalize hrem : n.val - start.val = k
    induction k using Nat.strong_induction_on generalizing start with
    | _ k ih =>
      subst hrem; by_cases hlt : start < n
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next start n (by scalar_tac)
        rcases hstep start nxt hlt hnxt with ⟨hp, heq⟩ | ⟨hnp, heq⟩
        · exact ⟨true, heq, ⟨fun _ => ⟨start.val, Nat.le_refl _, by scalar_tac, hp⟩, fun _ => rfl⟩⟩
        · obtain ⟨r, hr, hiff⟩ := ih _ (by scalar_tac) nxt rfl
          exact ⟨r, heq.trans hr, hiff.trans ⟨fun ⟨q, h1, h2, hp⟩ => ⟨q, (by omega), h2, hp⟩,
            fun ⟨q, h1, h2, hp⟩ => if h : q = start.val then (hnp (h ▸ hp)).elim else ⟨q, (by omega), h2, hp⟩⟩⟩
      · have : n.val ≤ start.val := by scalar_tac
        exact ⟨false, hdone start hlt, ⟨fun h => (by cases h), fun ⟨_, h1, h2, _⟩ => (by omega)⟩⟩
  obtain ⟨r, hr, hiff⟩ := hgen 0#usize
  exact ⟨r, hr, hiff.trans ⟨fun ⟨q, _, h2, hp⟩ => ⟨q, h2, hp⟩, fun ⟨q, h2, hp⟩ => ⟨q, Nat.zero_le _, h2, hp⟩⟩⟩

private theorem search_opt_ok {β : Type} (loop : Usize → Result (Option β)) (n : Usize)
    (P : Nat → β → Prop) (Q : Nat → Prop)
    (hdone : ∀ i : Usize, ¬ i < n → loop i = ok none)
    (hstep : ∀ i i1 : Usize, i < n → i + 1#usize = ok i1 →
      (∃ x, P i.val x ∧ loop i = ok (some x)) ∨ (¬ Q i.val ∧ loop i = loop i1)) :
    ∃ o, loop 0#usize = ok o ∧
      (∀ x, o = some x → ∃ q < n.val, P q x) ∧ (o = none → ∀ q < n.val, ¬ Q q) := by
  have hgen : ∀ start : Usize,
      ∃ o, loop start = ok o ∧ (∀ x, o = some x → ∃ q, start.val ≤ q ∧ q < n.val ∧ P q x) ∧
        (o = none → ∀ q, start.val ≤ q → q < n.val → ¬ Q q) := by
    intro start; generalize hrem : n.val - start.val = k
    induction k using Nat.strong_induction_on generalizing start with
    | _ k ih =>
      subst hrem; by_cases hlt : start < n
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next start n (by scalar_tac)
        rcases hstep start nxt hlt hnxt with ⟨x, hpx, heq⟩ | ⟨hnq, heq⟩
        · exact ⟨some x, heq,
            fun y hy => ⟨start.val, Nat.le_refl _, by scalar_tac, Option.some.inj hy ▸ hpx⟩,
            fun h => (by cases h)⟩
        · obtain ⟨o, ho, hs, hn⟩ := ih _ (by scalar_tac) nxt rfl
          exact ⟨o, heq.trans ho,
            fun y hy => (by obtain ⟨q, h1, h2, hp⟩ := hs y hy; exact ⟨q, (by omega), h2, hp⟩),
            fun hnone q h1 h2 => if h : q = start.val then h ▸ hnq else hn hnone q (by omega) h2⟩
      · have : n.val ≤ start.val := by scalar_tac
        exact ⟨none, hdone start hlt, fun _ h => (by cases h), fun _ _ h1 h2 => (by omega)⟩
  obtain ⟨o, ho, hs, hn⟩ := hgen 0#usize
  exact ⟨o, ho, fun x hx => (by obtain ⟨q, _, h2, hp⟩ := hs x hx; exact ⟨q, h2, hp⟩),
    fun hnone q h2 => hn hnone q (Nat.zero_le _) h2⟩

private theorem fold_index_ok {α : Type} (loop : α → Usize → Result α) (n : Usize)
    (Inv : Nat → α → Prop)
    (hdone : ∀ acc (i : Usize), ¬ i < n → loop acc i = ok acc)
    (hstep : ∀ acc (i i1 : Usize), i < n → i + 1#usize = ok i1 → i1.val = i.val + 1 → Inv i.val acc →
      ∃ acc', Inv i1.val acc' ∧ loop acc i = loop acc' i1)
    {acc0 : α} (h0 : Inv 0 acc0) :
    ∃ res, loop acc0 0#usize = ok res ∧ Inv n.val res := by
  have hgen : ∀ (start : Usize) (acc : α), start.val ≤ n.val → Inv start.val acc →
      ∃ res, loop acc start = ok res ∧ Inv n.val res := by
    intro start acc hle hinv; generalize hrem : n.val - start.val = k
    induction k using Nat.strong_induction_on generalizing start acc with
    | _ k ih =>
      subst hrem; by_cases hlt : start < n
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next start n (by scalar_tac)
        obtain ⟨acc', hinv', heq⟩ := hstep acc start nxt hlt hnxt hnxtv hinv
        obtain ⟨res, hres, hpost⟩ := ih _ (by scalar_tac) nxt acc' (by scalar_tac) hinv' rfl
        exact ⟨res, heq.trans hres, hpost⟩
      · have hge : n.val ≤ start.val := by scalar_tac
        have heq : start.val = n.val := by omega
        exact ⟨acc, hdone acc start hlt, heq ▸ hinv⟩
  exact hgen 0#usize acc0 (Nat.zero_le _) h0

/-! ## 3. Semantic specs for `interface` scans -/

section InterfaceSpecs

variable {D R : Type} {ports : Slice (interface.Port D)} {v : View R}

theorem interface_at_spec (hrel : PortsAddrsRel ports.val v) (port : Usize) :
    ∃ o, interface.at ports port = ok o ∧
      (∀ used, o = some used → ∃ set, v.At port.val set ∧ List.Forall₂ CidrMatch used.own.list set.addrs) ∧
      (o = none ↔ ∀ set, ¬ v.At port.val set) :=
  ⟨(ports.val[port.val]?).bind (·.used), Effect.Interface.at_ok ports port,
    fun _ hu => portsAddrsRel_at_of_used hrel hu, portsAddrsRel_none_iff hrel port.val⟩

theorem interface_holds_spec (hk : KindsSpec) (hrel : PortsAddrsRel ports.val v)
    (port : Usize) (addr : fictionet_core.addresses.Address) :
    ∃ r, interface.holds ports port addr = ok r ∧
      (r = true ↔ ∃ own n, v.Has port.val own n ∧ (addrOctets addr = own ∨ AnycastOf own n (addrOctets addr))) := by
  unfold interface.holds; rw [Effect.Interface.at_ok]; simp only [bind_ok]
  cases hu : (ports.val[port.val]?).bind (·.used) with
  | none =>
    refine ⟨false, rfl, ⟨fun h => (by cases h), fun ⟨own, n, hh, _⟩ => ?_⟩⟩
    obtain ⟨_, hu', _⟩ := (portsAddrsRel_has_iff hrel port.val own n).mp hh; rw [hu] at hu'; cases hu'
  | some used =>
    dsimp only; rw [IpGiven.holds_ok]; simp only [bind_ok]
    by_cases hany : used.own.list.any (fun c => IpGiven.sameAddr c.address addr) = true
    · simp only [hany, ↓reduceIte]; refine ⟨true, rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
      obtain ⟨gc, hgc, hsame⟩ := List.any_eq_true.mp hany
      exact ⟨addrOctets gc.address, gc.length.val,
        (portsAddrsRel_has_iff hrel port.val _ _).mpr ⟨used, hu, gc, hgc, rfl, rfl⟩,
        Or.inl ((sameAddr_iff gc.address addr).mp hsame).symm⟩
    · have hf : used.own.list.any (fun c => IpGiven.sameAddr c.address addr) = false := Bool.eq_false_iff.mpr hany
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s, hs, hsv⟩ := IpGiven.given_addrs_as_slice used.own
      obtain ⟨r, hr, hiff⟩ := search_bool_ok (interface.lists_anycast_loop s addr) (Slice.len s)
        (fun q => ∃ gc, s.val[q]? = some gc ∧ AnycastOf (addrOctets gc.address) gc.length.val (addrOctets addr))
        (fun i hge => by rw [interface.lists_anycast_loop]; simp only [hge, ↓reduceIte])
        (fun i i1 hlt hi1 => by
          have hlt' : i.val < s.length := by scalar_tac
          have hidx : Slice.index_usize s i = ok s.val[i.val] := by simp [Slice.index_usize, hlt']
          have hget : s.val[i.val]? = some s.val[i.val] := List.getElem?_eq_getElem hlt'
          obtain ⟨o, ho, hosp⟩ := hk.anycast_of s.val[i.val]
          cases o with
          | none =>
            refine Or.inr ⟨fun ⟨gc, hgc, ha⟩ => ?_,
              (by rw [interface.lists_anycast_loop]; simp only [hlt, ↓reduceIte, hidx, bind_ok, ho, hi1])⟩
            rw [hget] at hgc; obtain rfl := Option.some.inj hgc; have hsome := (hosp addr).mpr ha; cases hsome
          | some anycast =>
            obtain ⟨b, hb, hbiff⟩ := hk.same anycast addr
            cases b with
            | true =>
              exact Or.inl ⟨⟨s.val[i.val], hget, (hosp addr).mp (addrOctets_inj (hbiff.mp rfl) ▸ rfl)⟩,
                (by rw [interface.lists_anycast_loop]; simp only [hlt, ↓reduceIte, hidx, bind_ok, ho, hb])⟩
            | false =>
              refine Or.inr ⟨fun ⟨gc, hgc, ha⟩ => ?_,
                (by rw [interface.lists_anycast_loop]; simp only [hlt, ↓reduceIte, hidx, bind_ok, ho, hb, Bool.false_eq_true, hi1])⟩
              rw [hget] at hgc; obtain rfl := Option.some.inj hgc
              have ht := hbiff.mpr (congrArg addrOctets (Option.some.inj ((hosp addr).mpr ha))); cases ht)
      refine ⟨r, (by simp only [hs, bind_ok]; exact hr), hiff.trans ⟨?_, ?_⟩⟩
      · rintro ⟨_, _, gc, hgc, ha⟩
        exact ⟨addrOctets gc.address, gc.length.val,
          (portsAddrsRel_has_iff hrel port.val _ _).mpr ⟨used, hu, gc, hsv ▸ List.mem_of_getElem? hgc, rfl, rfl⟩, Or.inr ha⟩
      · rintro ⟨own, n, hh, heq | ha⟩
        · obtain ⟨_, hu', gc, hgc, hga, _⟩ := (portsAddrsRel_has_iff hrel port.val own n).mp hh
          rw [hu] at hu'; obtain rfl := Option.some.inj hu'
          exact absurd (List.any_eq_true.mpr ⟨gc, hgc, (sameAddr_iff _ _).mpr (hga.trans heq.symm)⟩) hany
        · obtain ⟨_, hu', gc, hgc, hga, hgn⟩ := (portsAddrsRel_has_iff hrel port.val own n).mp hh
          rw [hu] at hu'; obtain rfl := Option.some.inj hu'
          obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp (hsv.symm ▸ hgc)
          exact ⟨q, (by rw [Slice.len_val]; exact hq), gc, (by rw [List.getElem?_eq_getElem hq, hget]), hga.symm ▸ hgn.symm ▸ ha⟩

theorem interface_owns_spec (hk : KindsSpec) (hrel : PortsAddrsRel ports.val v)
    (from_ : rules.Origin) (addr : fictionet_core.addresses.Address) :
    ∃ r, interface.owns ports from_ addr = ok r ∧ (r = true ↔ v.Mine from_ (addrOctets addr)) := by
  unfold interface.owns; obtain ⟨ll, hll, hlliff⟩ := hk.is_link_local addr; simp only [hll, bind_ok]
  cases ll with
  | true =>
    simp only [↓reduceIte]; have hlink : LinkLocal (addrOctets addr) := hlliff.mp rfl
    cases from_ with
    | Host =>
      exact ⟨false, rfl, ⟨fun h => (by cases h), fun ⟨_, _, _, _, _, hl⟩ => (by obtain ⟨_, hc, _⟩ := hl hlink; cases hc)⟩⟩
    | Port p =>
      obtain ⟨r, hr, hiff⟩ := interface_holds_spec hk hrel p addr
      refine ⟨r, hr, hiff.trans ⟨fun ⟨own, n, hh, ho⟩ => ⟨p.val, own, n, hh, ho, fun _ => ⟨p, rfl, rfl⟩⟩,
        fun ⟨_, own, n, hh, ho, hl⟩ => (by
          obtain ⟨p', hp', hq⟩ := hl hlink; obtain rfl := rules.Origin.Port.inj hp'; exact ⟨own, n, hq ▸ hh, ho⟩)⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnlink : ¬ LinkLocal (addrOctets addr) := fun h => by have ht := hlliff.mpr h; cases ht
    obtain ⟨r, hr, hiff⟩ := search_bool_ok (interface.owns_loop ports addr) (Slice.len ports)
      (fun q => ∃ own n, v.Has q own n ∧ (addrOctets addr = own ∨ AnycastOf own n (addrOctets addr)))
      (fun i hge => by rw [interface.owns_loop]; simp only [hge, ↓reduceIte])
      (fun i i1 hlt hi1 => by
        obtain ⟨b, hb, hbiff⟩ := interface_holds_spec hk hrel i addr
        cases b with
        | true => exact Or.inl ⟨hbiff.mp rfl, (by rw [interface.owns_loop]; simp only [hlt, ↓reduceIte, hb, bind_ok])⟩
        | false =>
          exact Or.inr ⟨fun h => (by have ht := hbiff.mpr h; cases ht),
            (by rw [interface.owns_loop]; simp only [hlt, ↓reduceIte, hb, bind_ok, Bool.false_eq_true, hi1])⟩)
    refine ⟨r, hr, hiff.trans ⟨fun ⟨q, _, own, n, hh, ho⟩ => ⟨q, own, n, hh, ho, fun h => (hnlink h).elim⟩,
      fun ⟨q, own, n, hh, ho, _⟩ => ?_⟩⟩
    have ⟨_, hat, _⟩ := hh
    exact ⟨q, (by rw [Slice.len_val]; exact at_lt_length hrel hat), own, n, hh, ho⟩

theorem interface_has_unicast_spec (hrel : PortsAddrsRel ports.val v)
    (addr : fictionet_core.addresses.Address) :
    ∃ r, interface.has_unicast ports addr = ok r ∧ (r = true ↔ ∃ p n, v.Has p (addrOctets addr) n) := by
  unfold interface.has_unicast
  obtain ⟨r, hr, hiff⟩ := search_bool_ok (interface.has_unicast_loop ports addr) (Slice.len ports)
    (fun q => ∃ n, v.Has q (addrOctets addr) n)
    (fun i hge => by rw [interface.has_unicast_loop]; simp only [hge, ↓reduceIte])
    (fun i i1 hlt hi1 => by
      cases hu : (ports.val[i.val]?).bind (·.used) with
      | none =>
        refine Or.inr ⟨fun ⟨n, hh⟩ => ?_,
          (by rw [interface.has_unicast_loop]; simp only [hlt, ↓reduceIte, Effect.Interface.at_ok, hu, bind_ok, hi1])⟩
        obtain ⟨_, hu', _⟩ := (portsAddrsRel_has_iff hrel i.val _ n).mp hh; rw [hu] at hu'; cases hu'
      | some used =>
        by_cases hany : used.own.list.any (fun c => IpGiven.sameAddr c.address addr) = true
        · obtain ⟨gc, hgc, hsame⟩ := List.any_eq_true.mp hany
          exact Or.inl ⟨⟨gc.length.val, (portsAddrsRel_has_iff hrel i.val _ _).mpr ⟨used, hu, gc, hgc, (sameAddr_iff _ _).mp hsame, rfl⟩⟩,
            (by rw [interface.has_unicast_loop]; simp only [hlt, ↓reduceIte, Effect.Interface.at_ok, hu, bind_ok, IpGiven.holds_ok, hany])⟩
        · have hf : used.own.list.any (fun c => IpGiven.sameAddr c.address addr) = false := Bool.eq_false_iff.mpr hany
          refine Or.inr ⟨fun ⟨n, hh⟩ => ?_,
            (by rw [interface.has_unicast_loop]; simp only [hlt, ↓reduceIte, Effect.Interface.at_ok, hu, bind_ok, IpGiven.holds_ok, hf, Bool.false_eq_true, hi1])⟩
          obtain ⟨_, hu', gc, hgc, hga, _⟩ := (portsAddrsRel_has_iff hrel i.val _ n).mp hh
          rw [hu] at hu'; obtain rfl := Option.some.inj hu'
          exact absurd (List.any_eq_true.mpr ⟨gc, hgc, (sameAddr_iff _ _).mpr hga⟩) hany)
  refine ⟨r, hr, hiff.trans ⟨fun ⟨q, _, n, hh⟩ => ⟨q, n, hh⟩, fun ⟨q, n, hh⟩ => ?_⟩⟩
  have ⟨_, hat, _⟩ := hh
  exact ⟨q, (by rw [Slice.len_val]; exact at_lt_length hrel hat), n, hh⟩

theorem interface_network_of_spec (hk : KindsSpec) (hrel : PortsAddrsRel ports.val v)
    (port : Usize) (addr : fictionet_core.addresses.Address) :
    ∃ o, interface.network_of ports port addr = ok o ∧
      (o = none → ∀ n, ¬ v.Near port.val (addrOctets addr) n) ∧
      (∀ n, o = some n → v.Near port.val (addrOctets addr) n.val ∧ ∀ m, v.Near port.val (addrOctets addr) m → m ≤ n.val) := by
  unfold interface.network_of; rw [Effect.Interface.at_ok]; simp only [bind_ok]
  cases hu : (ports.val[port.val]?).bind (·.used) with
  | none =>
    refine ⟨none, rfl, fun _ n ⟨own, hh, _⟩ => ?_, fun _ h => (by cases h)⟩
    obtain ⟨_, hu', _⟩ := (portsAddrsRel_has_iff hrel port.val own n).mp hh; rw [hu] at hu'; cases hu'
  | some used =>
    unfold interface.Used.network_of
    obtain ⟨_, _, hmatch⟩ := portsAddrsRel_at_of_used hrel hu
    have hpreLe := forall₂_cidrMatch_prefix_le hmatch
    obtain ⟨s, hs, hsv⟩ := IpGiven.given_addrs_as_slice used.own
    obtain ⟨o, ho, hinv⟩ := fold_index_ok (interface.Used.network_of_loop addr s) (Slice.len s)
      (fun k o => match o with
        | none => ∀ gc ∈ s.val.take k, ¬ Covers (addrOctets gc.address) gc.length.val (addrOctets addr)
        | some n =>
            (∃ gc ∈ s.val.take k, Covers (addrOctets gc.address) gc.length.val (addrOctets addr) ∧ gc.length = n) ∧
            ∀ gc ∈ s.val.take k, Covers (addrOctets gc.address) gc.length.val (addrOctets addr) → gc.length.val ≤ n.val)
      (fun acc i hge => by rw [interface.Used.network_of_loop]; simp only [hge, ↓reduceIte])
      (fun acc i i1 hlt hi1 hi1v hinv => by
        have hlt' : i.val < s.length := by scalar_tac
        have hidx : Slice.index_usize s i = ok s.val[i.val] := by simp [Slice.index_usize, hlt']
        have hmemS : s.val[i.val] ∈ used.own.list := by rw [← hsv]; exact List.getElem_mem hlt'
        obtain ⟨b, hb, hbiff⟩ := hk.cidr_contains s.val[i.val] addr (hpreLe _ hmemS)
        have htake : s.val.take i1.val = s.val.take i.val ++ [s.val[i.val]] := by rw [hi1v, List.take_succ_eq_append_getElem hlt']
        cases b with
        | false =>
          have hnc : ¬ Covers (addrOctets (s.val[i.val]).address) (s.val[i.val]).length.val (addrOctets addr) :=
            fun h => by have ht := hbiff.mpr h; cases ht
          refine ⟨acc, ?_, (by rw [interface.Used.network_of_loop]; simp only [hlt, ↓reduceIte, hidx, CidrFacts.length_eq, bind_ok, hb, Bool.false_eq_true, hi1])⟩
          rw [htake]; cases acc with
          | none =>
            intro gc hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hinv gc h1
            · exact (List.mem_singleton.mp h2) ▸ hnc
          | some n =>
            refine ⟨(by obtain ⟨gc, hm, hc, hl⟩ := hinv.1; exact ⟨gc, List.mem_append_left _ hm, hc, hl⟩),
              fun gc hm hc => (List.mem_append.mp hm).elim (fun h1 => hinv.2 gc h1 hc) (fun h2 => (hnc ((List.mem_singleton.mp h2) ▸ hc)).elim)⟩
        | true =>
          have hcc : Covers (addrOctets (s.val[i.val]).address) (s.val[i.val]).length.val (addrOctets addr) := hbiff.mp rfl
          cases acc with
          | none =>
            refine ⟨some (s.val[i.val]).length, ?_,
              (by rw [interface.Used.network_of_loop]; simp only [hlt, ↓reduceIte, hidx, CidrFacts.length_eq, bind_ok, hb, hi1])⟩
            rw [htake]
            exact ⟨⟨s.val[i.val], List.mem_append_right _ (List.mem_singleton_self _), hcc, rfl⟩,
              fun gc hm hc => (List.mem_append.mp hm).elim (fun h1 => (hinv gc h1 hc).elim) (fun h2 => (by obtain rfl := List.mem_singleton.mp h2; exact Nat.le_refl _))⟩
          | some other =>
            by_cases hge : other ≥ (s.val[i.val]).length
            · refine ⟨some other, ?_,
                (by rw [interface.Used.network_of_loop]; simp only [hlt, ↓reduceIte, hidx, CidrFacts.length_eq, bind_ok, hb, hge, hi1])⟩
              rw [htake]
              exact ⟨(by obtain ⟨gc, hm, hc, hl⟩ := hinv.1; exact ⟨gc, List.mem_append_left _ hm, hc, hl⟩),
                fun gc hm hc => (List.mem_append.mp hm).elim (fun h1 => hinv.2 gc h1 hc) (fun h2 => (by obtain rfl := List.mem_singleton.mp h2; scalar_tac))⟩
            · refine ⟨some (s.val[i.val]).length, ?_,
                (by rw [interface.Used.network_of_loop]; simp only [hlt, ↓reduceIte, hidx, CidrFacts.length_eq, bind_ok, hb, hge, hi1])⟩
              rw [htake]
              exact ⟨⟨s.val[i.val], List.mem_append_right _ (List.mem_singleton_self _), hcc, rfl⟩,
                fun gc hm hc => (List.mem_append.mp hm).elim (fun h1 => (by have := hinv.2 gc h1 hc; scalar_tac)) (fun h2 => (by obtain rfl := List.mem_singleton.mp h2; exact Nat.le_refl _))⟩)
      (acc0 := none) (by simp only [List.take_zero, List.not_mem_nil, false_implies, implies_true])
    rw [Slice.len_val, show s.length = s.val.length from rfl, List.take_length, hsv] at hinv
    refine ⟨o, (by simp only [hs, bind_ok]; exact ho), fun hn n ⟨own, hh, hc⟩ => ?_, fun n hn => ?_⟩
    · rw [hn] at hinv; obtain ⟨_, hu', gc, hgc, hga, hgn⟩ := (portsAddrsRel_has_iff hrel port.val own n).mp hh
      rw [hu] at hu'; obtain rfl := Option.some.inj hu'; exact hinv gc hgc (hga.symm ▸ hgn.symm ▸ hc)
    · rw [hn] at hinv; obtain ⟨⟨gc, hgc, hc, hl⟩, hmax⟩ := hinv
      refine ⟨⟨addrOctets gc.address, (portsAddrsRel_has_iff hrel port.val _ _).mpr ⟨used, hu, gc, hgc, rfl, (by rw [hl])⟩, hl ▸ hc⟩,
        fun m ⟨own, hh, hcm⟩ => ?_⟩
      obtain ⟨_, hu', gc', hgc', hga', hgn'⟩ := (portsAddrsRel_has_iff hrel port.val own m).mp hh
      rw [hu] at hu'; obtain rfl := Option.some.inj hu'; rw [← hgn']; exact hmax gc' hgc' (hga'.symm ▸ hgn'.symm ▸ hcm)

theorem interface_broadcasts_spec (hk : KindsSpec) (hrel : PortsAddrsRel ports.val v)
    (port : Usize) (addr : fictionet_core.addresses.Address) :
    ∃ r, interface.broadcasts ports port addr = ok r ∧ (r = true ↔ v.Broadcast port.val (addrOctets addr)) := by
  unfold interface.broadcasts; rw [Effect.Interface.at_ok]; simp only [bind_ok]
  cases hu : (ports.val[port.val]?).bind (·.used) with
  | none =>
    refine ⟨false, rfl, ⟨fun h => (by cases h), fun ⟨own, n, hh, _⟩ => ?_⟩⟩
    obtain ⟨_, hu', _⟩ := (portsAddrsRel_has_iff hrel port.val own n).mp hh; rw [hu] at hu'; cases hu'
  | some used =>
    unfold interface.Used.broadcasts; obtain ⟨s, hs, hsv⟩ := IpGiven.given_addrs_as_slice used.own
    obtain ⟨r, hr, hiff⟩ := search_bool_ok (interface.Used.broadcasts_loop addr s) (Slice.len s)
      (fun q => ∃ gc, s.val[q]? = some gc ∧ BroadcastOf (addrOctets gc.address) gc.length.val (addrOctets addr))
      (fun i hge => by rw [interface.Used.broadcasts_loop]; simp only [hge, ↓reduceIte])
      (fun i i1 hlt hi1 => by
        have hlt' : i.val < s.length := by scalar_tac
        have hidx : Slice.index_usize s i = ok s.val[i.val] := by simp [Slice.index_usize, hlt']
        have hget : s.val[i.val]? = some s.val[i.val] := List.getElem?_eq_getElem hlt'
        obtain ⟨b, hb, hbiff⟩ := hk.is_broadcast_of s.val[i.val] addr
        cases b with
        | true =>
          exact Or.inl ⟨⟨s.val[i.val], hget, hbiff.mp rfl⟩,
            (by rw [interface.Used.broadcasts_loop]; simp only [hlt, ↓reduceIte, hidx, bind_ok, hb])⟩
        | false =>
          refine Or.inr ⟨fun ⟨gc, hgc, hbc⟩ => ?_,
            (by rw [interface.Used.broadcasts_loop]; simp only [hlt, ↓reduceIte, hidx, bind_ok, hb, Bool.false_eq_true, hi1])⟩
          rw [hget] at hgc; obtain rfl := Option.some.inj hgc; have ht := hbiff.mpr hbc; cases ht)
    refine ⟨r, (by simp only [hs, bind_ok]; exact hr), hiff.trans ⟨?_, ?_⟩⟩
    · rintro ⟨_, _, gc, hgc, hbc⟩
      exact ⟨addrOctets gc.address, gc.length.val,
        (portsAddrsRel_has_iff hrel port.val _ _).mpr ⟨used, hu, gc, hsv ▸ List.mem_of_getElem? hgc, rfl, rfl⟩, hbc⟩
    · rintro ⟨own, n, hh, hbc⟩
      obtain ⟨_, hu', gc, hgc, hga, hgn⟩ := (portsAddrsRel_has_iff hrel port.val own n).mp hh
      rw [hu] at hu'; obtain rfl := Option.some.inj hu'
      obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp (hsv.symm ▸ hgc)
      exact ⟨q, (by rw [Slice.len_val]; exact hq), gc, (by rw [List.getElem?_eq_getElem hq, hget]), hga.symm ▸ hgn.symm ▸ hbc⟩

theorem interface_used_link_local_spec (hk : KindsSpec) (used : interface.Used D) :
    ∃ o, interface.Used.link_local used = ok o ∧
      ∀ a, o = some a → (addrOctets a).length = 16 ∧ LinkLocal (addrOctets a) ∧ ∃ gc ∈ used.own.list, gc.address = a := by
  unfold interface.Used.link_local; obtain ⟨s, hs, hsv⟩ := IpGiven.given_addrs_as_slice used.own
  obtain ⟨o, ho, hsome, _⟩ := search_opt_ok (interface.Used.link_local_loop s) (Slice.len s)
    (fun _ a => (addrOctets a).length = 16 ∧ LinkLocal (addrOctets a) ∧ ∃ gc ∈ used.own.list, gc.address = a)
    (fun _ => False)
    (fun i hge => by rw [interface.Used.link_local_loop]; simp only [hge, ↓reduceIte])
    (fun i i1 hlt hi1 => by
      have hlt' : i.val < s.length := by scalar_tac
      have hidx : Slice.index_usize s i = ok s.val[i.val] := by simp [Slice.index_usize, hlt']
      obtain ⟨b4, hb4, hb4iff⟩ := hk.is_v4 (s.val[i.val]).address
      obtain ⟨bll, hbll, hblliff⟩ := hk.is_link_local (s.val[i.val]).address
      cases b4 with
      | false =>
        cases bll with
        | true =>
          have h16 : (addrOctets (s.val[i.val]).address).length = 16 := by
            have hne4 : (addrOctets (s.val[i.val]).address).length ≠ 4 := fun h => by have ht := hb4iff.mpr h; cases ht
            have hl := addrOctets_len (s.val[i.val]).address
            cases haddr : (s.val[i.val]).address with
            | V4 _ => rw [haddr] at hl hne4; exact (hne4 hl).elim
            | V6 _ => rw [haddr] at hl; exact hl
          have hmem : s.val[i.val] ∈ used.own.list := by rw [← hsv]; exact List.getElem_mem hlt'
          exact Or.inl ⟨(s.val[i.val]).address, ⟨h16, hblliff.mp rfl, s.val[i.val], hmem, rfl⟩,
            (by rw [interface.Used.link_local_loop]
                simp only [hlt, ↓reduceIte, hidx, CidrFacts.address_eq, bind_ok, hb4, hbll, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and])⟩
        | false =>
          exact Or.inr ⟨id,
            (by rw [interface.Used.link_local_loop]
                simp only [hlt, ↓reduceIte, hidx, CidrFacts.address_eq, bind_ok, hb4, hbll, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and, hi1])⟩
      | true =>
        exact Or.inr ⟨id,
          (by rw [interface.Used.link_local_loop]
              simp only [hlt, ↓reduceIte, hidx, CidrFacts.address_eq, bind_ok, hb4, hbll, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, hi1])⟩)
  exact ⟨o, (by simp only [hs, bind_ok]; exact ho), fun a ha => (by obtain ⟨_, _, h⟩ := hsome a ha; exact h)⟩

theorem interface_used_source_for_spec (used : interface.Used D)
    (to_ : fictionet_core.addresses.Address) :
    ∃ o, interface.Used.source_for used to_ = ok o ∧
      ∀ a, o = some a → (addrOctets a).length = (addrOctets to_).length ∧ ∃ gc ∈ used.own.list, gc.address = a := by
  unfold interface.Used.source_for
  obtain ⟨v4, n4, v6, n6, hsplit, hv4_take, _, _, hv6_take, _, _⟩ := IpGiven.given_addrs_split_spec used.own
  simp only [hsplit, bind_ok, uncurry_apply_pair, lift]
  cases to_ with
  | V4 dst =>
    obtain ⟨res, hsel, hrfc⟩ := IpLayerRoutes.select_source4_rfc (Array.to_slice v4) n4 (core.num.U32.from_be_bytes dst)
    simp only [hsel, bind_ok]; cases res with
    | none => exact ⟨none, rfl, fun _ h => (by cases h)⟩
    | some own =>
      unfold fictionet_core.addresses.Address.v4; simp only [lift, bind_ok]
      refine ⟨some (.V4 (core.num.U32.to_be_bytes own)), rfl, fun a ha => ?_⟩
      obtain rfl := Option.some.inj ha; refine ⟨(by rw [addrOctets_len, addrOctets_len]), ?_⟩
      obtain ⟨⟨cand, hcand, _, hcbv⟩, _, _⟩ := hrfc; obtain ⟨c4, hc4, hc4eq⟩ := List.mem_map.mp hcand
      have hc4f : c4 ∈ IpGiven.fours used.own.list := by rw [Array.val_to_slice, hv4_take] at hc4; exact hc4
      unfold IpGiven.fours at hc4f; obtain ⟨gc, hgc, hmatch⟩ := List.mem_filterMap.mp hc4f
      cases hga : gc.address with
      | V6 _ => rw [hga] at hmatch; cases hmatch
      | V4 o4 =>
        rw [hga] at hmatch; obtain rfl := Option.some.inj hmatch
        have hbv : (core.num.U32.from_be_bytes o4).bv = own.bv := by
          have := congrArg FictionetSpec.Ip.Ip4Candidate.address hc4eq; dsimp only at this; exact this.trans hcbv
        have hown : core.num.U32.from_be_bytes o4 = own := UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)
        exact ⟨gc, hgc, (by rw [hga, AddressOctets.u32_from_be_bytes_inj (core.num.U32.to_be_bytes own) o4 (by rw [AddressOctets.u32_from_to, ← hown])])⟩
  | V6 dst =>
    obtain ⟨res, hsel, hrfc⟩ := IpLayerRoutes.select_source6_rfc (Array.to_slice v6) n6 (core.num.U128.from_be_bytes dst)
    simp only [hsel, bind_ok]; cases res with
    | none => exact ⟨none, rfl, fun _ h => (by cases h)⟩
    | some own =>
      unfold fictionet_core.addresses.Address.v6; simp only [lift, bind_ok]
      refine ⟨some (.V6 (core.num.U128.to_be_bytes own)), rfl, fun a ha => ?_⟩
      obtain rfl := Option.some.inj ha; refine ⟨(by rw [addrOctets_len, addrOctets_len]), ?_⟩
      obtain ⟨cand, hcand, _, hcbv, _⟩ := hrfc; obtain ⟨c6, hc6, hc6eq⟩ := List.mem_map.mp hcand
      have hc6f : c6 ∈ IpGiven.sixes used.own.list := by rw [Array.val_to_slice, hv6_take] at hc6; exact hc6
      unfold IpGiven.sixes at hc6f; obtain ⟨gc, hgc, hmatch⟩ := List.mem_filterMap.mp hc6f
      cases hga : gc.address with
      | V4 _ => rw [hga] at hmatch; cases hmatch
      | V6 o6 =>
        rw [hga] at hmatch; obtain rfl := Option.some.inj hmatch
        have hbv : (core.num.U128.from_be_bytes o6).bv = own.bv := by
          have := congrArg FictionetSpec.Ip.Ip6Candidate.address hc6eq; dsimp only at this; exact this.trans hcbv
        have hown : core.num.U128.from_be_bytes o6 = own := UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)
        exact ⟨gc, hgc, (by rw [hga, AddressOctets.u128_from_be_bytes_inj (core.num.U128.to_be_bytes own) o6 (by rw [AddressOctets.u128_from_to, ← hown])])⟩

theorem interface_source_for_spec (hrel : PortsAddrsRel ports.val v)
    (port : Usize) (to_ : fictionet_core.addresses.Address) :
    ∃ o, interface.source_for ports port to_ = ok o ∧
      ∀ a, o = some a → (addrOctets a).length = (addrOctets to_).length ∧ ∃ n, v.Has port.val (addrOctets a) n := by
  unfold interface.source_for; rw [Effect.Interface.at_ok]; simp only [bind_ok]
  cases hu : (ports.val[port.val]?).bind (·.used) with
  | none => exact ⟨none, rfl, fun _ h => (by cases h)⟩
  | some used =>
    obtain ⟨o, ho, hsp⟩ := interface_used_source_for_spec used to_
    refine ⟨o, ho, fun a ha => ?_⟩
    obtain ⟨hlen, gc, hgc, hga⟩ := hsp a ha
    exact ⟨hlen, gc.length.val, (portsAddrsRel_has_iff hrel port.val _ _).mpr ⟨used, hu, gc, hgc, (by rw [hga]), rfl⟩⟩

end InterfaceSpecs

/-! ## 4. Semantic specs for `Table` port queries -/

section TableSpecs

variable {Ports Routes D R : Type}
  {portRoom : room.Room Ports (interface.Port D)}
  {portsIn : Ports → List (interface.Port D)}

theorem table_port_spec (hPorts : Keeps portRoom portsIn) (routeRoom : room.Room Routes RouteBy)
    {v : View R} (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v) (port : Usize) :
    ∃ o, table.Table.port portRoom routeRoom t port = ok o ∧
      (∀ used, o = some used → ∃ set, v.At port.val set ∧ List.Forall₂ CidrMatch used.own.list set.addrs) ∧
      (o = none ↔ ∀ set, ¬ v.At port.val set) := by
  obtain ⟨_, _, hs, hport⟩ := Table.port_spec hPorts routeRoom t port
  obtain ⟨o, ho, hsome, hnone⟩ := interface_at_spec (hs.symm ▸ hrel) port
  exact ⟨o, hport.trans ho, hsome, hnone⟩

theorem table_broadcast_port_spec (hk : KindsSpec) (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes RouteBy) {v : View R} (t : table.Table Ports Routes)
    (hrel : PortsAddrsRel (portsIn t.ports) v) (to_ : fictionet_core.addresses.Address) :
    ∃ o, table.Table.broadcast_port portRoom routeRoom t to_ = ok o ∧
      (∀ p, o = some p → v.Broadcast p.val (addrOctets to_)) ∧
      (o = none ↔ ¬ v.BroadcastAnywhere (addrOctets to_)) := by
  obtain ⟨ports, hall, hs, _, _⟩ := Room.all_spec hPorts t.ports
  have hrel' : PortsAddrsRel ports.val v := hs.symm ▸ hrel
  obtain ⟨o, hloop, hsome, hnone⟩ := search_opt_ok (table.Table.broadcast_port_loop to_ ports) (Slice.len ports)
    (fun q p => p.val = q ∧ v.Broadcast q (addrOctets to_)) (fun q => v.Broadcast q (addrOctets to_))
    (fun i hge => by rw [table.Table.broadcast_port_loop]; simp only [hge, ↓reduceIte])
    (fun i i1 hlt hi1 => by
      obtain ⟨b, hb, hbiff⟩ := interface_broadcasts_spec hk hrel' i to_
      cases b with
      | true =>
        exact Or.inl ⟨i, ⟨rfl, hbiff.mp rfl⟩,
          (by rw [table.Table.broadcast_port_loop]; simp only [hlt, ↓reduceIte, hb, bind_ok])⟩
      | false =>
        exact Or.inr ⟨fun hbc => (by have ht := hbiff.mpr hbc; cases ht),
          (by rw [table.Table.broadcast_port_loop]; simp only [hlt, ↓reduceIte, hb, bind_ok, Bool.false_eq_true, hi1])⟩)
  refine ⟨o, (by unfold table.Table.broadcast_port; rw [hall, bind_ok, hloop]),
    fun p hp => (by obtain ⟨_, _, hpq, hbc⟩ := hsome p hp; exact hpq ▸ hbc), ⟨?_, ?_⟩⟩
  · intro hn ⟨p, own, n, hh, hbc⟩; have ⟨_, hat, _⟩ := hh
    exact hnone hn p (by rw [Slice.len_val]; exact at_lt_length hrel' hat) ⟨own, n, hh, hbc⟩
  · intro hno; cases ho : o with
    | none => rfl
    | some p => obtain ⟨q, _, _, hbc⟩ := hsome p ho; exact (hno ⟨q, hbc⟩).elim

theorem table_is_for_many_spec (hk : KindsSpec) (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes RouteBy) {v : View R} (t : table.Table Ports Routes)
    (hrel : PortsAddrsRel (portsIn t.ports) v) (seen : header.Seen) :
    ∃ r, table.Table.is_for_many portRoom routeRoom t seen = ok r ∧
      (r = true ↔ Group (addrOctets seen.destination) ∨ v.BroadcastAnywhere (addrOctets seen.destination)) := by
  obtain ⟨b, hb, hbiff⟩ := hk.is_group seen.destination
  unfold table.Table.is_for_many; rw [hb, bind_ok]
  cases b with
  | true => exact ⟨true, rfl, ⟨fun _ => Or.inl (hbiff.mp rfl), fun _ => rfl⟩⟩
  | false =>
    obtain ⟨o, ho, hsome, hnone⟩ := table_broadcast_port_spec hk hPorts routeRoom t hrel seen.destination
    refine ⟨core.option.Option.is_some o, (by simp only [Bool.false_eq_true, ↓reduceIte, ho, bind_ok]), ?_⟩
    cases o with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro (hgrp | hbc)
      · have ht := hbiff.mpr hgrp; cases ht
      · exact hnone.mp rfl hbc
    | some p => simp only [core.option.Option.is_some, Option.isSome_some, true_iff]; exact Or.inr ⟨p.val, hsome p rfl⟩

theorem table_network_for_spec (hk : KindsSpec) (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes RouteBy) {v : View R} (t : table.Table Ports Routes)
    (hrel : PortsAddrsRel (portsIn t.ports) v) (to_ : fictionet_core.addresses.Address) :
    ∃ o, table.Table.network_for portRoom routeRoom t to_ = ok o ∧
      (o = none → ∀ p n, ¬ v.Near p (addrOctets to_) n) ∧
      (∀ p n, o = some (p, n) → v.Near p.val (addrOctets to_) n.val ∧ ∀ q m, v.Near q (addrOctets to_) m → m ≤ n.val) := by
  obtain ⟨ports, hall, hs, _, _⟩ := Room.all_spec hPorts t.ports
  have hrel' : PortsAddrsRel ports.val v := hs.symm ▸ hrel
  obtain ⟨⟨found1, longest⟩, hloop, hpost⟩ :=
    fold_index_ok (fun p i => table.Table.network_for_loop to_ ports p.1 p.2 i) (Slice.len ports)
      (fun k res =>
        (res.1 = Slice.len ports ∧ ∀ q < k, ∀ m, ¬ v.Near q (addrOctets to_) m) ∨
        (res.1.val < k ∧ v.Near res.1.val (addrOctets to_) res.2.val ∧ ∀ q < k, ∀ m, v.Near q (addrOctets to_) m → m ≤ res.2.val))
      (fun acc i hge => by rw [table.Table.network_for_loop]; simp only [hge, ↓reduceIte])
      (fun ⟨found, best⟩ i i1 hlt hi1 hi1v hinv => by
        dsimp only at hinv
        obtain ⟨o, ho, hnone, hsome⟩ := interface_network_of_spec hk hrel' i to_
        cases o with
        | none =>
          refine ⟨(found, best), ?_,
            (by rw [table.Table.network_for_loop]; simp only [hlt, ↓reduceIte, ho, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, hi1])⟩
          dsimp only
          rcases hinv with ⟨hf, hno⟩ | ⟨hflt, hn, hm⟩
          · exact Or.inl ⟨hf, fun q hq m => if h : q = i.val then h ▸ hnone rfl m else hno q (by omega) m⟩
          · exact Or.inr ⟨(by omega), hn, fun q hq m hnm => if h : q = i.val then (hnone rfl m (h ▸ hnm)).elim else hm q (by omega) m hnm⟩
        | some len1 =>
          obtain ⟨hn1, hm1⟩ := hsome len1 rfl
          by_cases hc : (found = Slice.len ports) || (len1 > best)
          · refine ⟨(i, len1), ?_,
              (by rw [table.Table.network_for_loop]; simp only [hlt, ↓reduceIte, ho, bind_ok, uncurry_apply_pair, Bool.true_and, hc, hi1])⟩
            dsimp only
            refine Or.inr ⟨(by omega), hn1, fun q hq m hnm => ?_⟩
            by_cases h : q = i.val
            · exact hm1 m (h ▸ hnm)
            · rcases hinv with ⟨_, hno⟩ | ⟨hflt, _, hm⟩
              · exact (hno q (by omega) m hnm).elim
              · have hne : found ≠ Slice.len ports := fun heq => by subst heq; scalar_tac
                have hgt : best.val < len1.val := by simp only [hne, decide_false, Bool.false_or, decide_eq_true_eq] at hc; scalar_tac
                have := hm q (by omega) m hnm; omega
          · refine ⟨(found, best), ?_,
              (by rw [table.Table.network_for_loop]; simp only [hlt, ↓reduceIte, ho, bind_ok, uncurry_apply_pair, Bool.true_and, hc, Bool.false_eq_true, hi1])⟩
            dsimp only
            rcases hinv with ⟨hf, _⟩ | ⟨hflt, hn, hm⟩
            · exact (hc (by simp only [hf, decide_true, Bool.true_or])).elim
            · refine Or.inr ⟨(by omega), hn, fun q hq m hnm => ?_⟩
              by_cases h : q = i.val
              · have hmle := hm1 m (h ▸ hnm)
                have hngt : ¬ (len1 > best) := fun hgt => hc (by simp only [hgt, decide_true, Bool.or_true])
                have hle : len1.val ≤ best.val := by scalar_tac
                omega
              · exact hm q (by omega) m hnm)
      (acc0 := (Slice.len ports, 0#u8)) (Or.inl ⟨rfl, fun _ hq => (by omega)⟩)
  dsimp only at hpost
  unfold table.Table.network_for; simp only [hall, bind_ok, hloop, uncurry_apply_pair]
  by_cases heq : found1 = Slice.len ports
  · simp only [heq, ↓reduceIte]; refine ⟨none, rfl, fun _ p n hnear => ?_, fun _ _ h => (by cases h)⟩
    have ⟨_, ⟨_, hat, _⟩, _⟩ := hnear
    have hplt : p < (Slice.len ports).val := by rw [Slice.len_val]; exact at_lt_length hrel' hat
    rcases hpost with ⟨_, hno⟩ | ⟨hflt, _, _⟩
    · exact hno p hplt n hnear
    · have := congrArg UScalar.val heq; omega
  · simp only [heq, ↓reduceIte]; refine ⟨some (found1, longest), rfl, fun h => (by cases h), fun p n hpair => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
    rcases hpost with ⟨hf, _⟩ | ⟨_, hn, hm⟩
    · exact (heq hf).elim
    · refine ⟨hn, fun q m hqm => ?_⟩
      have ⟨_, ⟨_, hat, _⟩, _⟩ := hqm
      exact hm q (by rw [Slice.len_val]; exact at_lt_length hrel' hat) m hqm

private theorem scan_source_ok {D R : Type} {ports : Slice (interface.Port D)} {v : View R}
    (hrel : PortsAddrsRel ports.val v) (to_ : fictionet_core.addresses.Address)
    (loop : Usize → Result (Option fictionet_core.addresses.Address))
    (hdone : ∀ i : Usize, ¬ i < Slice.len ports → loop i = ok none)
    (hstep : ∀ i : Usize, i < Slice.len ports →
      loop i = do
        let src ← interface.source_for ports i to_
        if core.option.Option.is_some src then ok src else let i1 ← i + 1#usize; loop i1) :
    ∃ o, loop 0#usize = ok o ∧ ∀ a, o = some a → v.Own (addrOctets a) (addrOctets to_) := by
  obtain ⟨o, ho, hs, _⟩ := search_opt_ok loop (Slice.len ports)
    (fun _ a => v.Own (addrOctets a) (addrOctets to_)) (fun _ => False) hdone
    (fun i i1 hlt hi1 => by
      obtain ⟨src, hsrc, hsp⟩ := interface_source_for_spec hrel i to_
      cases src with
      | some a =>
        obtain ⟨hlen, n, hh⟩ := hsp a rfl
        exact Or.inl ⟨a, ⟨hlen, i.val, n, hh⟩,
          (by rw [hstep i hlt]; simp only [hsrc, bind_ok, core.option.Option.is_some, Option.isSome_some, ↓reduceIte])⟩
      | none =>
        exact Or.inr ⟨id,
          (by rw [hstep i hlt]; simp only [hsrc, bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hi1])⟩)
  exact ⟨o, ho, fun a ha => (by obtain ⟨_, _, h⟩ := hs a ha; exact h)⟩

theorem table_source_towards_spec (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes RouteBy) {v : View R} (t : table.Table Ports Routes)
    (hrel : PortsAddrsRel (portsIn t.ports) v) (hop : rules.Hop)
    (to_ : fictionet_core.addresses.Address) :
    ∃ o, table.Table.source_towards portRoom routeRoom t hop to_ = ok o ∧
      ∀ a, o = some a → v.Own (addrOctets a) (addrOctets to_) := by
  obtain ⟨ports, hall, hs, _, _⟩ := Room.all_spec hPorts t.ports
  have hrel' : PortsAddrsRel ports.val v := hs.symm ▸ hrel
  unfold table.Table.source_towards; rw [hall, bind_ok]
  cases hop with
  | Host =>
    exact scan_source_ok hrel' to_ (table.Table.source_towards_loop0 to_ ports)
      (fun i hge => by rw [table.Table.source_towards_loop0]; simp only [hge, ↓reduceIte])
      (fun i hlt => by rw [table.Table.source_towards_loop0]; simp only [hlt, ↓reduceIte])
  | Port port _ =>
    obtain ⟨src, hsrc, hsp⟩ := interface_source_for_spec hrel' port to_
    dsimp only; rw [hsrc, bind_ok]
    cases src with
    | some a =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      refine ⟨some a, rfl, fun a' ha' => ?_⟩
      obtain rfl := Option.some.inj ha'; obtain ⟨hlen, n, hh⟩ := hsp a rfl; exact ⟨hlen, port.val, n, hh⟩
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact scan_source_ok hrel' to_ (table.Table.source_towards_loop1 to_ ports)
        (fun i hge => by rw [table.Table.source_towards_loop1]; simp only [hge, ↓reduceIte])
        (fun i hlt => by rw [table.Table.source_towards_loop1]; simp only [hlt, ↓reduceIte])

end TableSpecs

end RouterProofs.Contained.Ways
