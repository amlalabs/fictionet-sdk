module
public import RoutesNode6Lists
import all RoutesNode6Lists

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core RoutesBasic RoutesAddress RoutesNode6

namespace RoutesNode6

variable {A P K I : Type}

theorem interface_valid6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pv : P → List fictionet_core.addresses.Prefix)
    (plaw : Lawful pi pv) (pvalid : ∀ s p, p ∈ pv s → Valid p)
    (pcp : core.marker.Copy P) (kv : K → Nat)
    (router : Bool) (iface : fictionet_engine_ip.routes.Interface6 A P K) :
    fictionet_engine_ip.routes.interface_valid6 ai acp pi pcp router iface =
      ok (decide (AddressesRoutes.Interface6Valid (specInterface av pv kv iface) ∧
        (iface.loopback = false → ∃ a ∈ av iface.unicast,
          AddressesRoutes.classify (.v6 a.bv) = .linkLocal) ∧
        (iface.loopback = true → iface.physical = false) ∧
        (router = false → pv iface.router_subnets = []))) := by
  rcases iface with ⟨physical, loopback, link, unicast, anycast, groups, subnets⟩
  let uni : Prop := ∀ a ∈ av unicast, AddressesRoutes.Assignable6 physical a.bv ∧
    (⟨AddressesRoutes.solicitedNode6 a.bv⟩ : U128) ∈ av groups
  let any : Prop := ∀ a ∈ av anycast, AddressesRoutes.Assignable6 physical a.bv ∧
    (⟨AddressesRoutes.solicitedNode6 a.bv⟩ : U128) ∈ av groups
  let gr : Prop := ∀ a ∈ av groups, AddressesRoutes.MulticastAssignment6 a.bv
  let sn : Prop := ∀ p ∈ pv subnets, ∃ a ∈ av anycast,
    AddressesRoutes.network (specPrefix p) = .v6 a.bv
  have config : AddressesRoutes.Interface6Valid
      (specInterface av pv kv ⟨physical, loopback, link, unicast, anycast, groups, subnets⟩) ↔
      uni ∧ any ∧ gr ∧ sn := by
    dsimp only [uni, any, gr, sn]
    dsimp only [AddressesRoutes.Interface6Valid, specInterface]
    simp_rw [List.forall_mem_append, List.forall_mem_map]
    simp only [List.mem_map, exists_exists_and_eq_and, forall_and]
    have hmem (a : U128) : (∃ b ∈ av groups, b.bv = AddressesRoutes.solicitedNode6 a.bv) ↔
        (⟨AddressesRoutes.solicitedNode6 a.bv⟩ : U128) ∈ av groups :=
      List.mem_map.symm.trans (mem_bv_map _ _)
    constructor
    · rintro ⟨⟨ua, aa⟩, ⟨ug, ag⟩, hg, hs⟩
      exact ⟨⟨ua, fun a ha => (hmem a).mp (ug a ha)⟩,
        ⟨aa, fun a ha => (hmem a).mp (ag a ha)⟩, hg, hs⟩
    · rintro ⟨⟨ua, ug⟩, ⟨aa, ag⟩, hg, hs⟩
      exact ⟨⟨ua, aa⟩, ⟨fun a ha => (hmem a).mpr (ug a ha),
        fun a ha => (hmem a).mpr (ag a ha)⟩, hg, hs⟩
  have he : (pv subnets).isEmpty = decide (pv subnets = []) := by
    cases pv subnets <;> rfl
  unfold fictionet_engine_ip.routes.interface_valid6
  simp only [assignments_valid6_spec ai av alaw, groups_valid6_spec ai av alaw,
    subnets_valid6_spec ai av alaw acp pi pv plaw pvalid,
    has_link_local6_spec ai av alaw, empty_spec pi pv plaw, bind_ok]
  rw [(@decide_eq_decide _ _ inferInstance inferInstance).mpr (and_congr config Iff.rfl)]
  simp only [Bool.decide_and, decide_implies, he]
  generalize decide uni = u
  generalize decide any = a
  generalize decide gr = g
  generalize decide sn = s
  generalize decide (∃ a ∈ av unicast,
    AddressesRoutes.classify (.v6 a.bv) = .linkLocal) = l
  generalize decide (pv subnets = []) = e
  cases u <;> simp
  cases a <;> simp
  cases g <;> simp
  cases s <;> simp
  cases physical <;> cases loopback <;> cases router <;>
    cases l <;> cases e <;> simp

theorem node_valid6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pv : P → List fictionet_core.addresses.Prefix)
    (plaw : Lawful pi pv) (pvalid : ∀ s p, p ∈ pv s → Valid p)
    (pcp : core.marker.Copy P) (kv : K → Nat)
    (ii : Source I (fictionet_engine_ip.routes.Interface6 A P K)) (iv : I → List (fictionet_engine_ip.routes.Interface6 A P K))
    (ilaw : Lawful ii iv) (icp : core.marker.Copy I) (node : fictionet_engine_ip.routes.Node6 I) :
    fictionet_engine_ip.routes.node_valid6 ai acp pi pcp ii icp node =
      ok (decide (AddressesRoutes.Node6Valid (specNode av pv kv iv node))) := by
  unfold fictionet_engine_ip.routes.node_valid6
  let good (iface : fictionet_engine_ip.routes.Interface6 A P K) : Prop :=
    AddressesRoutes.Interface6Valid (specInterface av pv kv iface) ∧
      (iface.loopback = false → ∃ a ∈ av iface.unicast,
        AddressesRoutes.classify (.v6 a.bv) = .linkLocal) ∧
      (iface.loopback = true → iface.physical = false) ∧
      (node.router = false → pv iface.router_subnets = [])
  have convert : AddressesRoutes.Node6Valid (specNode av pv kv iv node) ↔
      ∀ iface ∈ iv node.interfaces, good iface := by
    dsimp only [AddressesRoutes.Node6Valid, specNode]
    rw [List.forall_mem_map]
    simp only [specInterface, List.mem_map, exists_exists_and_eq_and,
      List.map_eq_nil_iff, good]
  rw [(@decide_eq_decide _ _ inferInstance inferInstance).mpr convert]
  suffices h : ∀ n (rest : I), (iv rest).length = n →
      fictionet_engine_ip.routes.node_valid6_loop ai acp pi pcp ii rest node.router =
        ok (decide (∀ iface ∈ iv rest, good iface)) from h _ node.interfaces rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : iv rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := ilaw rest
    simp only [hv, List.head?_nil] at hn
    unfold fictionet_engine_ip.routes.node_valid6_loop
    conv_lhs => simp [hn]
    simp [hv]
  | succ n ih =>
    intro rest hr
    rcases lawful_next ilaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · have hx := interface_valid6_spec ai av alaw acp pi pv plaw pvalid pcp kv node.router x
      change fictionet_engine_ip.routes.interface_valid6 ai acp pi pcp node.router x = ok (decide (good x)) at hx
      have hr' : (iv rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
      have hnext := ih rest' hr'
      unfold fictionet_engine_ip.routes.node_valid6_loop
      by_cases he : good x
      · rw [decide_eq_true he] at hx
        conv_lhs => simp [hn, hx]
        rw [hnext]
        simp [hv, ht, he]
      · rw [decide_eq_false he] at hx
        conv_lhs => simp [hn, hx]
        simp [hv, he]

theorem assigned6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pcp : core.marker.Copy P)
    (ki : table.Matches K K) (kcp : core.marker.Copy K)
    (ii : Source I (fictionet_engine_ip.routes.Interface6 A P K)) (iv : I → List (fictionet_engine_ip.routes.Interface6 A P K))
    (ilaw : Lawful ii iv) (icp : core.marker.Copy I) (interfaces : I) (address : U128) :
    fictionet_engine_ip.routes.assigned6 ai acp pi pcp ki kcp ii icp interfaces address =
      ok (decide (∃ iface ∈ iv interfaces,
        address ∈ av iface.unicast ++ av iface.anycast)) := by
  unfold fictionet_engine_ip.routes.assigned6
  suffices h : ∀ n (rest : I), (iv rest).length = n →
      fictionet_engine_ip.routes.assigned6_loop ai acp ii rest address =
        ok (decide (∃ iface ∈ iv rest, address ∈ av iface.unicast ++ av iface.anycast)) from
    h _ interfaces rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : iv rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := ilaw rest
    simp only [hv, List.head?_nil] at hn
    unfold fictionet_engine_ip.routes.assigned6_loop
    simp [hn, hv]
  | succ n ih =>
    intro rest hr
    rcases lawful_next ilaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · by_cases hx : address ∈ av x.unicast ++ av x.anycast
      · unfold fictionet_engine_ip.routes.assigned6_loop
        have hc := has6_spec ai av alaw acp x address
        rw [decide_eq_true hx] at hc
        conv_lhs => simp [hn, hc]
        rw [hv, decide_eq_true (show ∃ iface ∈ x :: xs,
          address ∈ av iface.unicast ++ av iface.anycast from ⟨x, by simp, hx⟩)]
      · have hr' : (iv rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
        unfold fictionet_engine_ip.routes.assigned6_loop
        have hc := has6_spec ai av alaw acp x address
        rw [decide_eq_false hx] at hc
        conv_lhs => simp [hn, hc]
        rw [ih rest' hr', ht, hv]
        congr 1
        apply decide_eq_decide.mpr
        simp only [List.mem_cons, exists_eq_or_imp, hx, false_or]

theorem owned6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pcp : core.marker.Copy P)
    (ki : table.Matches K K) (kv : K → Nat)
    (klaw : ∀ a b, ki.matches a b = ok (decide (kv a = kv b)))
    (kcp : core.marker.Copy K)
    (ii : Source I (fictionet_engine_ip.routes.Interface6 A P K)) (iv : I → List (fictionet_engine_ip.routes.Interface6 A P K))
    (ilaw : Lawful ii iv) (icp : core.marker.Copy I)
    (interfaces : I) (link : K) (address : U128) :
    fictionet_engine_ip.routes.owned6 ai acp pi pcp ki kcp ii icp interfaces link address =
      ok (decide (∃ iface ∈ iv interfaces,
        address ∈ av iface.unicast ++ av iface.anycast ∧
        (AddressesRoutes.classify (.v6 address.bv) = .linkLocal → kv iface.link = kv link))) := by
  unfold fictionet_engine_ip.routes.owned6
  simp only [classify6_spec, is_link_local_spec, bind_ok]
  suffices h : ∀ n (rest : I), (iv rest).length = n →
      fictionet_engine_ip.routes.owned6_loop ai acp ki ii rest link address
          (decide (AddressesRoutes.classify (.v6 address.bv) = .linkLocal)) =
        ok (decide (∃ iface ∈ iv rest,
          address ∈ av iface.unicast ++ av iface.anycast ∧
          (AddressesRoutes.classify (.v6 address.bv) = .linkLocal → kv iface.link = kv link))) from
    h _ interfaces rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : iv rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := ilaw rest
    simp only [hv, List.head?_nil] at hn
    unfold fictionet_engine_ip.routes.owned6_loop
    simp [hn, hv]
  | succ n ih =>
    intro rest hr
    rcases lawful_next ilaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · by_cases hx : address ∈ av x.unicast ++ av x.anycast ∧
          (AddressesRoutes.classify (.v6 address.bv) = .linkLocal → kv x.link = kv link)
      · have done : fictionet_engine_ip.routes.owned6_loop ai acp ki ii rest link address
            (decide (AddressesRoutes.classify (.v6 address.bv) = .linkLocal)) = ok true := by
          unfold fictionet_engine_ip.routes.owned6_loop
          simp only [hn, has6_spec ai av alaw, klaw, bind_ok]
          split_ifs <;> simp_all
        rw [done, hv]
        rw [decide_eq_true (show ∃ iface ∈ x :: xs,
          address ∈ av iface.unicast ++ av iface.anycast ∧
          (AddressesRoutes.classify (.v6 address.bv) = .linkLocal → kv iface.link = kv link)
          from ⟨x, by simp, hx⟩)]
      · have hr' : (iv rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
        have next : fictionet_engine_ip.routes.owned6_loop ai acp ki ii rest link address
            (decide (AddressesRoutes.classify (.v6 address.bv) = .linkLocal)) =
            fictionet_engine_ip.routes.owned6_loop ai acp ki ii rest' link address
            (decide (AddressesRoutes.classify (.v6 address.bv) = .linkLocal)) := by
          conv_lhs => unfold fictionet_engine_ip.routes.owned6_loop
          simp only [hn, has6_spec ai av alaw, klaw, bind_ok]
          split_ifs <;> simp_all
        rw [next, ih rest' hr', ht, hv]
        congr 1
        apply decide_eq_decide.mpr
        simp only [List.mem_cons, exists_eq_or_imp, hx, false_or]

theorem required6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pv : P → List fictionet_core.addresses.Prefix)
    (plaw : Lawful pi pv) (pvalid : ∀ s p, p ∈ pv s → Valid p)
    (pcp : core.marker.Copy P) (ki : table.Matches K K) (kv : K → Nat)
    (klaw : ∀ a b, ki.matches a b = ok (decide (kv a = kv b))) (kcp : core.marker.Copy K)
    (ii : Source I (fictionet_engine_ip.routes.Interface6 A P K)) (iv : I → List (fictionet_engine_ip.routes.Interface6 A P K))
    (ilaw : Lawful ii iv) (icp : core.marker.Copy I)
    (node : fictionet_engine_ip.routes.Node6 I) (arrival : fictionet_engine_ip.routes.Interface6 A P K) (address : U128) :
    fictionet_engine_ip.routes.required6 ai acp pi pcp ki kcp ii icp node arrival address =
      ok (decide (AddressesRoutes.Required6 (specNode av pv kv iv node)
        (specInterface av pv kv arrival) address.bv)) := by
  have hmem (items : List U128) :
      (∃ a ∈ items, a.bv = address.bv) ↔ address ∈ items :=
    List.mem_map.symm.trans (bv_mem_map address items)
  have hconv : AddressesRoutes.Required6 (specNode av pv kv iv node)
        (specInterface av pv kv arrival) address.bv ↔
      address ∈ av arrival.unicast ∨ address ∈ av arrival.anycast ∨ address.val = 1 ∨
      (∃ iface ∈ iv node.interfaces, address ∈ av iface.unicast ++ av iface.anycast ∧
        (AddressesRoutes.classify (.v6 address.bv) = .linkLocal → kv iface.link = kv arrival.link)) ∨
      AddressesRoutes.allNodes6 address.bv = true ∨ address ∈ av arrival.groups ∨
      (∃ item ∈ av arrival.unicast, address.bv = AddressesRoutes.solicitedNode6 item.bv) ∨
      (∃ item ∈ av arrival.anycast, address.bv = AddressesRoutes.solicitedNode6 item.bv) ∨
      (node.router = true ∧ (AddressesRoutes.allRouters6 address.bv = true ∨
        ∃ p ∈ pv arrival.router_subnets, AddressesRoutes.network (specPrefix p) = .v6 address.bv)) := by
    simp [AddressesRoutes.Required6, specNode, specInterface, List.mem_map, List.mem_append,
      hmem, or_and_right, exists_or, or_assoc]
  rw [(@decide_eq_decide _ _ inferInstance inferInstance).mpr hconv]
  clear hconv
  unfold fictionet_engine_ip.routes.required6
  simp only [holds6_spec ai av alaw, owned6_spec ai av alaw acp pi pcp ki kv klaw kcp ii iv ilaw,
    all_nodes6_spec, all_routers6_spec, solicits6_spec ai av alaw,
    subnet_router6_spec pi pv plaw pvalid, bind_ok, scalar_eq_iff]
  split_ifs <;> simp_all
  · have ho : ¬∃ iface ∈ iv node.interfaces,
        (address ∈ av iface.unicast ∨ address ∈ av iface.anycast) ∧
          (AddressesRoutes.classify (.v6 address.bv) = .linkLocal → kv iface.link = kv arrival.link) := by
      rintro ⟨iface, hi, ha, hl⟩
      have h : ∀ x ∈ iv node.interfaces,
          address ∈ av x.unicast ∨ address ∈ av x.anycast →
            AddressesRoutes.classify (.v6 address.bv) = .linkLocal ∧ kv x.link ≠ kv arrival.link := by
        assumption
      exact (h iface hi ha).2 (hl (h iface hi ha).1)
    have hu : ¬∃ item ∈ av arrival.unicast,
        address.bv = AddressesRoutes.solicitedNode6 item.bv := by
      rintro ⟨item, hi, he⟩
      have h : ∀ x ∈ av arrival.unicast, address.bv ≠ AddressesRoutes.solicitedNode6 x.bv := by
        assumption
      exact h item hi he
    have ha : ¬∃ item ∈ av arrival.anycast,
        address.bv = AddressesRoutes.solicitedNode6 item.bv := by
      rintro ⟨item, hi, he⟩
      have h : ∀ x ∈ av arrival.anycast, address.bv ≠ AddressesRoutes.solicitedNode6 x.bv := by
        assumption
      exact h item hi he
    rw [decide_eq_false ho, decide_eq_false hu, decide_eq_false ha]
    simp
  · intro iface hi ha
    have h : ∀ x ∈ iv node.interfaces,
        address ∈ av x.unicast ∨ address ∈ av x.anycast →
          AddressesRoutes.classify (.v6 address.bv) = .linkLocal ∧ kv x.link ≠ kv arrival.link := by
      assumption
    exact (h iface hi ha).1

theorem destined6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pv : P → List fictionet_core.addresses.Prefix)
    (plaw : Lawful pi pv) (pvalid : ∀ s p, p ∈ pv s → Valid p)
    (pcp : core.marker.Copy P) (ki : table.Matches K K) (kv : K → Nat)
    (klaw : ∀ a b, ki.matches a b = ok (decide (kv a = kv b))) (kcp : core.marker.Copy K)
    (ii : Source I (fictionet_engine_ip.routes.Interface6 A P K)) (iv : I → List (fictionet_engine_ip.routes.Interface6 A P K))
    (ilaw : Lawful ii iv) (icp : core.marker.Copy I)
    (node : fictionet_engine_ip.routes.Node6 I) (arrival : fictionet_engine_ip.routes.Interface6 A P K) (external : Bool)
    (destination : U128) :
    fictionet_engine_ip.routes.destined6 ai acp pi pcp ki kcp ii icp node arrival external destination =
      ok (decide (AddressesRoutes.Destined6 (specNode av pv kv iv node)
        (specInterface av pv kv arrival) external destination.bv)) := by
  obtain ⟨s, hs, hsv⟩ := scope6_spec destination
  unfold fictionet_engine_ip.routes.destined6 AddressesRoutes.Destined6
  simp only [classify6_spec, is_multicast_spec, hs,
    required6_spec ai av alaw acp pi pv plaw pvalid pcp ki kv klaw kcp ii iv ilaw,
    bind_ok, scalar_eq_iff, hsv, bv_toNat128]
  cases external <;> split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

theorem receive6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pv : P → List fictionet_core.addresses.Prefix)
    (plaw : Lawful pi pv) (pvalid : ∀ s p, p ∈ pv s → Valid p)
    (pcp : core.marker.Copy P) (ki : table.Matches K K) (kv : K → Nat)
    (klaw : ∀ a b, ki.matches a b = ok (decide (kv a = kv b))) (kcp : core.marker.Copy K)
    (ii : Source I (fictionet_engine_ip.routes.Interface6 A P K)) (iv : I → List (fictionet_engine_ip.routes.Interface6 A P K))
    (ilaw : Lawful ii iv) (icp : core.marker.Copy I)
    (node : fictionet_engine_ip.routes.Node6 I) (arrival : fictionet_engine_ip.routes.Interface6 A P K) (external : Bool)
    (source destination : U128) :
    ∃ deliver, fictionet_engine_ip.routes.receive6 ai acp pi pcp ki kcp ii icp node arrival external source destination =
      ok deliver ∧ AddressesRoutes.Receive6 (specNode av pv kv iv node)
        (specInterface av pv kv arrival) external source.bv destination.bv deliver := by
  have hd := destined6_spec ai av alaw acp pi pv plaw pvalid pcp ki kv klaw kcp ii iv ilaw
    icp node arrival external destination
  by_cases hdest : AddressesRoutes.Destined6 (specNode av pv kv iv node)
      (specInterface av pv kv arrival) external destination.bv
  · rw [decide_eq_true hdest] at hd
    by_cases hmc : AddressesRoutes.classify (.v6 source.bv) = .multicast
    · refine ⟨false, ?_, Or.inr (Or.inl hmc)⟩
      simp [fictionet_engine_ip.routes.receive6, hd, classify6_spec, is_multicast_spec, hmc]
    · by_cases hbad : external = true ∧ source.val = 1
      · refine ⟨false, ?_, Or.inr (Or.inr hbad)⟩
        rcases hbad with ⟨rfl, hs⟩
        simp [fictionet_engine_ip.routes.receive6, hd, classify6_spec, is_multicast_spec, hmc, scalar_eq_iff, hs]
      · refine ⟨true, ?_, hdest⟩
        simp only [fictionet_engine_ip.routes.receive6, hd, bind_ok, ↓reduceIte, classify6_spec,
          is_multicast_spec, decide_eq_false hmc, Bool.false_eq_true]
        cases external <;> simp [scalar_eq_iff] at hbad ⊢
        exact hbad
  · rw [decide_eq_false hdest] at hd
    refine ⟨false, ?_, Or.inl hdest⟩
    simp [fictionet_engine_ip.routes.receive6, hd]

theorem source_ok6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pv : P → List fictionet_core.addresses.Prefix) (pcp : core.marker.Copy P)
    (ki : table.Matches K K) (kv : K → Nat) (kcp : core.marker.Copy K)
    (ii : Source I (fictionet_engine_ip.routes.Interface6 A P K)) (iv : I → List (fictionet_engine_ip.routes.Interface6 A P K))
    (ilaw : Lawful ii iv) (icp : core.marker.Copy I)
    (node : fictionet_engine_ip.routes.Node6 I) (outside : Bool) (source : U128) :
    fictionet_engine_ip.routes.source_ok6 ai acp pi pcp ki kcp ii icp node outside source =
      ok (decide (((∃ iface ∈ (specNode av pv kv iv node).interfaces,
          source.bv ∈ iface.unicast ++ iface.anycast) ∨ source.val = 0 ∨
          (outside = false ∧ source.val = 1)) ∧
        AddressesRoutes.classify (.v6 source.bv) ≠ .multicast ∧
        (outside = true → source.val ≠ 1))) := by
  have hmem (items : List U128) :
      (∃ a ∈ items, a.bv = source.bv) ↔ source ∈ items :=
    List.mem_map.symm.trans (bv_mem_map source items)
  have hown : (∃ iface ∈ (specNode av pv kv iv node).interfaces,
      source.bv ∈ iface.unicast ++ iface.anycast) ↔
      ∃ iface ∈ iv node.interfaces, source ∈ av iface.unicast ++ av iface.anycast := by
    simp [specNode, specInterface, List.mem_append, hmem]
  have hassigned := assigned6_spec ai av alaw acp pi pcp ki kcp ii iv ilaw icp node.interfaces source
  have hwhole :
      (((∃ iface ∈ (specNode av pv kv iv node).interfaces, source.bv ∈ iface.unicast ++ iface.anycast) ∨
          source.val = 0 ∨ (outside = false ∧ source.val = 1)) ∧
        AddressesRoutes.classify (.v6 source.bv) ≠ .multicast ∧ (outside = true → source.val ≠ 1)) ↔
      (((∃ iface ∈ iv node.interfaces, source ∈ av iface.unicast ++ av iface.anycast) ∨
          source.val = 0 ∨ (outside = false ∧ source.val = 1)) ∧
        AddressesRoutes.classify (.v6 source.bv) ≠ .multicast ∧ (outside = true → source.val ≠ 1)) := by
    rw [hown]
  rw [(@decide_eq_decide _ _ inferInstance inferInstance).mpr hwhole]
  unfold fictionet_engine_ip.routes.source_ok6
  simp only [hassigned, classify6_spec, is_multicast_spec, bind_ok, scalar_eq_iff]
  clear hown hwhole hassigned
  cases outside <;> split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

theorem destination_ok6_spec (outside : Bool) (destination : U128) :
    fictionet_engine_ip.routes.destination_ok6 outside destination =
      ok (decide (destination.val ≠ 0 ∧ (outside = true → destination.val ≠ 1) ∧
        (AddressesRoutes.classify (.v6 destination.bv) = .multicast →
          AddressesRoutes.scope6 destination.bv ≠ 0 ∧ destination.val / 2 ^ 119 % 2 = 0 ∧
          (AddressesRoutes.scope6 destination.bv = 1 → outside = false)))) := by
  obtain ⟨s, hs, hsv⟩ := scope6_spec destination
  obtain ⟨i, hi, hiv⟩ := shr128_val destination 119#i32 (by decide) (by decide)
  have hm : (i &&& 1#u128).val = destination.val / 2 ^ 119 % 2 := by
    rw [land_mod i 1#u128 1 rfl, hiv]; rfl
  unfold fictionet_engine_ip.routes.destination_ok6
  simp only [classify6_spec, is_multicast_spec, hs, hi, bind_ok, lift, bne_eq,
    scalar_eq_iff, hsv, hm]
  cases outside <;> split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

theorem may_send6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P fictionet_core.addresses.Prefix) (pv : P → List fictionet_core.addresses.Prefix) (pcp : core.marker.Copy P)
    (ki : table.Matches K K) (kv : K → Nat) (kcp : core.marker.Copy K)
    (ii : Source I (fictionet_engine_ip.routes.Interface6 A P K)) (iv : I → List (fictionet_engine_ip.routes.Interface6 A P K))
    (ilaw : Lawful ii iv) (icp : core.marker.Copy I)
    (node : fictionet_engine_ip.routes.Node6 I) (outside : Bool) (source destination : U128) :
    fictionet_engine_ip.routes.may_send6 ai acp pi pcp ki kcp ii icp node outside source destination =
      ok (decide (AddressesRoutes.MaySend6 (specNode av pv kv iv node)
        outside source.bv destination.bv)) := by
  unfold fictionet_engine_ip.routes.may_send6
  rw [source_ok6_spec ai av alaw acp pi pv pcp ki kv kcp ii iv ilaw,
    destination_ok6_spec]
  simp only [bind_ok, AddressesRoutes.MaySend6, bv_toNat128]
  cases outside <;> split_ifs <;> simp_all
  rename_i hrule
  intro hown hclass _ hsource _
  exact (hsource (hrule hown hclass)).elim

end RoutesNode6
