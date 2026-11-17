module
public import RoutesNode6
import all RoutesNode6

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core RoutesBasic RoutesAddress RoutesNode6

namespace RoutesNode6

variable {A P K I : Type}

def specInterface (av : A → List U128) (pv : P → List routes.Prefix)
    (kv : K → Nat) (iface : routes.Interface6 A P K) : AddressesRoutes.Interface6 where
  physical := iface.physical
  loopback := iface.loopback
  link := kv iface.link
  unicast := (av iface.unicast).map UScalar.bv
  anycast := (av iface.anycast).map UScalar.bv
  groups := (av iface.groups).map UScalar.bv
  routerSubnets := (pv iface.router_subnets).map specPrefix

def specNode (av : A → List U128) (pv : P → List routes.Prefix) (kv : K → Nat)
    (iv : I → List (routes.Interface6 A P K)) (node : routes.Node6 I) : AddressesRoutes.Node6 where
  router := node.router
  interfaces := (iv node.interfaces).map (specInterface av pv kv)

abbrev CodeInterface := routes.Interface6 (List (BitVec 128)) (List AddressesRoutes.Prefix) Nat

def codeInterface (iface : AddressesRoutes.Interface6) : CodeInterface where
  physical := iface.physical
  loopback := iface.loopback
  link := iface.link
  unicast := iface.unicast
  anycast := iface.anycast
  groups := iface.groups
  router_subnets := iface.routerSubnets

def codeNode (node : AddressesRoutes.Node6) : routes.Node6 (List AddressesRoutes.Interface6) where
  router := node.router
  interfaces := node.interfaces

def addressSource : Source (List (BitVec 128)) U128 := listSource (fun a => ⟨a⟩)

def prefixSource : Source (List AddressesRoutes.Prefix) routes.Prefix := listSource codePrefix

def interfaceSource : Source (List AddressesRoutes.Interface6) CodeInterface := listSource codeInterface

def linkMatches : table.Matches Nat Nat where
  «matches» a b := ok (decide (a = b))

theorem addressSource_lawful : Lawful addressSource (List.map (fun a => ⟨a⟩)) :=
  listSource_lawful _

theorem prefixSource_lawful : Lawful prefixSource (List.map codePrefix) :=
  listSource_lawful _

theorem interfaceSource_lawful : Lawful interfaceSource (List.map codeInterface) :=
  listSource_lawful _

theorem prefixSource_valid (items : List AddressesRoutes.Prefix) (p : routes.Prefix)
    (h : p ∈ items.map codePrefix) : Valid p := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
  exact codePrefix_valid q

@[simp] theorem specInterface_codeInterface (iface : AddressesRoutes.Interface6) :
    specInterface (List.map (fun a => ⟨a⟩)) (List.map codePrefix) id (codeInterface iface) = iface := by
  cases iface
  simp [specInterface, codeInterface, List.map_map, Function.comp_def]

@[simp] theorem specNode_codeNode (node : AddressesRoutes.Node6) :
    specNode (List.map (fun a => ⟨a⟩)) (List.map codePrefix) id (List.map codeInterface)
      (codeNode node) = node := by
  cases node
  simp [specNode, codeNode, List.map_map, Function.comp_def]
  exact List.map_id'' specInterface_codeInterface _

theorem bv_mem_map (address : U128) (items : List U128) :
    address.bv ∈ items.map UScalar.bv ↔ address ∈ items := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    have : x = address := by cases x; cases address; simp_all
    simpa [this] using hx
  · intro h; exact List.mem_map_of_mem h

theorem mem_bv_map (address : BitVec 128) (items : List U128) :
    address ∈ items.map UScalar.bv ↔ (⟨address⟩ : U128) ∈ items :=
  bv_mem_map ⟨address⟩ items

theorem holds6_spec (inst : Source A U128) (view : A → List U128) (hlaw : Lawful inst view)
    (cp : core.marker.Copy A) (list : A) (address : U128) :
    routes.holds6 inst cp list address = ok (decide (address ∈ view list)) := by
  unfold routes.holds6
  suffices h : ∀ n (rest : A), (view rest).length = n →
      routes.holds6_loop inst rest address = ok (decide (address ∈ view rest)) from h _ list rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : view rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := hlaw rest
    simp only [hv, List.head?_nil] at hn
    unfold routes.holds6_loop
    rw [loop_done (y := false) (by simp [routes.holds6_loop.body, hn]), hv]
    simp
  | succ n ih =>
    intro rest hr
    rcases lawful_next hlaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · by_cases hx : x = address
      · unfold routes.holds6_loop
        rw [loop_done (y := true) (by simp [routes.holds6_loop.body, hn, hx]), hv, hx]
        simp
      · have hr' : (view rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
        unfold routes.holds6_loop
        rw [loop_cont (x' := rest') (by simp [routes.holds6_loop.body, hn, hx])]
        have h := ih rest' hr'
        unfold routes.holds6_loop at h
        rw [h, ht, hv]
        simp [Ne.symm hx]

theorem has6_spec (inst : Source A U128) (view : A → List U128) (hlaw : Lawful inst view)
    (cp : core.marker.Copy A) (iface : routes.Interface6 A P K) (address : U128) :
    routes.has6 inst cp iface address =
      ok (decide (address ∈ view iface.unicast ++ view iface.anycast)) := by
  unfold routes.has6
  simp only [holds6_spec inst view hlaw, bind_ok, List.mem_append]
  split_ifs <;> simp_all

theorem solicits6_spec (inst : Source A U128) (view : A → List U128) (hlaw : Lawful inst view)
    (cp : core.marker.Copy A) (list : A) (address : U128) :
    routes.solicits6 inst cp list address =
      ok (decide (∃ item ∈ view list, address.bv = AddressesRoutes.solicitedNode6 item.bv)) := by
  unfold routes.solicits6
  suffices h : ∀ n (rest : A), (view rest).length = n →
      routes.solicits6_loop inst rest address =
        ok (decide (∃ item ∈ view rest, address.bv = AddressesRoutes.solicitedNode6 item.bv)) from
    h _ list rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : view rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := hlaw rest
    simp only [hv, List.head?_nil] at hn
    unfold routes.solicits6_loop
    rw [loop_done (y := false) (by simp [routes.solicits6_loop.body, hn]), hv]
    simp
  | succ n ih =>
    intro rest hr
    rcases lawful_next hlaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · have he : (⟨AddressesRoutes.solicitedNode6 x.bv⟩ : U128) = address ↔
          address.bv = AddressesRoutes.solicitedNode6 x.bv := by
        constructor
        · intro h; rw [← h]
        · intro h; cases address; simp_all
      by_cases hx : address.bv = AddressesRoutes.solicitedNode6 x.bv
      · unfold routes.solicits6_loop
        rw [loop_done (y := true) (by
          simp [routes.solicits6_loop.body, hn, solicited_node6_spec, he, hx]), hv]
        simp [hx]
      · have hr' : (view rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
        unfold routes.solicits6_loop
        rw [loop_cont (x' := rest') (by
          simp [routes.solicits6_loop.body, hn, solicited_node6_spec, he, hx])]
        have h := ih rest' hr'
        unfold routes.solicits6_loop at h
        rw [h, ht, hv]
        simp [hx]

theorem has_link_local6_spec (inst : Source A U128) (view : A → List U128)
    (hlaw : Lawful inst view) (cp : core.marker.Copy A) (list : A) :
    routes.has_link_local6 inst cp list =
      ok (decide (∃ item ∈ view list, AddressesRoutes.classify (.v6 item.bv) = .linkLocal)) := by
  unfold routes.has_link_local6
  suffices h : ∀ n (rest : A), (view rest).length = n →
      routes.has_link_local6_loop inst rest =
        ok (decide (∃ item ∈ view rest, AddressesRoutes.classify (.v6 item.bv) = .linkLocal)) from
    h _ list rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : view rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := hlaw rest
    simp only [hv, List.head?_nil] at hn
    unfold routes.has_link_local6_loop
    rw [loop_done (y := false) (by simp [routes.has_link_local6_loop.body, hn]), hv]
    simp
  | succ n ih =>
    intro rest hr
    rcases lawful_next hlaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · by_cases hx : AddressesRoutes.classify (.v6 x.bv) = .linkLocal
      · unfold routes.has_link_local6_loop
        rw [loop_done (y := true) (by
          simp [routes.has_link_local6_loop.body, hn, classify6_spec, is_link_local_spec, hx]), hv]
        simp [hx]
      · have hr' : (view rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
        unfold routes.has_link_local6_loop
        rw [loop_cont (x' := rest') (by
          simp [routes.has_link_local6_loop.body, hn, classify6_spec, is_link_local_spec, hx])]
        have h := ih rest' hr'
        unfold routes.has_link_local6_loop at h
        rw [h, ht, hv]
        simp [hx]

theorem empty_spec {T : Type} (inst : Source A T) (view : A → List T)
    (hlaw : Lawful inst view) (cp : core.marker.Copy A) (list : A) :
    routes.empty inst cp list = ok (view list).isEmpty := by
  obtain ⟨rest, hn, _⟩ := hlaw list
  unfold routes.empty
  rw [hn]
  cases view list <;> simp

theorem groups_valid6_spec (inst : Source A U128) (view : A → List U128)
    (hlaw : Lawful inst view) (cp : core.marker.Copy A) (list : A) :
    routes.groups_valid6 inst cp list =
      ok (decide (∀ item ∈ view list, AddressesRoutes.MulticastAssignment6 item.bv)) := by
  unfold routes.groups_valid6
  suffices h : ∀ n (rest : A), (view rest).length = n →
      routes.groups_valid6_loop inst rest =
        ok (decide (∀ item ∈ view rest, AddressesRoutes.MulticastAssignment6 item.bv)) from
    h _ list rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : view rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := hlaw rest
    simp only [hv, List.head?_nil] at hn
    unfold routes.groups_valid6_loop
    rw [loop_done (y := true) (by simp [routes.groups_valid6_loop.body, hn]), hv]
    simp
  | succ n ih =>
    intro rest hr
    rcases lawful_next hlaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · by_cases hx : AddressesRoutes.MulticastAssignment6 x.bv
      · have hr' : (view rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
        unfold routes.groups_valid6_loop
        rw [loop_cont (x' := rest') (by
          have hc := multicast_assignment6_spec x
          rw [decide_eq_true hx] at hc
          simp [routes.groups_valid6_loop.body, hn, hc])]
        have h := ih rest' hr'
        unfold routes.groups_valid6_loop at h
        rw [h, ht, hv]
        congr 1
        apply decide_eq_decide.mpr
        rw [List.forall_mem_cons]
        exact ⟨fun h => ⟨hx, h⟩, And.right⟩
      · unfold routes.groups_valid6_loop
        rw [loop_done (y := false) (by
          have hc := multicast_assignment6_spec x
          rw [decide_eq_false hx] at hc
          simp [routes.groups_valid6_loop.body, hn, hc]), hv]
        rw [decide_eq_false (fun h => hx (h x (by simp)))]

theorem assignments_valid6_spec (inst : Source A U128) (view : A → List U128)
    (hlaw : Lawful inst view) (cp : core.marker.Copy A) (list : A)
    (physical : Bool) (groups : A) :
    routes.assignments_valid6 inst cp list physical groups =
      ok (decide (∀ item ∈ view list, AddressesRoutes.Assignable6 physical item.bv ∧
        (⟨AddressesRoutes.solicitedNode6 item.bv⟩ : U128) ∈ view groups)) := by
  unfold routes.assignments_valid6
  suffices h : ∀ n (rest : A), (view rest).length = n →
      routes.assignments_valid6_loop inst cp rest physical groups =
        ok (decide (∀ item ∈ view rest, AddressesRoutes.Assignable6 physical item.bv ∧
          (⟨AddressesRoutes.solicitedNode6 item.bv⟩ : U128) ∈ view groups)) from h _ list rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : view rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := hlaw rest
    simp only [hv, List.head?_nil] at hn
    unfold routes.assignments_valid6_loop
    rw [loop_done (y := true) (by simp [routes.assignments_valid6_loop.body, hn]), hv]
    simp
  | succ n ih =>
    intro rest hr
    rcases lawful_next hlaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · by_cases hx : AddressesRoutes.Assignable6 physical x.bv ∧
          (⟨AddressesRoutes.solicitedNode6 x.bv⟩ : U128) ∈ view groups
      · have hr' : (view rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
        unfold routes.assignments_valid6_loop
        rw [loop_cont (x' := rest') (by
          have hc := assignable6_spec physical x
          rw [decide_eq_true hx.1] at hc
          simp [routes.assignments_valid6_loop.body, hn, hc,
            solicited_node6_spec, holds6_spec inst view hlaw, hx.2])]
        have h := ih rest' hr'
        unfold routes.assignments_valid6_loop at h
        rw [h, ht, hv]
        congr 1
        apply decide_eq_decide.mpr
        rw [List.forall_mem_cons]
        exact ⟨fun h => ⟨hx, h⟩, And.right⟩
      · unfold routes.assignments_valid6_loop
        rw [loop_done (y := false) (by
          have hc := assignable6_spec physical x
          by_cases ha : AddressesRoutes.Assignable6 physical x.bv
          · have hm : (⟨AddressesRoutes.solicitedNode6 x.bv⟩ : U128) ∉ view groups :=
              fun h => hx ⟨ha, h⟩
            rw [decide_eq_true ha] at hc
            simp [routes.assignments_valid6_loop.body, hn, hc,
              solicited_node6_spec, holds6_spec inst view hlaw, hm]
          · rw [decide_eq_false ha] at hc
            simp [routes.assignments_valid6_loop.body, hn, hc]), hv]
        rw [decide_eq_false (fun h => hx (h x (by simp)))]

theorem subnet_router6_spec (inst : Source P routes.Prefix) (view : P → List routes.Prefix)
    (hlaw : Lawful inst view) (hvalid : ∀ s p, p ∈ view s → Valid p)
    (cp : core.marker.Copy P) (list : P) (address : U128) :
    routes.subnet_router6 inst cp list address =
      ok (decide (∃ p ∈ view list, AddressesRoutes.network (specPrefix p) = .v6 address.bv)) := by
  unfold routes.subnet_router6
  suffices h : ∀ n (rest : P), (view rest).length = n →
      routes.subnet_router6_loop inst rest address =
        ok (decide (∃ p ∈ view rest, AddressesRoutes.network (specPrefix p) = .v6 address.bv)) from
    h _ list rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : view rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := hlaw rest
    simp only [hv, List.head?_nil] at hn
    unfold routes.subnet_router6_loop
    rw [loop_done (y := false) (by simp [routes.subnet_router6_loop.body, hn]), hv]
    simp
  | succ n ih =>
    intro rest hr
    rcases lawful_next hlaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · have hxvalid := hvalid rest x (by simp [hv])
      have hr' : (view rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
      have hnext := ih rest' hr'
      unfold routes.subnet_router6_loop at hnext ⊢
      cases he : AddressesRoutes.network (specPrefix x) with
      | v4 b =>
        rw [loop_cont (x' := rest') (by
          simp [routes.subnet_router6_loop.body, hn, network_spec x hxvalid, he, codeAddr])]
        rw [hnext, ht, hv]
        simp [he]
      | v6 b =>
        have hb : (⟨b⟩ : U128) = address ↔ b = address.bv := by
          cases address; simp
        by_cases heq : b = address.bv
        · rw [loop_done (y := true) (by
            simp [routes.subnet_router6_loop.body, hn, network_spec x hxvalid, he, codeAddr, heq]), hv]
          simp [he, heq]
        · rw [loop_cont (x' := rest') (by
            simp [routes.subnet_router6_loop.body, hn, network_spec x hxvalid, he, codeAddr, hb, heq])]
          rw [hnext, ht, hv]
          simp [he, heq]

theorem subnets_valid6_spec (ai : Source A U128) (av : A → List U128)
    (alaw : Lawful ai av) (acp : core.marker.Copy A)
    (pi : Source P routes.Prefix) (pv : P → List routes.Prefix)
    (plaw : Lawful pi pv) (pvalid : ∀ s p, p ∈ pv s → Valid p)
    (pcp : core.marker.Copy P) (list : P) (anycast : A) :
    routes.subnets_valid6 ai acp pi pcp list anycast =
      ok (decide (∀ p ∈ pv list, ∃ a ∈ av anycast,
        AddressesRoutes.network (specPrefix p) = .v6 a.bv)) := by
  unfold routes.subnets_valid6
  suffices h : ∀ n (rest : P), (pv rest).length = n →
      routes.subnets_valid6_loop ai acp pi rest anycast =
        ok (decide (∀ p ∈ pv rest, ∃ a ∈ av anycast,
          AddressesRoutes.network (specPrefix p) = .v6 a.bv)) from h _ list rfl
  intro n
  induction n with
  | zero =>
    intro rest hr
    have hv : pv rest = [] := List.length_eq_zero_iff.mp hr
    obtain ⟨rest', hn, _⟩ := plaw rest
    simp only [hv, List.head?_nil] at hn
    unfold routes.subnets_valid6_loop
    rw [loop_done (y := true) (by simp [routes.subnets_valid6_loop.body, hn]), hv]
    simp
  | succ n ih =>
    intro rest hr
    rcases lawful_next plaw rest with ⟨hv, _⟩ | ⟨x, xs, rest', hv, hn, ht⟩
    · rw [hv] at hr; cases hr
    · have hxvalid := pvalid rest x (by simp [hv])
      have hr' : (pv rest').length = n := by rw [ht]; rw [hv] at hr; simpa using hr
      have hnext := ih rest' hr'
      unfold routes.subnets_valid6_loop at hnext ⊢
      cases he : AddressesRoutes.network (specPrefix x) with
      | v4 b =>
        rw [loop_done (y := false) (by
          simp [routes.subnets_valid6_loop.body, hn, network_spec x hxvalid, he, codeAddr]), hv]
        simp [he]
      | v6 b =>
        have hb : (∃ a ∈ av anycast, b = a.bv) ↔ (⟨b⟩ : U128) ∈ av anycast := by
          rw [← bv_mem_map ⟨b⟩]
          simp only [List.mem_map]
          constructor <;> rintro ⟨a, ha, he⟩ <;> exact ⟨a, ha, he.symm⟩
        by_cases hmem : (⟨b⟩ : U128) ∈ av anycast
        · rw [loop_cont (x' := rest') (by
            simp [routes.subnets_valid6_loop.body, hn, network_spec x hxvalid, he, codeAddr,
              holds6_spec ai av alaw, hmem])]
          rw [hnext, ht, hv]
          simp [he, hb, hmem]
        · rw [loop_done (y := false) (by
            simp [routes.subnets_valid6_loop.body, hn, network_spec x hxvalid, he, codeAddr,
              holds6_spec ai av alaw, hmem]), hv]
          simp [he, hb, hmem]

end RoutesNode6
