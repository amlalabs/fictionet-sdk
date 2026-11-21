module
public import RoutesAddress
import all RoutesAddress
@[expose] public section

/-! # IPv4 host and router decisions

One theorem per translated function of the IPv4 part of
`engines/ip/src/routes.rs`: `holds4`, `this_network4`, `broadcast4`,
`broadcast_source4`, `may_send4`, `destined4`, `receive4`,
`must_send_direct4` and `may_forward4`, each for every input and every
lawful source of addresses.

`specHost view host` is the spec's `Host4` a translated host stands for: the
addresses its three sources yield and its send form.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core
open RoutesBasic RoutesAddress

namespace RoutesHost4

export RoutesFacts (class_beq limited_iff)

variable {L : Type}

/-- The spec host a translated host stands for, reading its lists through `view`. -/
def specHost (view : L → List U32) (host : fictionet_engine_ip.routes.Host4 L) : AddressesRoutes.Host4 where
  own := (view host.own).map UScalar.bv
  directedBroadcast := (view host.broadcast).map UScalar.bv
  groups := (view host.groups).map UScalar.bv
  zeroFormSend := host.zero_form_send

theorem contains_map_bv (l : List U32) (x : U32) :
    (l.map UScalar.bv).contains x.bv = decide (x ∈ l) := by
  have inj : ∀ y : U32, y.bv = x.bv ↔ y = x := fun y =>
    ⟨fun h => by cases y; cases x; simp_all, fun h => h ▸ rfl⟩
  simp [List.mem_map, inj]

theorem bv_eq_zero_iff (x : U32) : x.bv = 0#32 ↔ x = 0#u32 := by
  rw [scalar_eq_iff]
  constructor
  · intro h; show x.bv.toNat = 0; rw [h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; exact h

/-! ## One theorem per translated function -/

theorem holds4_spec (inst : Source L U32) (view : L → List U32) (hlaw : Lawful inst view)
    (copy : core.marker.Copy L) (l : L) (w : U32) :
    fictionet_engine_ip.routes.holds4 inst copy l w = ok (decide (w ∈ view l)) := by
  unfold fictionet_engine_ip.routes.holds4
  suffices h : ∀ n (r : L), (view r).length = n →
      fictionet_engine_ip.routes.holds4_loop inst r w = ok (decide (w ∈ view r)) from h _ l rfl
  intro n
  induction n with
  | zero =>
    intro r hr
    have hnil : view r = [] := List.length_eq_zero_iff.mp hr
    rcases lawful_next hlaw r with ⟨_, r', hn⟩ | ⟨x, xs, r', hv, _, _⟩
    · unfold fictionet_engine_ip.routes.holds4_loop
      simp [hn, hnil]
    · rw [hnil] at hv; cases hv
  | succ n ih =>
    intro r hr
    rcases lawful_next hlaw r with ⟨hnil, _⟩ | ⟨x, xs, r', hv, hn, hrest⟩
    · rw [hnil] at hr; cases hr
    · by_cases hx : x = w
      · unfold fictionet_engine_ip.routes.holds4_loop
        simp [hn, hx, hv]
      · have hxs : (view r').length = n := by rw [hrest]; rw [hv] at hr; simpa using hr
        unfold fictionet_engine_ip.routes.holds4_loop
        conv_lhs => simp [hn, hx]
        rw [ih r' hxs, hrest, hv]
        simp [Ne.symm hx]

theorem bv_eq_zero (x : U32) : (x.bv == 0#32) = decide (x = 0#u32) := by
  by_cases h : x = 0#u32 <;> simp [h, bv_eq_zero_iff]

theorem bne_zero (x : U32) : (x != 0#u32) = !decide (x = 0#u32) := by
  by_cases h : x = 0#u32
  · subst h; rfl
  · simp [bne, h]

theorem this_network4_spec (a : U32) :
    fictionet_engine_ip.routes.this_network4 a = ok (AddressesRoutes.thisNetwork4 a.bv) := by
  unfold fictionet_engine_ip.routes.this_network4 AddressesRoutes.thisNetwork4
  rw [shr32_24]
  have hn : a.val < 2 ^ 32 := by scalar_tac
  simp only [bind_ok, mk32_eq _ (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
  have e : (0#u32 : U32).val = 0 := rfl
  have t : a.bv.toNat = a.val := rfl
  simp only [e, t]
  by_cases h : a.val < 16777216 <;> simp [h]

theorem broadcast4_spec (inst : Source L U32) (view : L → List U32) (hlaw : Lawful inst view)
    (copy : core.marker.Copy L) (host : fictionet_engine_ip.routes.Host4 L) (a : U32) :
    fictionet_engine_ip.routes.broadcast4 inst copy host a = ok (AddressesRoutes.broadcast4 (specHost view host) a.bv) := by
  unfold fictionet_engine_ip.routes.broadcast4 AddressesRoutes.broadcast4
  rw [holds4_spec inst view hlaw]
  have hc : (specHost view host).directedBroadcast.contains a.bv = decide (a ∈ view host.broadcast) :=
    contains_map_bv _ _
  rw [hc]
  split
  · rename_i h
    have : a.bv.toNat = 0xffffffff := by rw [h]; rfl
    have hb : (AddressesRoutes.classify (.v4 a.bv) == .limitedBroadcast) = true :=
      beq_iff_eq.mpr ((limited_iff a.bv).mpr this)
    rw [hb, Bool.true_or]
  · rename_i h
    have : ¬ a.bv.toNat = 0xffffffff := fun e => h (UScalar.eq_of_val_eq e)
    have hb : (AddressesRoutes.classify (.v4 a.bv) == .limitedBroadcast) = false :=
      beq_eq_false_iff_ne.mpr (fun e => this ((limited_iff a.bv).mp e))
    rw [hb, Bool.false_or]

theorem broadcast_source4_spec (inst : Source L U32) (view : L → List U32)
    (hlaw : Lawful inst view) (copy : core.marker.Copy L) (host : fictionet_engine_ip.routes.Host4 L) (a : U32) :
    fictionet_engine_ip.routes.broadcast_source4 inst copy host a =
      ok (AddressesRoutes.broadcastSource4 (specHost view host) a.bv) := by
  unfold fictionet_engine_ip.routes.broadcast_source4 AddressesRoutes.broadcastSource4
  rw [broadcast4_spec inst view hlaw]
  have : (a.bv != 0#32) = !decide (a = 0#u32) := by rw [bne, bv_eq_zero]
  rw [this]
  by_cases h : a = 0#u32
  · simp only [h, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and]
  · simp only [h, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]

theorem zero_send4_spec (view : L → List U32) (host : fictionet_engine_ip.routes.Host4 L) (a : U32) :
    fictionet_engine_ip.routes.zero_send4 host a = ok (AddressesRoutes.zeroBroadcastSend4 (specHost view host) a.bv) := by
  unfold fictionet_engine_ip.routes.zero_send4 AddressesRoutes.zeroBroadcastSend4
  rw [bne_zero, bv_eq_zero]
  by_cases h : a = 0#u32
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    rfl
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Bool.false_and]

theorem source_ok4_spec (inst : Source L U32) (view : L → List U32) (hlaw : Lawful inst view)
    (copy : core.marker.Copy L) (host : fictionet_engine_ip.routes.Host4 L) (initializing : Bool) (source : U32) :
    fictionet_engine_ip.routes.source_ok4 inst copy host initializing source =
      ok (decide ((((specHost view host).own.contains source.bv = true ∧
          AddressesRoutes.thisNetwork4 source.bv = false) ∨
        (initializing = true ∧ AddressesRoutes.thisNetwork4 source.bv = true)) ∧
        AddressesRoutes.broadcastSource4 (specHost view host) source.bv = false ∧
        AddressesRoutes.classify (.v4 source.bv) ≠ .multicast)) := by
  unfold fictionet_engine_ip.routes.source_ok4
  have hown : (specHost view host).own.contains source.bv = decide (source ∈ view host.own) :=
    contains_map_bv _ _
  rw [hown, this_network4_spec]
  cases ht : AddressesRoutes.thisNetwork4 source.bv <;>
    simp [holds4_spec inst view hlaw, broadcast_source4_spec inst view hlaw, classify4_spec,
      is_multicast_spec] <;>
    split_ifs <;> simp_all

theorem destination_ok4_spec (view : L → List U32) (host : fictionet_engine_ip.routes.Host4 L) (destination : U32) :
    fictionet_engine_ip.routes.destination_ok4 host destination =
      ok (decide (AddressesRoutes.thisNetwork4 destination.bv = false ∨
        AddressesRoutes.zeroBroadcastSend4 (specHost view host) destination.bv = true)) := by
  unfold fictionet_engine_ip.routes.destination_ok4
  rw [this_network4_spec]
  cases AddressesRoutes.thisNetwork4 destination.bv <;> simp [zero_send4_spec view]

theorem stays_ok4_spec (outside : Bool) (source destination : U32) :
    fictionet_engine_ip.routes.stays_ok4 outside source destination =
      ok (decide (outside = true → AddressesRoutes.classify (.v4 source.bv) ≠ .loopback ∧
        AddressesRoutes.classify (.v4 destination.bv) ≠ .loopback)) := by
  unfold fictionet_engine_ip.routes.stays_ok4
  cases outside <;> simp [classify4_spec, is_loopback_spec]
  split_ifs <;> simp_all

theorem link_ok4_spec (inst : Source L U32) (view : L → List U32) (hlaw : Lawful inst view)
    (copy : core.marker.Copy L) (host : fictionet_engine_ip.routes.Host4 L) (linkBroadcast : Bool) (destination : U32) :
    fictionet_engine_ip.routes.link_ok4 inst copy host linkBroadcast destination =
      ok (decide (linkBroadcast = true →
        AddressesRoutes.broadcast4 (specHost view host) destination.bv = true ∨
        AddressesRoutes.zeroBroadcastSend4 (specHost view host) destination.bv = true ∨
        AddressesRoutes.classify (.v4 destination.bv) = .multicast)) := by
  unfold fictionet_engine_ip.routes.link_ok4
  cases linkBroadcast <;>
    simp [broadcast4_spec inst view hlaw, zero_send4_spec view, classify4_spec,
      is_multicast_spec]
  split_ifs <;> simp_all

theorem may_send4_spec (inst : Source L U32) (view : L → List U32) (hlaw : Lawful inst view)
    (copy : core.marker.Copy L) (host : fictionet_engine_ip.routes.Host4 L) (initializing outside linkBroadcast : Bool)
    (source destination : U32) :
    fictionet_engine_ip.routes.may_send4 inst copy host initializing outside linkBroadcast source destination =
      ok (decide (AddressesRoutes.MaySend4 (specHost view host) initializing outside linkBroadcast
        source.bv destination.bv)) := by
  unfold fictionet_engine_ip.routes.may_send4
  rw [source_ok4_spec inst view hlaw, destination_ok4_spec view, stays_ok4_spec,
    link_ok4_spec inst view hlaw]
  simp only [bind_ok, AddressesRoutes.MaySend4]
  split_ifs <;> simp_all

theorem destined4_spec (inst : Source L U32) (view : L → List U32) (hlaw : Lawful inst view)
    (copy : core.marker.Copy L) (host : fictionet_engine_ip.routes.Host4 L) (external : Bool) (destination : U32) :
    fictionet_engine_ip.routes.destined4 inst copy host external destination =
      ok (decide (AddressesRoutes.Destined4 (specHost view host) external destination.bv)) := by
  unfold fictionet_engine_ip.routes.destined4
  simp only [holds4_spec inst view hlaw, broadcast4_spec inst view hlaw, classify4_spec,
    is_multicast_spec, is_loopback_spec, bind_ok]
  have hown : (specHost view host).own.contains destination.bv =
      decide (destination ∈ view host.own) := contains_map_bv _ _
  have hgr : (specHost view host).groups.contains destination.bv =
      decide (destination ∈ view host.groups) := contains_map_bv _ _
  simp only [AddressesRoutes.Destined4, hown, hgr]
  split_ifs <;> simp_all

theorem receive4_spec (inst : Source L U32) (view : L → List U32) (hlaw : Lawful inst view)
    (copy : core.marker.Copy L) (host : fictionet_engine_ip.routes.Host4 L) (external : Bool) (source destination : U32) :
    ∃ deliver, fictionet_engine_ip.routes.receive4 inst copy host external source destination = ok deliver ∧
      AddressesRoutes.Receive4 (specHost view host) external source.bv destination.bv deliver := by
  refine ⟨_, ?_, rfl⟩
  unfold fictionet_engine_ip.routes.receive4
  simp only [destined4_spec inst view hlaw, broadcast_source4_spec inst view hlaw, classify4_spec,
    is_multicast_spec, is_loopback_spec, bind_ok]
  split_ifs <;> simp_all

theorem must_send_direct4_spec (source destination : U32) :
    fictionet_engine_ip.routes.must_send_direct4 source destination =
      ok (AddressesRoutes.MustSendDirect4 source.bv destination.bv) := by
  unfold fictionet_engine_ip.routes.must_send_direct4 AddressesRoutes.MustSendDirect4
  simp only [classify4_spec, is_link_local_spec, bind_ok, class_beq]
  split_ifs <;> simp_all

theorem may_forward4_spec (source destination : U32) :
    fictionet_engine_ip.routes.may_forward4 source destination =
      ok (decide (AddressesRoutes.MayForward4 source.bv destination.bv)) := by
  unfold fictionet_engine_ip.routes.may_forward4
  simp only [must_send_direct4_spec, classify4_spec, is_loopback_spec, is_limited_broadcast_spec,
    bind_ok]
  simp only [AddressesRoutes.MayForward4]
  split_ifs <;> simp_all

end RoutesHost4
