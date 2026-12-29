import FictionetRouter.Groups.interface_Port
import FictionetRouter.Groups.interface_at_mut
import FictionetRouter.Groups.interface_waiting
import FictionetRouter.Groups.interface_Used_impl_device_mtu
import FictionetRouter.Groups.interface_Used_mtu
import FictionetRouter.Groups.interface_Used_next_poll
import FictionetLayerLink.Groups.Link_mtu_for
import LinkLayer.Effect.Wake

/-! # Effect lemmas for port accessors and metadata

Totality and frame lemmas for `interface::at`, `interface::at_mut`,
`interface::waiting`, `Used::device_mtu`, `Used::mtu`, and `Used::next_poll`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

/-- `interface::at` returns the `Used` entry at `port`, or `none` when out of bounds or unused. -/
theorem at_ok {D : Type _} (ports : Slice (interface.Port D)) (port : Usize) :
    interface.at ports port = ok ((ports.val[port.val]?).bind (·.used)) := by
  unfold interface.at
  by_cases hge : port ≥ Slice.len ports
  · simp only [hge, ↓reduceIte]
    have hnone : ports.val[port.val]? = none := List.getElem?_eq_none (by scalar_tac)
    simp [hnone]
  · simp only [hge, ↓reduceIte]
    have hlt : port.val < ports.length := by scalar_tac
    have hidx : Slice.index_usize ports port = ok ports.val[port.val] := by
      simp [Slice.index_usize, hlt]
    simp only [hidx, Std.bind_ok, List.getElem?_eq_getElem hlt, Option.bind_some]
    cases (ports.val[port.val]).used <;> simp

/-- `interface::at_mut` always succeeds, returns the current `Used` entry, and its write-back
preserves the slice length, updates index `port`, and leaves every other port unchanged. -/
theorem at_mut_ok {D : Type _} (ports : Slice (interface.Port D)) (port : Usize) :
    ∃ cur back, interface.at_mut ports port = ok (cur, back) ∧
      cur = (ports.val[port.val]?).bind (·.used) ∧
      ∀ next : Option (interface.Used D), (back next).length = ports.length ∧
        (back next).val[port.val]? =
          (ports.val[port.val]?).map (fun p => match p.used with
            | none => ⟨none⟩
            | some u => ⟨some (next.getD u)⟩) ∧
        ∀ j, j ≠ port.val → (back next).val[j]? = ports.val[j]? := by
  unfold interface.at_mut
  by_cases hge : port ≥ Slice.len ports
  · simp only [hge, ↓reduceIte]
    have hnone : ports.val[port.val]? = none := List.getElem?_eq_none (by scalar_tac)
    exact ⟨none, fun _ => ports, rfl, by simp [hnone],
      fun _ => ⟨rfl, by simp [hnone], fun _ _ => rfl⟩⟩
  · simp only [hge, ↓reduceIte]
    have hlt : port.val < ports.length := by scalar_tac
    obtain ⟨p, bmut, hmut, hp, hback⟩ :
        ∃ p bmut, Slice.index_mut_usize ports port = ok (p, bmut) ∧
          p = ports.val[port.val] ∧
          ∀ q, (bmut q).length = ports.length ∧
            (bmut q).val[port.val]? = some q ∧
            ∀ j, j ≠ port.val → (bmut q).val[j]? = ports.val[j]? := by
      refine ⟨ports.val[port.val], fun q => ports.set port q, ?_, rfl, ?_⟩
      · simp [Slice.index_mut_usize, Slice.index_usize, hlt]
      · intro q
        refine ⟨by simp [Slice.set, Slice.length], ?_, ?_⟩
        · simp [Slice.set, Slice.setAtNat, List.getElem?_set_self hlt]
        · intro j hne
          simp [Slice.set, Slice.setAtNat, List.getElem?_set_ne (Ne.symm hne)]
    simp only [hmut, Std.bind_ok]
    cases hu : p.used with
    | none =>
      refine ⟨none, fun _ => bmut ⟨none⟩, ?_, ?_, fun _ => ?_⟩
      · change (match p.used with | none => _ | some used => _) = _
        simp only [hu]
      · simp [List.getElem?_eq_getElem hlt, ← hp, hu]
      · obtain ⟨hlen, hself, hne⟩ := hback ⟨none⟩
        exact ⟨hlen, by rw [hself, List.getElem?_eq_getElem hlt, ← hp]; simp [hu], hne⟩
    | some used =>
      refine ⟨some used, fun o => bmut ⟨some (match o with | some u1 => u1 | none => used)⟩,
        ?_, ?_, fun o => ?_⟩
      · change (match p.used with | none => _ | some used => _) = _
        simp only [hu, ok.injEq, Prod.mk.injEq, true_and]
        funext o
        cases o <;> rfl
      · simp [List.getElem?_eq_getElem hlt, ← hp, hu]
      · obtain ⟨hlen, hself, hne⟩ := hback ⟨some (match o with | some u1 => u1 | none => used)⟩
        refine ⟨hlen, ?_, hne⟩
        rw [hself, List.getElem?_eq_getElem hlt, ← hp]
        cases o <;> simp [hu]

/-- `interface::waiting` always succeeds and returns the port's waiting count (or 0). -/
theorem waiting_ok {D : Type _} (ports : Slice (interface.Port D)) (port : Usize) :
    ∃ n, interface.waiting ports port = ok n ∧
      n = match (ports.val[port.val]?).bind (·.used) with
          | none => 0#usize
          | some used => used.waiting := by
  unfold interface.waiting
  rw [at_ok]
  simp only [Std.bind_ok]
  cases (ports.val[port.val]?).bind (·.used) <;> exact ⟨_, rfl, rfl⟩

/-- `Used::device_mtu` always returns `self.device_mtu`. -/
theorem device_mtu_ok {D : Type _} (self : interface.Used D) :
    interface.Used.impl.device_mtu self = ok self.device_mtu :=
  rfl

/-- `Used::mtu` always returns the IPv4 device MTU or IPv6 link MTU. -/
theorem mtu_ok {D : Type _} (self : interface.Used D)
    (hop : fictionet_core.addresses.Address) :
    interface.Used.mtu self hop = ok (match hop with
      | .V4 _ => self.link.device_mtu
      | .V6 _ => self.link.nd.link_mtu) := by
  unfold interface.Used.mtu fictionet_layer_link.Link.mtu_for
  cases hop <;> rfl

/-- `Used::next_poll` always returns a deadline (0 when `has_more`, else `min wake link.wake`). -/
theorem next_poll_ok {D : Type _} (self : interface.Used D) :
    ∃ t, interface.Used.next_poll self = ok t ∧
      (self.has_more = true → t = 0#u64) ∧
      (self.has_more = false → t.val ≤ self.wake.val) := by
  unfold interface.Used.next_poll
  cases hm : self.has_more with
  | true => exact ⟨0#u64, rfl, fun _ => rfl, fun h => by cases h⟩
  | false =>
    obtain ⟨w, hw, _⟩ := LinkEffect.wake_effect
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      self.link
    simp only [hw, Std.bind_ok]
    refine ⟨core.cmp.impls.OrdU64.min self.wake w, rfl, (fun h => by cases h), fun _ => ?_⟩
    simp only [core.cmp.impls.OrdU64.min]
    split <;> scalar_tac

end RouterProofs.Effect.Interface
