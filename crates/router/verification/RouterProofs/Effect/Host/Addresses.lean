import FictionetRouter.Groups.host_Router_addresses_loop0
import FictionetRouterCounted.host_Router_addresses_loop0
import RouterProofs.Effect.Host.List
import RouterAcceptance.Native

/-! # Totality and device independence of `host::Router::addresses`

`host.Router.addresses` returns without panicking whenever `Table.default_port`,
`portRoom.all` and every used port's `Used.own` return, and makes no device call
(`RouterAccept.Alone`). -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Host

theorem addresses_loop0_ok {D : Type} (list : host.List) (ports : Slice (interface.Port D))
    (port : Usize) (hlen : list.len.val ≤ 8)
    (hown : ∀ p ∈ ports.val, ∀ used, p.used = some used → ∃ own, interface.Used.impl.own used = ok own) :
    ∃ r, host.Router.addresses_loop0 list ports port = ok r := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing list port with
  | _ k ih =>
    subst hk
    rw [host.Router.addresses_loop0.eq_def]
    by_cases hlt : port < Slice.len ports
    · rw [ite_eq_left hlt]
      have hportLt : port.val < ports.length := by
        have h1 : port.val < (Slice.len ports).val := hlt
        have h2 : (Slice.len ports).val = ports.length := by simp [Slice.len]
        omega
      obtain ⟨p, hp, hpeq⟩ := Library.ok_of_spec (Slice.index_usize_spec ports port hportLt)
      rw [hp, Std.bind_ok]
      cases hused : p.used with
      | none =>
        obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) hlt
        simp only [hport1, Std.bind_ok]
        exact ih (ports.length - port1.val) (by omega) list port1 hlen rfl
      | some used =>
        have hmem : p ∈ ports.val := by rw [hpeq]; exact List.getElem_mem hportLt
        obtain ⟨r, list1, hadd, hlen1⟩ := list_add_all_ok list used hlen (hown p hmem used hused)
        simp only [hadd, Std.bind_ok]
        cases r with
        | Ok u =>
          obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) hlt
          obtain ⟨res, hih⟩ := ih (ports.length - port1.val) (by omega) list1 port1 hlen1 rfl
          exact ⟨res, by simp [core.result.Result.Insts.CoreOpsTry.branch, hport1, hih]⟩
        | Err e =>
          exact ⟨.Err e, by
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]⟩
    · rw [ite_eq_right hlt]
      exact ⟨.Ok list, rfl⟩

theorem addresses_loop1_ok {D : Type} (list : host.List) (ports : Slice (interface.Port D))
    (port : Usize) (hlen : list.len.val ≤ 8)
    (hown : ∀ p ∈ ports.val, ∀ used, p.used = some used → ∃ own, interface.Used.impl.own used = ok own) :
    ∃ r, host.Router.addresses_loop1 list ports port = ok r := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing list port with
  | _ k ih =>
    subst hk
    rw [host.Router.addresses_loop1.eq_def]
    by_cases hlt : port < Slice.len ports
    · rw [ite_eq_left hlt]
      have hportLt : port.val < ports.length := by
        have h1 : port.val < (Slice.len ports).val := hlt
        have h2 : (Slice.len ports).val = ports.length := by simp [Slice.len]
        omega
      obtain ⟨p, hp, hpeq⟩ := Library.ok_of_spec (Slice.index_usize_spec ports port hportLt)
      rw [hp, Std.bind_ok]
      cases hused : p.used with
      | none =>
        obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) hlt
        simp only [hport1, Std.bind_ok]
        exact ih (ports.length - port1.val) (by omega) list port1 hlen rfl
      | some used =>
        have hmem : p ∈ ports.val := by rw [hpeq]; exact List.getElem_mem hportLt
        obtain ⟨r, list1, hadd, hlen1⟩ := list_add_all_ok list used hlen (hown p hmem used hused)
        simp only [hadd, Std.bind_ok]
        cases r with
        | Ok u =>
          obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port (Slice.len ports) hlt
          obtain ⟨res, hih⟩ := ih (ports.length - port1.val) (by omega) list1 port1 hlen1 rfl
          exact ⟨res, by simp [core.result.Result.Insts.CoreOpsTry.branch, hport1, hih]⟩
        | Err e =>
          exact ⟨.Err e, by
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]⟩
    · rw [ite_eq_right hlt]
      exact ⟨.Ok list, rfl⟩

theorem addresses_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R)
    (hdef : ∃ o, table.Table.default_port portRoom routeRoom self.table = ok o ∧
      ∀ used, o = some used → ∃ own, interface.Used.impl.own used = ok own)
    (hports : ∃ s, portRoom.all self.table.ports = ok s ∧
      ∀ p ∈ s.val, ∀ used, p.used = some used → ∃ own, interface.Used.impl.own used = ok own) :
    ∃ r, host.Router.addresses portRoom routeRoom slotRoom rule dev self = ok r := by
  unfold host.Router.addresses
  obtain ⟨o, ho, hownDef⟩ := hdef
  obtain ⟨s, hs, hownPorts⟩ := hports
  simp only [ho, Std.bind_ok]
  let emptyList : host.List :=
    { cidrs := Array.repeat 8#usize fictionet_core.addresses.Cidr.ANY_V4, len := 0#usize }
  have hlen0 : emptyList.len.val ≤ 8 := by simp [emptyList]
  cases o with
  | none =>
    rw [hs, Std.bind_ok]
    exact addresses_loop0_ok emptyList s 0#usize hlen0 hownPorts
  | some used =>
    dsimp only
    obtain ⟨r, list, hadd, hlen⟩ := list_add_all_ok emptyList used hlen0 (hownDef used rfl)
    dsimp only [emptyList] at hadd
    simp only [hadd, Std.bind_ok, Std.uncurry_apply_pair]
    cases r with
    | Ok u =>
      obtain ⟨res, hloop⟩ := addresses_loop1_ok list s 0#usize hlen hownPorts
      exact ⟨res, by simp [core.result.Result.Insts.CoreOpsTry.branch, hs, hloop]⟩
    | Err e =>
      exact ⟨.Err e, by
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]⟩

theorem addresses_alone {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R)
    {r : RouterAccept.Answer host.List} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.host.Router.addresses portRoom routeRoom slotRoom rule d0 self).run = ok (r, steps)) :
    RouterAccept.Alone (Counted.host.Router.addresses portRoom routeRoom slotRoom rule · self) r steps := by
  intro any
  unfold Counted.host.Router.addresses at h ⊢
  exact h

end RouterProofs.Effect.Host
