import NetProofs.Lemmas.Calls.ShownList
import StackProofs.Effect.InterfaceLists

/-! # The addresses and the routes a user reads are the stack's -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

variable {p : PublicProfile} {n : NetOf p} {dev : p.D}

/-- `Net::ip_addrs` is one `ip_addrs` of the stack, and the user reads the
stack's own list. -/
theorem ip_addrs {shown : Slice addresses.Cidr} (ran : fictionet_net.net.Net.ip_addrs p.tcp p.udp p.link.mem p.ip.mem n = ok shown) :
    ∃ below, Leaves (before := stateOf n dev) (one (.readIpAddrs shown below)) (stateOf n dev) :=
  ⟨ran, rfl⟩

/-- The routes a list holds. -/
private def routes_held (list : fictionet_net.iface.types.RouteList) :
    List fictionet_net.iface.types.Route := list.view.val.take list.len.val

private theorem routes_pushed (list : fictionet_net.iface.types.RouteList) (entry : fictionet_net.iface.types.Route)
    (room : (routes_held list).length < 8) :
    ∃ took next, fictionet_net.iface.types.RouteList.push list entry = ok (took, next) ∧
      routes_held next = routes_held list ++ [entry] := by
  have below : list.len.val < 8 := by
    simp only [routes_held, List.length_take, Array.property] at room; scalar_tac
  obtain ⟨view, wrote, holds⟩ := write_place list.view list.len entry (by simpa using below)
  have next_len : (core.num.Usize.saturating_add list.len 1#usize).val = list.len.val + 1 := by
    rw [core.num.Usize.saturating_add_val_eq]
    scalar_tac
  refine ⟨.Ok (), { len := core.num.Usize.saturating_add list.len 1#usize, view }, ?_, ?_⟩
  · simp only [fictionet_net.iface.types.RouteList.push, fictionet_net.iface.types.IFACE_MAX_ROUTE_COUNT,
      IpGiven.route_count]
    rw [ite_eq_right (by scalar_tac), wrote]
    simp [lift]
  · simp only [routes_held, next_len, holds]

/-- `Net::routes` is one `routes` of the stack. Read as a slice, as a user
reads it, the list holds every one of the stack's routes, in order. -/
theorem routes {list : fictionet_net.iface.types.RouteList} (ran : fictionet_net.net.Net.routes p.tcp p.udp p.link.mem p.ip.mem n = ok list) :
    ∃ given shown below, Leaves (before := stateOf n dev) (one (.readRoutes given below)) (stateOf n dev) ∧
      fictionet_net.iface.types.RouteList.Insts.CoreOpsDerefDerefSliceRoute.deref list = ok shown ∧
      shown.val = given.val.map shownRoute := by
  simp only [fictionet_net.net.Net.routes, fictionet_net.iface.InterfaceOf.routes] at ran
  obtain ⟨empty, made, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨given, asked, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨iter, started, ran⟩ := Counted.bind_ok_inv ran
  have none_yet : routes_held empty = [] := by
    simp only [fictionet_net.iface.types.RouteList.new] at made
    obtain ⟨_, _, made⟩ := Counted.bind_ok_inv made
    obtain ⟨_, _, made⟩ := Counted.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    simp [routes_held]
  obtain rfl := Library.ok_inj started
  obtain ⟨full, looped, holds⟩ := push_loop routes_held shownRoute 8 fictionet_net.iface.InterfaceOf.routes_loop
    fictionet_net.iface.types.RouteList.push
    (fun iter rest list stop => by rw [fictionet_net.iface.InterfaceOf.routes_loop, stop]; simp)
    (fun iter rest list entry took next step run => by
      rw [fictionet_net.iface.InterfaceOf.routes_loop, step]
      simp [route_of_eq, run])
    routes_pushed ⟨given, 0⟩ empty (by
      simpa [none_yet] using StackEffect.interface_routes_within asked)
  obtain rfl := Library.ok_inj (looped.symm.trans ran)
  obtain ⟨shown, read, places⟩ := read_places full.view (core.cmp.impls.OrdUsize.min full.len 8#usize)
    (by simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac)
  refine ⟨given, shown, asked, rfl, ?_, ?_⟩
  · simp only [fictionet_net.iface.types.RouteList.Insts.CoreOpsDerefDerefSliceRoute.deref, lift, Std.bind_ok]
    rw [show Slice.len (Array.to_slice full.view) = 8#usize from by apply UScalar.eq_of_val_eq; simp, read]
    simp only [Std.bind_ok, core.option.Option.unwrap_or]
  · rw [none_yet, List.nil_append, List.drop_zero] at holds
    rw [places, ← holds, routes_held, List.take_eq_take_iff]
    simp [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac

end NetCalls
