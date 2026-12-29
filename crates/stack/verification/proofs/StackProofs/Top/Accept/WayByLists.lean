import IpLayer.Top.Given.Split
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Accept.RoutesInForce
import StackProofs.Top.Glue.PollReaches

/-! # The way `reaches` finds comes from the addresses and routes given -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The IPv4 network of the prefix has `dst`. -/
def InPrefix (cidr : addresses.Cidr) (dst : Nat) : Prop :=
  isV6 cidr.address = false ∧ Shares false (valueOf cidr.address, cidr.length.val) dst

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- A row of the table that leads to `dst`, or the default gateway, is a route given with `dst` in its network. -/
private theorem route_of_router {cx : iface.context.Context} {selected : Option U32} {dst hop : U32} {now : U64}
    (soon : now.val < U64.max)
    (chosen : LongestPrefixRoute4 ((rowsOf (routingOf cx)).map toSpecRoute4) dst.bv now.val (selected.map UScalar.bv))
    (router : selected = some hop ∨ selected = none ∧ (routingOf cx).gateway4 = hop ∧ hop ≠ 0#u32) :
    ∃ r ∈ cx.given_routes.list, InPrefix r.cidr dst.val := by
  have clock : ((now.val * 1000 : Nat) : Int).toNat / 1000 = now.val := by omega
  rw [← clock] at soon chosen
  obtain ⟨r, there, leads, -⟩ :=
    best_router ((List.length_take_le' ..).trans_eq (Array.length_eq _)) soon chosen router
  exact ⟨r, there, leads.1, leads.2.2.2.2.2⟩

/-- An address IP shows with `dst` in its network is one the program gave. -/
private theorem given_of_shown {cx : iface.context.Context} (held : AddressesHeld cx) {c : Cidr4}
    (shown : c ∈ requested4 cx.addressing) {dst : Nat} (shares : Shares false (c.address.val, c.«prefix».val) dst) :
    ∃ given ∈ cx.given_addrs.list, InPrefix given dst := by
  obtain ⟨_, _, _, _, split, live, -⟩ := IpGiven.given_addrs_split_spec cx.given_addrs
  cases Library.ok_inj (held.asGiven.symm.trans split)
  rw [requested4, live] at shown
  obtain ⟨⟨address, len⟩, there, is⟩ := List.mem_filterMap.mp shown
  cases address <;> cases is
  exact ⟨_, there, rfl, shares⟩

/-- **A way between two IPv4 addresses**, when no routes wait for a poll: an end is link-local, the remote is no
station's address, or it is in the network of an address or of a route that was given. -/
theorem way_by_lists (reached : PublicReached p state m) (clear : state.ifaceState.changed = false)
    {source remote : Std.Array U8 4#usize}
    (way : Stack.reaches p.link.mem state.ifaceState.stack (.V4 source) (.V4 remote) = ok true) :
    let src := (core.num.U32.from_be_bytes source).val
    let dst := (core.num.U32.from_be_bytes remote).val
    (src / 2 ^ 16 = 0xa9fe ∨ dst / 2 ^ 16 = 0xa9fe) ∨ (dst = 0 ∨ dst = 2 ^ 32 - 1 ∨ dst / 2 ^ 28 = 14) ∨
      (∃ c ∈ state.ifaceState.cx.given_addrs.list, InPrefix c dst) ∨
      ∃ r ∈ state.ifaceState.cx.given_routes.list, InPrefix r.cidr dst := by
  intro src dst
  have lower := reached.lower
  have held := lower.held.context
  obtain ⟨addrs, rows, gateway⟩ := lower.routes_in_force clear
  replace addrs : (ipHostView state.ifaceState.stack.ip.host).addresses4 = requested4 state.ifaceState.cx.addressing := by
    simpa [ipHostView, tablesView, liveAddrs4] using addrs
  replace rows : (ipHostView state.ifaceState.stack.ip.host).routes4 = rowsOf (routingOf state.ifaceState.cx) := by
    simpa [ipHostView, tablesView, liveRoutes4] using rows
  replace gateway : (ipHostView state.ifaceState.stack.ip.host).config.gateway4 = (routingOf state.ifaceState.cx).gateway4 :=
    gateway
  have found := Library.ok_inj ((reached.reaches_eq _ _).symm.trans way)
  have table (now : U64) (address : U32) :=
    selectRoute4_longest_of_mem (order := (ipHostView state.ifaceState.stack.ip.host).tried4) (rows := rowsOf (routingOf state.ifaceState.cx))
      (fun _ => mem_triedOrder.trans (by rw [rows])) address now
  have network {c : Cidr4} (inside : c ∈ (ipHostView state.ifaceState.stack.ip.host).addresses4)
      (shares : Shares false (c.address.val, c.«prefix».val) dst) := given_of_shown held (addrs ▸ inside) shares
  have sizes : ∀ e ∈ (ipHostView state.ifaceState.stack.ip.host).addresses4, e.«prefix».val ≤ 32 :=
    fun e inside => Nat.not_lt.mp fun long => held.valid e (addrs ▸ inside) (.inl long)
  simp only [reachesOf, IpAdmissionView.reaches4, Bool.or_eq_true, Bool.and_eq_true] at found
  rcases found with (⟨takes, taken⟩ | direct) | routed
  · simp only [takenDirect4, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, onNet4, List.any_eq_true] at taken
    rcases taken.2 with same | ⟨c, inside, net⟩
    · obtain ⟨hop, selected, -⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp takes).2
      have row := table (ipHostView state.ifaceState.stack.ip.host).stored (core.num.U32.from_be_bytes remote)
      rw [same] at selected
      have soon : (ipHostView state.ifaceState.stack.ip.host).stored.val < U64.max := by
        rw [selected] at row
        obtain ⟨_, listed, ⟨now, -⟩, -⟩ := row
        obtain ⟨route, -, rfl⟩ := List.mem_map.mp listed
        exact Nat.lt_of_lt_of_le now (by change route.expires_at.val ≤ _; scalar_tac)
      exact .inr (.inr (.inr (route_of_router soon row (.inl selected))))
    · exact .inr (.inr (.inl (network inside ((same_network4_iff _ _ _ (sizes c inside)).mp net).symm)))
  · rcases (direct_iff sizes _ _).mp direct with (near | near | ⟨_, there, -, shares⟩) | none_ |
      (all | link | ⟨_, there, -, shares, -⟩) | group
    · exact .inl (.inl near)
    · exact .inl (.inr near)
    · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp there
      exact .inr (.inr (.inl (network inside shares)))
    · exact .inr (.inl (.inl none_))
    · exact .inr (.inl (.inr (.inl all)))
    · exact .inl (.inr (by omega))
    · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp there
      exact .inr (.inr (.inl (network inside shares)))
    · exact .inr (.inl (.inr (.inr group)))
  · have most : state.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := lower.maxTime
    have soon : state.ifaceState.stack.last_now.val < U64.max := by
      rw [max_instant_ms_val] at most
      scalar_tac
    have row := table state.ifaceState.stack.last_now (core.num.U32.from_be_bytes remote)
    refine .inr (.inr (.inr ?_))
    cases selected : selectRoute4 (ipHostView state.ifaceState.stack.ip.host).tried4 (core.num.U32.from_be_bytes remote)
        state.ifaceState.stack.last_now with
    | some hop => exact route_of_router soon row (.inl selected)
    | none =>
      refine route_of_router soon row (.inr ⟨selected, rfl, fun zero => ?_⟩)
      rw [selected, staticOrDefault4, ite_eq_left (gateway.trans zero)] at routed
      cases routed

#print axioms way_by_lists

end StackAccept
