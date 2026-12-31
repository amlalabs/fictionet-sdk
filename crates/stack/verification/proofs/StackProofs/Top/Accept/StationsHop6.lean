import IpLayer.Top.HeaderHop6
import IpLayer.Top.Runs.DefaultsPassed
import StackProofs.Top.Accept.NoticesCrossed
import StackProofs.Top.Accept.RoutesInForce
import StackProofs.Top.Accept.StationsNextHop6
import StackProofs.Top.Glue.PollDeadlineIp

/-! # The first hop of an IPv6 packet of a transport

IP answers a transport with a header for the hop that the clause `StationsRight6` asks for (`PublicReached.hop6_right`): the
default routes before the one in use were given up for a reason that Link's record has, and the router without a route is the one
that Link named last. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerHost IpLayerTop IpLayerSend StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {clock : Int} {now : U64} {octets : Std.Array U8 16#usize} {r : given.GivenRoute} {its : routes.Route6}

/-- A default route that leads there still, and that IP gave up, is one whose router did not answer. -/
private theorem GivenUp6.silent {told : List FictionetSpec.Ip.Host.Whole.Below} {latest : Nat} (gone : GivenUp6 told latest its)
    (by_ : latest ≤ now.val) (soon : now.val < U64.max) (is : now.val = clock.toNat / 1000) (row : IpGiven.row6 r = some its)
    (zero : r.cidr.length.val = 0) (leads : LeadsTo clock (.V6 octets) r) :
    .unreachable (FictionetSpec.Ip.natBytes 16 its.gateway.val) true ∈ told := by
  refine gone.resolve_left fun dead => ?_
  obtain ⟨_, same, fits⟩ := (leads6_iff soon is octets r).mp leads
  cases row.symm.trans same
  simp only [route6MatchesAt, Bool.and_eq_true, decide_eq_true_eq] at fits
  refine of_decide_eq_false dead ⟨?_, fits.1.2, by_.trans_lt fits.1.1.1⟩
  rw [(row6_reads row).1]
  exact UScalar.eq_of_val_eq zero

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}
  {request : fictionet_interface_datagrams.IpSend U32 Unit} {head : layer.Header (fictionet_interface_packets.Frame U32)}
  {sa da : Std.Array U8 16#usize} {failed : addresses.Address → Prop} {listed : Nat → Prop}

/-- **The hop in the header that IP gives a transport** is the destination, the router of the program's list, or the router that
Link named last. -/
theorem _root_.StackGlue.Poll.PublicReached.hop6_right (reached : PublicReached p state m)
    (clear : state.ifaceState.changed = false)
    (rise : TimesRise (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) m.ipLog)
    (latest : (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).latest m.ipLog ≤ now.val)
    (soon : now.val < U64.max) (is : now.val = clock.toNat / 1000)
    (timed : HasRoutes state.ifaceState.stack.ip → state.ifaceState.stack.ip.host.now.val = now.val)
    (from_ : request.source = .V6 sa) (to_ : request.destination = .V6 da)
    (ran : fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip.host request = ok (.Now head))
    (alone : (core.num.U128.from_be_bytes da).val / 2 ^ 120 ≠ 255)
    (silent : ∀ via : Std.Array U8 16#usize, .unreachable (via.val.map _root_.Link.ofWire) true ∈
      m.linkLog.flatMap (LinkLayerForm.linkConfigRfc m.base.linkCfg).up → failed (.V6 via))
    (last : ∀ hop : U128, LinkLayerNdRecv.lastRouter (m.linkLog.flatMap (LinkLayerForm.linkConfigRfc m.base.linkCfg).up) =
      some (FictionetSpec.Ip.natBytes 16 hop.val) → listed hop.val) :
    ∃ hop : U128, head.requested.next_hop = .V6 (core.num.U128.to_be_bytes hop) ∧
      NextHop6 (heldBy state.ifaceState.cx.asked true) state.ifaceState.cx.given_routes.list failed listed clock (.V6 da)
        hop.val := by
  obtain ⟨⟨_, _, _, _, _, _, at_⟩, -⟩ := reached.ipRel
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨⟨hop, goes, there⟩, -⟩ := at_.inv.routed.header_now_hop6 reads from_ to_ ran
  refine ⟨hop, there, ?_⟩
  obtain ⟨config, addresses, tried⟩ := at_.inv.routed.reads6 reads
  obtain ⟨configured, live, gateway⟩ := reached.lower.routes6_in_force clear
  have rows := (congrArg Prod.snd at_.tables).symm.trans live
  dsimp only at rows
  have valid := reached.lower.held.context.valid6
  rw [IpAdmissionView.nextHop6, config, addresses, tried, ← at_.routes6Eq, IpEvolvedState.tried6, at_.inv.six.default, rows,
    gateway] at goes
  have near := straight6_iff at_.inv.six (configured ▸ fun c there => Nat.le_of_not_lt fun long => valid c there (.inl long))
    (core.num.U128.from_be_bytes da)
  rw [configured] at near
  refine nextHop6_right rfl rfl ((List.length_take_le' _ _).trans (by simp)) (is ▸ soon) near (fun some_ => ?_)
    (fun r its row inside zero leads => ?_) (fun some_ => ?_) alone goes
  · exact (timed (.of_routes6 (mt triedRoutes6_eq_nil.mp (live ▸ some_)))).trans is
  · obtain ⟨i, before, here⟩ := List.mem_take_iff_getElem.mp inside
    have gone := defaults6_passed at_.runs.runsAny i (by omega) its (by rw [rows]; exact List.getElem?_eq_some_iff.mpr ⟨_, here⟩)
    have told := silent_crossed reached (GivenUp6.silent gone latest soon is row zero leads)
    obtain ⟨⟨_ | _, _⟩, _ | via, _⟩ := r <;> cases row
    replace told :
      _root_.Link.Calls.Up.unreachable (FictionetSpec.Ip.natBytes 16 (core.num.U128.from_be_bytes via).val) true ∈ _ := told
    rw [IpLayerWire.u128_from_be_bytes_wire] at told
    exact silent _ told
  · refine last _ ((router_crossed reached rise).symm.trans ?_)
    rw [← router6_told rfl at_.runs.runsAny, at_.inv.six.router, IpLayerSend.routerOf, ite_eq_right some_]

/-- To a group the hop is the group. -/
theorem _root_.StackGlue.Poll.PublicReached.hop6_group (reached : PublicReached p state m) (from_ : request.source = .V6 sa)
    (to_ : request.destination = .V6 da)
    (ran : fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip.host request = ok (.Now head))
    (group : (core.num.U128.from_be_bytes da).val / 2 ^ 120 = 255) : head.requested.next_hop = .V6 da := by
  obtain ⟨⟨_, _, _, _, _, _, at_⟩, -⟩ := reached.ipRel
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨⟨hop, goes, there⟩, -⟩ := at_.inv.routed.header_now_hop6 reads from_ to_ ran
  rw [IpAdmissionView.nextHop6, hop6Of, ite_eq_left (.inl group)] at goes
  cases goes
  rw [there, AddressOctets.u128_from_be_bytes_inj _ _ (AddressOctets.u128_from_to _)]

#print axioms PublicReached.hop6_right

end StackAccept
