import IpLayer.Top.Wrap
import IpLayer.Top.Admission.TakesLocal
import IpLayer.Top.FrameGone
import IpLayer.Top.LocalCall
import IpLayer.Top.PrepareOwes
import IpLayer.Top.ReasmKept
import IpLayer.Top.RoutesClock
import IpLayer.Top.SendKeepsRouting
import IpLayer.Top.WaitsInside
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativeCacheClock
import StackProofs.Top.Glue.IpClockFrame
import StackProofs.Top.Glue.PollNetTraceIpOwnCalls
import StackProofs.Top.Glue.PollTcpSentIpWrapFields

/-! # What IP owes only gets less while the stack sends

IP comes to owe a message by a packet that arrives and by a reassembly that ends. A send on the link is neither: while no
reassembly is due, each call of it leaves the messages owed or takes the first ones away, and keeps the routing
(`OwesAt.calls`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerExpire IpLayerHost IpLayerMoves IpLayerQueue IpLayerTop
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {tick : U64} {frames : List StackBoundary.Frame} {a b : StackIp im}

/-- IP owes `frames` at the time `tick`: no reassembly is due, and while it owes any, a host with routes reads them at that time. -/
structure OwesAt (tick : U64) (frames : List StackBoundary.Frame) (ip : StackIp im) : Prop where
  owes : Owes (ipMem im) ip.host.icmp frames
  clock : ip.host.now.val ≤ tick.val
  routes : frames ≠ [] → HasRoutes ip → ip.host.now.val = tick.val
  payload : ip.host.payload_max.2.val ≤ 65535
  later : tick.val < ip.reasm.earliest.val

theorem OwesAt.small (at_ : OwesAt tick frames a) : tick.val < U64.max := by have := at_.later; scalar_tac

theorem OwesAt.routesAt (at_ : OwesAt tick frames a) (some_ : frames ≠ []) : RoutesAt (ipMem im) a tick := by
  refine .of_clock fun view reads => ?_
  by_cases live : HasRoutes a
  · exact .inr (reads.stored.trans (UScalar.eq_of_val_eq (at_.routes some_ live)))
  · obtain ⟨none4, none6⟩ := not_or.mp live
    obtain ⟨_, _, is4⟩ := reads.routes4
    obtain ⟨_, _, is6⟩ := reads.routes6
    exact .inl (by simp [is4, is6, not_not.mp none4, not_not.mp none6])

/-- A call that keeps the routing and the reassemblies, and whose clock does not pass `tick`. -/
private theorem OwesAt.next {left : List StackBoundary.Frame} (at_ : OwesAt tick frames a)
    (owes : Owes (ipMem im) b.host.icmp left) (fewer : left <:+ frames) (same : routing b.host = routing a.host)
    (payload : b.host.payload_max = a.host.payload_max) (forward : a.host.now.val ≤ b.host.now.val)
        (clock : b.host.now.val ≤ max a.host.now.val tick.val)
    (reasm : b.reasm.earliest = a.reasm.earliest) : OwesAt tick left b := by
  have := at_.clock
  simp only [routing, Prod.mk.injEq] at same
  refine ⟨owes, by omega, fun some_ live => ?_, payload ▸ at_.payload, reasm ▸ at_.later⟩
  have := at_.routes (fun none_ => some_ (List.suffix_nil.mp (none_ ▸ fewer))) (live.of_lens same.2.2.2.1.2.1 same.2.2.2.2.1.2.1)
  omega

/-- `prepare` drops the messages that have become too long. -/
theorem OwesAt.prepare (at_ : OwesAt tick frames a) {offer}
    (run : (ipTakes im).LayerInst.prepare a tick = ok (offer, b)) : ∃ left, left <:+ frames ∧ OwesAt tick left b := by
  obtain ⟨⟨left, fewer, owes⟩, reasm, clock, held⟩ :=
    prepare_owes StackDriven.ipMem_laws at_.owes at_.payload at_.clock at_.later run
  have kept := prepare_keeps_routing run
  exact ⟨left, fewer, owes, clock, fun _ live => congrArg (·.val) (held (live.of_lens kept.routes4_len kept.routes6_len)),
    kept.payload ▸ at_.payload, reasm ▸ at_.later⟩

/-- One call of a send on the link. -/
theorem OwesAt.call {op : IpOp} (sends : op.own ∨ op.asks) (ran : IpNativeCall op tick a b)
    (at_ : OwesAt tick frames a) : ∃ left, left <:+ frames ∧ OwesAt tick left b ∧ routing b.host = routing a.host := by
  have still (owes : b.host.icmp = a.host.icmp) (same : routing b.host = routing a.host)
      (payload : b.host.payload_max = a.host.payload_max) (now : b.host.now = a.host.now)
      (reasm : b.reasm.earliest = a.reasm.earliest) :
      ∃ left, left <:+ frames ∧ OwesAt tick left b ∧ routing b.host = routing a.host :=
    ⟨frames, List.suffix_rfl, at_.next (owes ▸ at_.owes) List.suffix_rfl same payload (by rw [now])
        (by rw [now]; exact Nat.le_max_left ..) reasm, same⟩
  cases ran with
  | prepare run =>
    obtain ⟨left, fewer, owes⟩ := at_.prepare run
    exact ⟨left, fewer, owes, (prepare_keeps_routing run).routing⟩
  | emit _ _ run =>
    have moves := emit_clock run
    have kept := emit_keeps_routing run
    have same := kept.routing
    obtain ⟨_, fewer, owes⟩ := emit_fewer StackDriven.ipMem_laws at_.owes run
    exact ⟨_, fewer, at_.next owes fewer same kept.payload moves.clock moves.late (by rw [emit_reasm run]), same⟩
  | @unsent _ _ _ why run =>
    have moves := unsent_clock (now := tick) (why := why) run
    have kept := unsent_keeps_routing (now := tick) (why := why) run
    have same := kept.routing
    obtain ⟨_, fewer, owes⟩ := unsent_fewer (now := tick) (why := why) at_.owes run
    exact ⟨_, fewer, at_.next owes fewer same kept.payload moves.clock moves.late
      (by rw [unsent_reasm (now := tick) (why := why) run]), same⟩
  | deferredFor run =>
    have host := deferred_for_host run
    exact still (by rw [host]) (by rw [host]) (by rw [host]) (by rw [host]) (by rw [deferred_for_reasm run])
  | lowerProgress run =>
    rcases IpEffect.ip_lower_progress_effect (ipMem im) a with same | same <;>
      (cases Library.ok_inj (same.symm.trans run); exact still rfl rfl rfl rfl rfl)
  | clocks ticks drops =>
    have ticked := set_now_keeps_routing ticks
    have kept := ticked.trans (settle_owed_keeps_routing drops)
    have moves := (LocalCall.ticks ticks).kept.toClockMoves.trans (LocalCall.drops drops).kept.toClockMoves
    obtain ⟨_, left, went, owes, -⟩ :=
      IpLayerFrontFitting.settle_owed_drops_six (ticked.payload ▸ at_.payload) ((set_now_moves_clock ticks).ring ▸ at_.owes) drops
    exact ⟨left, went.suffix, at_.next owes went.suffix kept.routing kept.payload moves.clock moves.late rfl, kept.routing⟩
  | pathMtuClock run =>
    have moves := path_mtu_clock_moves run
    have kept := path_mtu_clock_keeps_routing run
    have same := kept.routing
    exact ⟨frames, List.suffix_rfl,
      at_.next ((mtu_clock_moves_clock run).ring ▸ at_.owes) List.suffix_rfl same kept.payload moves.clock moves.late rfl, same⟩
  | header run => cases ip_header_keeps_ip run; exact still rfl rfl rfl rfl rfl
  | want run => obtain ⟨_, _, rfl⟩ := IpEffect.want_only_updates_wake (ipMem im) run; exact still rfl rfl rfl rfl rfl
  | wrap run =>
    have kept := ip_wrap_fields_preserved run
    have keeps := wrap_keeps_routing run
    have same := keeps.routing
    have : b.host.now.val = max tick.val a.host.now.val := by
      rw [kept.now_eq, Machines.callNow_of_lt at_.small]; exact core.cmp.impls.OrdU64.max_val _ _
    exact ⟨frames, List.suffix_rfl, at_.next (kept.icmp ▸ at_.owes) List.suffix_rfl same keeps.payload (by omega) (by omega)
        (by rw [kept.reasm]), same⟩
  | _ => exact (sends.elim id id).elim

/-- **While the stack sends on the link, IP comes to owe nothing more.** -/
theorem OwesAt.calls {calls : List (IpCallAt im)} (ran : IpCallsRan calls a b)
    (sends : ∀ call ∈ calls, call.now = tick ∧ (call.op.own ∨ call.op.asks)) (at_ : OwesAt tick frames a) :
    ∃ left, left <:+ frames ∧ OwesAt tick left b ∧ routing b.host = routing a.host := by
  induction ran generalizing frames with
  | none => exact ⟨frames, List.suffix_rfl, at_, rfl⟩
  | call one _ ih =>
    obtain ⟨⟨rfl, kind⟩, rest⟩ := List.forall_mem_cons.mp sends
    obtain ⟨_, fewer, owes, same⟩ := at_.call kind one
    obtain ⟨left, fewer', owes, same'⟩ := ih rest owes
    exact ⟨left, fewer'.trans fewer, owes, same'.trans same⟩

/-- What a transport asks IP for keeps the routing, the messages owed and what paths take, and the clock does not go back. -/
def AsksKept (a b : StackEffect.StackIp im) : Prop :=
  routing b.host = routing a.host ∧ b.host.icmp = a.host.icmp ∧
    IpLayerFrontFitting.paths6 b.host = IpLayerFrontFitting.paths6 a.host ∧ a.host.now.val ≤ b.host.now.val

private theorem ask_kept {op : IpOp} {now : U64} (asks : op.asks) (call : IpNativeCall op now a b) : AsksKept a b := by
  cases call with
  | header run => cases ip_header_keeps_ip run; exact ⟨rfl, rfl, rfl, le_rfl⟩
  | want run =>
    have routed := (want_keeps_routing run).routing
    obtain ⟨_, _, rfl⟩ := IpEffect.want_only_updates_wake (ipMem im) run
    exact ⟨routed, rfl, rfl, le_rfl⟩
  | wrap run =>
    have routed := (wrap_keeps_routing run).routing
    obtain ⟨_, rfl, wraps⟩ := IpLayerTop.wrap_iff.mp run
    obtain ⟨-, owes, -, paths, is⟩ := host_wrap_keeps wraps
    exact ⟨routed, owes, paths, is ▸ Nat.le_max_left ..⟩
  | _ => exact asks.elim

theorem IpCallsRan.asks_kept {calls : List (IpCallAt im)} (ran : IpCallsRan calls a b) (asks : ∀ call ∈ calls, call.op.asks) :
    AsksKept a b := by
  induction ran with
  | none => exact ⟨rfl, rfl, rfl, le_rfl⟩
  | call one _ ih =>
    obtain ⟨kind, rest⟩ := List.forall_mem_cons.mp asks
    obtain ⟨routed, owes, paths, later⟩ := ask_kept kind one
    obtain ⟨routed', owes', paths', later'⟩ := ih rest
    exact ⟨routed'.trans routed, owes'.trans owes, paths'.trans paths, later.trans later'⟩

#print axioms OwesAt.calls
#print axioms IpCallsRan.asks_kept

end StackGlue.Poll
