import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollNetTraceIpOnePoll
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! # The steps of a public call that can call IP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The steps of IP in taking a list of addresses: the `configure` of the list `of` kept, split, with the routes kept
routed over it, unless the list was refused (`RefusedList`) or the interface held just this addressing
(`InterfaceHolds`). -/
def AddressSteps {p : PublicProfile} (before : p.Iface) (cidrs : Slice fictionet_core.addresses.Cidr) (answer : Bool)
    (next : p.Iface) (steps : List (IpStepMade p.R p.MB p.TransportTurn)) : Prop :=
  (RefusedList before cidrs ∧ steps = []) ∨
  ∃ addrs v4 n4 v6 n6 routing, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
    fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧
    (n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ before.stack.link.device_mtu.val)) ∧
    fictionet_layer_ip.given.GivenRoutes.routing before.cx.given_routes addrs = ok routing ∧
    ((InterfaceHolds before { v4, n4, v6, n6, routing } ∧ steps = []) ∨
      (¬ InterfaceHolds before { v4, n4, v6, n6, routing } ∧
        steps = [⟨.own, [stackCall (.configure v4 n4 v6 n6 routing answer) before.stack next.stack]⟩]))

/-- The steps of IP in `set_ip_addrs`: those of taking the list, and those of telling the sockets and IP of it unless it
was refused. -/
def SetAddrsSteps {p : PublicProfile} (before : p.Iface) (sockets_ : p.Sockets) (cidrs : Slice fictionet_core.addresses.Cidr)
    (answer : Bool) (steps : List (IpStepMade p.R p.MB p.TransportTurn)) : Prop :=
  ∃ given taking telling, iface.InterfaceOf.give_ip_addrs p.link.mem before cidrs = ok (answer, given) ∧
    AddressSteps before cidrs answer given taking ∧
    ((answer = false ∧ telling = []) ∨ (answer = true ∧ TellSteps p given sockets_ telling)) ∧ steps = taking ++ telling

/-- The steps of the call that can call IP, in the order the native code took them, each with
the calls of IP it made. For a poll they follow its own native run from its first call to its
last, and no step is left out. A setter of the stack is one call of IP, at the stack's last
clock, and so is `learnNeighbour4`, which tells IP that it may send; `setIpAddrs` has those of `SetAddrsSteps`.
Any other call has none, so IP is then the very same. -/
def PublicCall.IpSteps {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (steps : List (IpStepMade p.R p.MB p.TransportTurn)) : Prop :=
  let own (op : IpOp) : List (IpStepMade p.R p.MB p.TransportTurn) :=
    [⟨.own, [stackCall op before.ifaceState.stack after.ifaceState.stack]⟩]
  match call with
  | .poll timestamp _ _ _ => PollSteps p before timestamp steps
  | .pollEgress timestamp _ _ _ => PollEgressSteps p before timestamp steps
  | .pollIngressSingle timestamp _ _ _ => PollIngressSingleSteps p before timestamp steps
  | .setIpAddrs cidrs answer .. => SetAddrsSteps before.ifaceState before.sockets cidrs answer steps
  | .applyRoutes .. =>
    let a := before.ifaceState.cx.addressing
    steps = own (.configure a.v4 a.n4 a.v6 a.n6 a.routing true)
  | .setAnyIp on .. => steps = own (.setAnyIp on)
  | .setReassemblyTimeout timeout answer .. => steps = own (.setReassembly (StackEffect.millis timeout) answer)
  | .joinGroup4 group answer .. => steps = own (.join4 group answer)
  | .joinGroup6 group answer .. => steps = own (.join6 group answer)
  | .leaveGroup4 group answer .. => steps = own (.leave4 group answer)
  | .leaveGroup6 group answer .. => steps = own (.leave6 group answer)
  | .learnNeighbour4 .. => steps = own .unblocked
  | _ => steps = []

private theorem AddressSteps.one {p : PublicProfile} {before given : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool} {a b : List (IpStepMade p.R p.MB p.TransportTurn)} (x : AddressSteps before cidrs answer given a)
    (y : AddressSteps before cidrs answer given b) : a = b := by
  rcases x with ⟨refused, rfl⟩ | ⟨_, _, _, _, _, _, listed, split, fits, routed, taken⟩ <;>
    rcases y with ⟨refused', rfl⟩ | ⟨_, _, _, _, _, _, listed', split', fits', routed', taken'⟩
  · rfl
  · exact (refused.not_taken listed' split' fits').elim
  · exact (refused'.not_taken listed split fits).elim
  · cases Library.ok_inj (listed.symm.trans listed')
    cases Library.ok_inj (split.symm.trans split')
    cases Library.ok_inj (routed.symm.trans routed')
    rcases taken with ⟨holds, rfl⟩ | ⟨other, rfl⟩ <;> rcases taken' with ⟨holds', rfl⟩ | ⟨other', rfl⟩
    · rfl
    · exact absurd holds other'
    · exact absurd holds' other
    · rfl

private theorem SetAddrsSteps.one {p : PublicProfile} {before : p.Iface} {sockets_ : p.Sockets}
    {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : SetAddrsSteps before sockets_ cidrs answer a) (y : SetAddrsSteps before sockets_ cidrs answer b) : a = b := by
  obtain ⟨_, _, _, gives, taking, telling, rfl⟩ := x
  obtain ⟨_, _, _, gives', taking', telling', rfl⟩ := y
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (gives.symm.trans gives')
  rw [taking.one taking']
  rcases telling with ⟨rfl, rfl⟩ | ⟨rfl, tells⟩ <;> rcases telling' with ⟨no, rfl⟩ | ⟨no, tells'⟩ <;>
    first | rfl | rw [tells.one tells'] | cases no

/-- **A public call has one list of steps.** It is fixed by the state before the call and what
the call holds: no second list, with a call fewer, more, elsewhere or under another step. -/
theorem PublicCall.IpSteps.one {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {a b : List (IpStepMade p.R p.MB p.TransportTurn)} (x : call.IpSteps a) (y : call.IpSteps b) : a = b := by
  cases call with
  | poll => exact PollSteps.one x y
  | pollEgress => exact PollEgressSteps.one x y
  | pollIngressSingle => exact PollIngressSingleSteps.one x y
  | setIpAddrs => exact SetAddrsSteps.one x y
  | _ => exact Eq.trans x (Eq.symm y)

#print axioms PublicCall.IpSteps.one

end StackGlue.Poll
