import StackProofs.Top.Glue.PollReturnsFittingArrival
import StackProofs.Top.Glue.PollReturnsIngressSingle
import StackProofs.Top.Glue.PollReturnsPolls
import StackProofs.Top.Glue.PollReturnsTcpStep
import StackProofs.Top.Glue.PollReturnsTrace
import StackProofs.Top.Glue.PollReturnsUdpStep
import StackProofs.Top.Glue.PollReturnsUdpStepWork

/-! # After any finite sequence of public calls, the next public call returns

Every call of the public interface, the three that move frames too. `PublicAsk.Needs` says what
the other calls ask of their caller. The three ask for a device whose own calls return: `poll` for
one that also runs out of frames, since with one that always has another it takes frames for ever.
`PublicAsk.Served` names that, read from the state and the interface alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {initial before final : p.State} {m : PublicModel p}

/-- The longest frame the interface asks its device room for. -/
def frameMostOf (s : p.State) : Nat :=
  match s.ifaceState.stack.link.medium with
  | .Ip => s.ifaceState.cx.device_ip_mtu.val
  | .Ethernet => _root_.Link.Calls.linkMaxFrameFor s.ifaceState.cx.device_ip_mtu

/-- What a call asks of its caller, the device included. -/
def PublicAsk.Served (before : p.State) : PublicAsk p → Prop
  | .poll _ => AddressesSet p ∧ ∃ (Holds : p.D → Prop) (waiting : p.D → Nat), DeviceReceives p.driver Holds waiting ∧
      DeviceSends p.driver Holds (frameMostOf before) ∧ Holds before.dev
  | .pollIngressSingle _ => AddressesSet p ∧ ∃ (Holds : p.D → Prop) (waiting : p.D → Nat),
      DeviceReceives p.driver Holds waiting ∧ Holds before.dev
  | .pollEgress _ => AddressesSet p ∧ ∃ Holds : p.D → Prop, DeviceSends p.driver Holds (frameMostOf before) ∧ Holds before.dev
  | ask => ask.Needs before

theorem PublicReached.frameMost_eq (reached : PublicReached p before m) : frameMostOf before = m.base.frameMost := by
  unfold frameMostOf PublicBase.frameMost
  rw [reached.lower.medium, reached.lower.deviceMtu]
  cases m.base.medium <;> rfl

theorem transport_steps (p : PublicProfile) : TransportSteps p :=
  ⟨tcp_step_returns p, udp_step_returns p, udp_step_work_falls p, udp_pull_work_falls p⟩

theorem poll_premises (addresses : AddressesSet p) : PollPremises p :=
  ⟨addresses, fun reached => reached.routes_due_returns, fitting_arrival_returns⟩

/-- **Every public call returns**, from every reached state. -/
theorem PublicReached.call_returns (reached : PublicReached p before m) (kept : PublicTablesKept p before)
    (ask : PublicAsk p) (served : ask.Served before) : ask.Returns before := by
  cases ask with
  | poll timestamp =>
    obtain ⟨addresses, _, _, receives, sends, holds⟩ := served
    exact reached.poll_returns (transport_steps p) (poll_premises addresses) receives (reached.frameMost_eq ▸ sends) holds timestamp
  | pollIngressSingle timestamp =>
    obtain ⟨addresses, _, _, receives, holds⟩ := served
    exact reached.pollIngressSingle_returns receives holds (poll_premises addresses) timestamp
  | pollEgress timestamp =>
    obtain ⟨addresses, _, sends, holds⟩ := served
    exact reached.pollEgress_returns (transport_steps p) (poll_premises addresses) (reached.frameMost_eq ▸ sends) holds timestamp
  | _ => exact reached.other_calls_return kept _ rfl served

/-- **After any finite sequence of public calls, the next one returns**, from the network the constructors made. -/
theorem public_net_calls_return (start : PublicNetStart p initial) (calls : PublicTrace p initial final)
    (ask : PublicAsk p) (served : ask.Served final) : ask.Returns final := by
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  obtain ⟨_, reached, kept⟩ := calls.tablesKept reached (start.tablesKept reached)
  exact reached.call_returns kept ask served

#print axioms PublicReached.call_returns
#print axioms public_net_calls_return

end StackGlue.Poll
