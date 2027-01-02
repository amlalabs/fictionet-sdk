import IpLayer.Top.LocalCall
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! # The lower layers stay ready across egress

`LowerStackReady` (no link-up notice due, and neither Link nor IP ahead of the stack's clock) is kept by every step of the
egress loop, with no law asked of the device, and none of them moves the stack's clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- The lower layers are ready, and both clocks are still those the loop began with. -/
structure ReadySince (began s : ifaceOn! lm im) : Prop where
  ready : LowerStackReady s.stack
  now : s.now = began.now
  last_now : s.stack.last_now = began.stack.last_now

theorem LowerStackReady.begun {s : State} (ready : LowerStackReady s.ifaceState.stack) :
    ReadySince s.ifaceState s.begun.ifaceState := ⟨⟨ready.linkDue, ready.linkClock, ready.ipClock⟩, rfl, rfl⟩

theorem ReadySince.then_ {began s t : ifaceOn! lm im} (since : ReadySince began s)
    (kept : LowerStackReady t.stack ∧ t.now = s.now ∧ t.stack.last_now = s.stack.last_now) : ReadySince began t :=
  ⟨kept.1, kept.2.1.trans since.now, kept.2.2.trans since.last_now⟩

theorem ReadySince.pulled (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {began s t : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {quiet : Bool}
    (since : ReadySince began s) (ran : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s set = ok (quiet, t, set')) :
    ReadySince began t :=
  have ⟨ready, clock, same⟩ := pull_phase_keeps_ready tcp udp ran since.ready
  since.then_ ⟨ready, same, clock⟩

/-- Setting the clocks before the transports' turn between two frames keeps the lower layers ready. -/
theorem LowerStackReady.between {s start : State} (ready : LowerStackReady s.ifaceState.stack) (clocked : BetweenClocked s start) :
    LowerStackReady start.ifaceState.stack := by
  obtain ⟨linked, ticks, drops⟩ := clocked
  have link := LinkLayerTop.ClockBound.advance ready.linkClock le_rfl linked
  obtain rfl := Library.ok_inj ((LinkEffect.advance_eq lm.mem _ _).symm.trans linked)
  have ticked := (IpLayerTop.LocalCall.ticks ticks).kept.late.trans (max_le ready.ipClock le_rfl)
  exact ⟨ready.linkDue, link, (IpLayerTop.LocalCall.drops drops).kept.late.trans (max_le ticked le_rfl)⟩

/-- **Every step of an egress loop keeps the lower layers ready, and both clocks.** -/
theorem ready_since_kept (driver : device.Device D) (now : fictionet_core.Time) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (began : ifaceOn! lm im) :
    EgressLoopKeep (fun s _ => ReadySince began s) driver now tcp udp where
  tcp_step step since := since.then_ (tcp_step_keeps_ready _ driver tcp udp step since.ready)
  udp_step step since := since.then_ (udp_step_keeps_ready _ driver tcp udp step since.ready)
  lower_step step since :=
    have ⟨ready, clock⟩ := lower_step_keeps_ready step since.ready
    since.then_ ⟨ready, rfl, clock⟩
  clocks clocked since := since.then_ ⟨since.ready.between clocked, by cases clocked; exact ⟨rfl, rfl⟩⟩
  between since := ⟨⟨since.ready.linkDue, since.ready.linkClock, since.ready.ipClock⟩, since.now, since.last_now⟩
  settle settles since :=
    have ⟨ready, clock⟩ := since.ready.settles settles
    since.then_ ⟨ready, rfl, clock⟩
  place taken since :=
    have ⟨ready, clock⟩ := taken.keeps_ready since.ready
    since.then_ ⟨ready, rfl, clock⟩
  lookups told since := by
    have host := told.host
    obtain ⟨_, _, rfl, _⟩ := told
    exact ⟨⟨since.ready.linkDue, since.ready.linkClock, (congrArg (·.now.val) host).trans_le since.ready.ipClock⟩, since.now,
      since.last_now⟩

/-- **The whole egress loop.** -/
theorem egress_loop_keeps_ready {isIp udpEmpty : Bool} {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {start out : State}
    {before changed : Bool} (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (ready : LowerStackReady start.ifaceState.stack) : ReadySince start.ifaceState out.ifaceState :=
  (ready_since_kept driver now tcp udp start.ifaceState).loop
    (fun pulled since => since.pulled tcp udp pulled) run ready.begun

/-- IP's clock is not after the call time of a ready stack at a public instant. -/
theorem LowerStackReady.ip_call_clock {s : stackOn! lm im} (ready : LowerStackReady s)
    (atMost : s.last_now.val ≤ U64.max / 1000) : s.ip.host.now.val ≤ Machines.callTime s.last_now := by
  have most : s.last_now.val ≤ U64.max / 1000 := atMost
  have wide : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have own : s.ip.host.now.val ≤ s.last_now.val := ready.ipClock
  unfold Machines.callTime
  omega

/-- `LowerStackReady` from `PollIfaceInvariants`, which has `linkDue`, and the two bounds on the clocks of Link and
IP. -/
theorem lowerStackReady_of_pollIfaceInvariants {s : ifaceOn! lm im}
    (hInv : PollIfaceInvariants s)
    (hLinkClock : s.stack.link.now.val ≤ s.stack.last_now.val)
    (hIpClock : s.stack.ip.host.now.val ≤ s.stack.last_now.val) :
    LowerStackReady s.stack :=
  ⟨hInv.linkDue, hLinkClock, hIpClock⟩

end StackGlue.Poll
