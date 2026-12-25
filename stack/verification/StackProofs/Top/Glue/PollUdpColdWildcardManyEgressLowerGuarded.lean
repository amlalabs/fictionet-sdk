import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerDrain
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedSchedule
import StackProofs.Top.Glue.PollUdpSourceCacheEgress
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressExpire

/-! # The lower calls of the guarded egress scheduler

`ColdWildcardEgressLowerReady` is an ambient predicate for
`ColdWildcardEgressGuardedNativeLaws`. It reads the interface only, so the
fields `clock`, `textWaits` and `finish`, which write sockets, keep it as it is. This file
proves the two lower ones. `turn` and `pullAll` are not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix}
variable {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The interface has reached its Link and IP state from `start` by appending
to the two logs and histories, at the same poll clock, and is ready for the
next lower call. -/
def ColdWildcardEgressLowerReady (pack : LinkBundlePack linkBase mtu E)
    (cfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : StartSix)
    (ctor : FictionetSpec.Ip.Host.Whole.State → Prop) (start : Stack R MB)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv)
    (state : State) : Prop :=
  (∃ le lhe ie ihe, ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor state.ifaceState.stack
    (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe)) ∧
  LowerStackReady state.ifaceState.stack ∧ state.ifaceState.stack.last_now = start.last_now ∧
  StackUdpSourcesValid state.ifaceState.stack

variable {start : Stack R MB}
variable {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}

/-- Writing only sockets or the device keeps it. -/
theorem ColdWildcardEgressLowerReady.of_same_stack {before after : State}
    (reached : ColdWildcardEgressLowerReady pack cfg e4 g4 g6 six ctor start ll lh il ih before)
    (same : after.ifaceState.stack = before.ifaceState.stack) :
    ColdWildcardEgressLowerReady pack cfg e4 g4 g6 six ctor start ll lh il ih after := by
  unfold ColdWildcardEgressLowerReady at *
  rw [same]
  exact reached

/-- The `lowerStep` field of `ColdWildcardEgressGuardedNativeLaws`. The sockets
are the same value before and after. -/
theorem ColdWildcardEgressLowerReady.lowerStep {base : iface.InterfaceOf R MB} {before after : Stack R MB}
    {dev dev' : D} {set : Sockets} {went : iface.Went}
    (run : iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, after, dev'))
    (reached : ColdWildcardEgressLowerReady pack cfg e4 g4 g6 six ctor start ll lh il ih
      ⟨{ base with stack := before }, dev, set⟩) :
    ColdWildcardEgressLowerReady pack cfg e4 g4 g6 six ctor start ll lh il ih
      ⟨{ base with stack := after }, dev', set⟩ := by
  obtain ⟨⟨le, lhe, ie, ihe, lower⟩, ready, clock, valid⟩ := reached
  obtain ⟨_, _, _, _, _, _, next⟩ := coldWildcardMany_lower_step_of_run lower ready run
  obtain ⟨sources, addresses, _⟩ := lower_step_keeps_udp_source_fields run
  refine ⟨⟨_, _, _, _, by simpa only [List.append_assoc] using next.lower⟩, next.ready, ?_,
    valid.of_cache_eq sources addresses⟩
  exact (congrArg (·.last_now) next.stack).trans clock

/-- The `lower` field of `ColdWildcardEgressGuardedLaws`, with the cache fact
the first transport turn reads when the drain lets it run. -/
theorem ColdWildcardEgressLowerReady.lowerDrain {state : State} {stack : Stack R MB} {dev : D}
    {before continues changed : Bool}
    (run : LowerDrain driver now state.ifaceState.stack state.dev before stack dev continues changed)
    (reached : ColdWildcardEgressLowerReady pack cfg e4 g4 g6 six ctor start ll lh il ih state) :
    ColdWildcardEgressLowerReady pack cfg e4 g4 g6 six ctor start ll lh il ih
      { state with ifaceState := { state.ifaceState with stack }, dev } ∧
      (continues = true → IpLast6FreshAtPollClock stack) := by
  obtain ⟨⟨le, lhe, ie, ihe, lower⟩, ready, clock, valid⟩ := reached
  obtain ⟨_, _, _, _, _, _, next, _, fresh⟩ := coldWildcardMany_lower_drain_of_run lower ready run
  obtain ⟨sources, addresses, _⟩ := lower_drain_keeps_udp_source_fields run
  refine ⟨⟨⟨_, _, _, _, by simpa only [List.append_assoc] using next.lower⟩, next.ready, ?_,
    valid.of_cache_eq sources addresses⟩, fresh⟩
  exact (congrArg (·.last_now) next.stack).trans clock

/-- The `expire` field of `ColdWildcardEgressGuardedNativeLaws`. -/
theorem ColdWildcardEgressLowerReady.expire {state : State} {ip : StackEffect.StackIp R MB}
    (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) state.ifaceState.stack.ip
      state.ifaceState.stack.last_now = ok ip)
    (reached : ColdWildcardEgressLowerReady pack cfg e4 g4 g6 six ctor start ll lh il ih state) :
    ColdWildcardEgressLowerReady pack cfg e4 g4 g6 six ctor start ll lh il ih (state.withIp ip) := by
  obtain ⟨⟨le, lhe, ie, ihe, lower⟩, ready, clock, valid⟩ := reached
  obtain ⟨more, next, _⟩ := lower.expire ended
  exact ⟨⟨le, lhe, ie ++ more, ihe, by rw [← List.append_assoc]; exact next⟩, ready.expire ended, clock,
    valid.of_cache_eq rfl rfl⟩

#print axioms ColdWildcardEgressLowerReady.of_same_stack
#print axioms ColdWildcardEgressLowerReady.lowerStep
#print axioms ColdWildcardEgressLowerReady.lowerDrain

end StackGlue.Poll
