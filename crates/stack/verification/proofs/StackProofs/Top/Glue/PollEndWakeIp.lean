import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollEndRest
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves
import StackProofs.Top.Glue.PollNativeFragment6
import IpLayer.Top.Routed.PrepareWaits
import StackProofs.Top.Glue.TransportStepFullLink

/-! # IP's wake is past the clock where the egress loop ends

`egress_loop_ip_later`: when no step of the loop answered Full, IP's wake is after the clock of the stack at the
state the loop left. The last preparation of IP in a drain gives `IpWaits`, and what the transports send after it
keeps it. The loop stops only when IP has no message ready. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty : Bool}

/-- `IpLayerTop.WaitsAfter` at the clock of the stack. -/
def IpWaits {R MB : Usize} (s : stackOn! lm R MB) : Prop :=
  ∃ q, IpLayerTop.WaitsAfter (ipMem R MB) s.ip q s.last_now

theorem IpWaits.wrap {R MB : Usize} {s s' : stackOn! lm R MB} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {out out' : Slice U8} (waits : IpWaits s) (clock : s'.last_now = s.last_now)
    (run : (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now request out = ok (s'.ip, out')) : IpWaits s' := by
  obtain ⟨q, waits⟩ := waits
  exact ⟨q, clock ▸ waits.wrap run⟩

theorem IpWaits.same {R MB : Usize} {s s' : stackOn! lm R MB} (waits : IpWaits s) (clock : s'.last_now = s.last_now)
    (ip : s'.ip = s.ip) : IpWaits s' := by
  unfold IpWaits at *
  rwa [clock, ip]

/-- After `prepare` at a public state, whatever it answered. -/
theorem PublicLoopState.ip_prepared {state : p.State} (here : PublicLoopState p isIp state)
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))} {ip : StackDriven.IpState p.R p.MB}
    (run : (ipTakes p.R p.MB).LayerInst.prepare state.ifaceState.stack.ip state.ifaceState.stack.last_now = ok (o, ip)) :
    ∃ q, IpLayerTop.WaitsAfter (ipMem p.R p.MB) ip q state.ifaceState.stack.last_now ∧
      (o ≠ none → ip.retry = none ∧ q.owed ≠ []) := by
  obtain ⟨_, at_, _⟩ := here
  obtain ⟨_, _, _, _, _, _, ip⟩ := at_.ipRel.1
  have clock := at_.lower.ready.ipClock
  have early := at_.clock_early
  have most : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  exact ip.routedAt.prepare_waits (by rw [Machines.callNow_val]; omega) run

/-- A step below the transports that had nothing to send. -/
theorem PublicLoopState.lower_nothing_ip {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.R p.MB}
    (here : PublicLoopState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.driver s.stack now dev = ok (.Nothing, stack, dev')) :
    IpWaits stack := by
  obtain ⟨_, at_, _⟩ := id here
  obtain ⟨⟨_, _, prepared⟩, same⟩ := coldWildcardLowerPrepared_of_run at_.lower.ready (lower_step_nothing_prepared run)
  have clock : stack.last_now = s.stack.last_now := by rw [same]
  unfold IpWaits
  rw [clock]
  generalize planned : (none : Option tx.LowerStep) = plan at prepared
  cases prepared with
  | idle _ ran => exact (here.ip_prepared ran).imp fun _ => And.left
  | @refused _ _ _ _ why _ _ ran _ dropped _ =>
    obtain ⟨_, waits, offered⟩ := here.ip_prepared ran
    obtain ⟨free, some_⟩ := offered nofun
    exact ⟨_, waits.unsent StackDriven.ipMem_laws free some_ (why := why) dropped⟩
  | deferred _ ran _ _ _ kept after _ =>
    obtain ⟨_, waits, _⟩ := here.ip_prepared ran
    refine ⟨_, waits.deferred_for (fun target timed => ?_) kept⟩
    have := after target timed
    have := ip_prepare_clock_le ran at_.lower.ready.ipClock le_rfl
    rw [Machines.callNow_val]; omega
  | link | ip => cases planned

theorem ip_rest_kept : RestKept p isIp now IpWaits where
  lookups := fun waits => waits
  lower := PublicLoopState.lower_nothing_ip
  tcp := fun waits on step => by
    obtain rfl | rfl := on
    case inr => obtain ⟨clock, ip, _⟩ := tcp_step_full_link step; exact waits.same clock ip
    obtain ⟨clock, ip | ⟨_, _, _, wrapped⟩⟩ := tcp_step_sent_ip_step step
    · exact waits.same clock ip
    · exact waits.wrap clock wrapped
  udp := fun waits on step => by
    obtain rfl | rfl := on
    case inr => obtain ⟨clock, ip, _⟩ := udp_step_full_link step; exact waits.same clock ip
    obtain ⟨⟨_, ops⟩, _, clock, _⟩ := udp_step_sent_lower_ops isIp p.driver p.tcp p.udp step
    cases ops <;> first | exact waits.same clock ‹_› | exact waits.wrap clock ‹_›

/-- **IP's wake is past the clock where the loop ends**, when no step of it answered Full. -/
theorem egress_loop_ip_later (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start) {wake : U64}
    (woke : (ipTakes p.R p.MB).LayerInst.wake out.ifaceState.stack.ip = ok wake) :
    out.ifaceState.stack.last_now.val < wake.val := by
  obtain ⟨⟨_, at_, _⟩, quiet, _, waits⟩ := run.rests ip_rest_kept laws none here
  have early := at_.clock_early
  have behind := at_.lower.ready.ipClock
  have later := waits.wake_later (Bool.or_eq_false_iff.mp quiet).1 (by rw [Machines.callNow_val]; omega) woke
  rw [Machines.callNow_val] at later
  omega

end StackGlue.Poll
