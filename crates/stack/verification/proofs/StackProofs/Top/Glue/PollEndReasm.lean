import StackProofs.Acceptance.OnMemory
import IpLayer.Top.Routed.ReasmLater
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollEndWakeIp
import StackProofs.Top.Glue.PollNativeUnifiedIpWakeReassembly
import StackProofs.Top.Glue.PollPublicReachedSettingsIpSend
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollTcpAfterIdleRetry
import StackProofs.Top.Glue.PollUdpRetryClock

/-! # No reassembly is due where the egress loop ends

`egress_loop_reasm_later`: also when the device refused a frame. A drain that goes on ended with IP's `prepare`, and one
that stops at a full device is followed by `Ip::expire`: each ends the reassemblies past their deadline. What the
transports send after that opens none (`reasmKeeper`). Every state the rules reach over IP's record then has none that
is due (`ipNativeUnifiedRel_none_due`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- What IP is asked for to send opens no reassembly. -/
theorem reasmKeeper {R MB : Usize} (clock : Nat) : IpSendKeeper (R := R) (MB := MB) (ReasmLater (ipMem R MB) · clock) where
  lower_progress ran later := later.lower_progress ran
  emit ran later := later.same (emit_reasm ran)
  unsent {_ _ now why} ran later := later.same (unsent_reasm (now := now) (why := why) ran)
  prepare ran later := later.prepare StackDriven.ipMem_laws ran
  path_mtu_clock _ later := later.same rfl
  want ran later := later.same (want_reasm ran)
  wrap ran later := later.same (wrap_reasm ran)

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty : Bool}

/-- `ReasmLater` at the clock of the stack. -/
def ReasmSettled {R MB : Usize} (s : stackOn! lm R MB) : Prop := ReasmLater (ipMem R MB) s.ip s.last_now.val

theorem reasm_steps_keep :
    EgressLoopKeep (fun (s : p.Iface) (_ : p.D) => ReasmSettled s.stack) isIp p.driver now p.tcp p.udp where
  lower_step ran later := by
    unfold ReasmSettled
    rw [lower_step_keeps_last_now ran]
    exact native_lower_step_keeps_ip_property (reasmKeeper _).toIpLowerKeeper
      (fun _ _ _ _ _ put later => later.deferred_for put) ran later
  tcp_step ran later := by
    unfold ReasmSettled
    rw [tcp_step_keeps_last_now (out := ⟨_, _, _⟩) isIp ran]
    exact (tcp_step_keeps_ip_property (reasmKeeper _) isIp p.driver p.tcp p.udp ran).1 later
  udp_step ran later := by
    unfold ReasmSettled
    rw [udp_step_keeps_clock ran]
    exact (udp_step_keeps_ip_property (reasmKeeper _) isIp p.driver p.tcp p.udp ran).1 later
  lookups := fun ⟨_, _, same, heard⟩ later => by
    subst same
    exact heard.elim (· ▸ later) fun ran => later.same (by rw [unblocked_shape ran])
  expire ran later := later.expire StackDriven.ipMem_laws ran

/-- After the end of the reassemblies past their deadline. -/
theorem PublicLoopState.expired {s : p.State} {ip : StackEffect.StackIp p.R p.MB} (here : PublicLoopState p isIp s)
    (ran : fictionet_layer_ip.Ip.expire (ipMem p.R p.MB) s.ifaceState.stack.ip s.ifaceState.stack.last_now = ok ip) :
    ReasmSettled { s.ifaceState.stack with ip } := by
  obtain ⟨_, at_, _⟩ := here
  obtain ⟨_, _, _, _, _, _, live⟩ := at_.ipRel.1
  have clock := at_.lower.ready.ipClock
  have early := at_.clock_early
  have most : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have now_ : (Machines.callNow s.ifaceState.stack.last_now).val = s.ifaceState.stack.last_now.val := by
    rw [Machines.callNow_val]; omega
  have later := live.routedAt.expire_later (by omega) (by omega) ran
  rwa [now_] at later

/-- After a drain that goes on. -/
theorem PublicLoopState.drained_reasm (laws : PublicPollStepLaws p) {s : p.State} {stack : stackOn! p.link p.R p.MB} {dev : p.D}
    {marked changed : Bool} (here : PublicLoopState p isIp s)
    (run : LowerDrain p.driver now s.ifaceState.stack s.dev marked stack dev true changed) : ReasmSettled stack := by
  obtain ⟨_, waits⟩ := drained_rests ip_rest_kept laws (s := s.ifaceState) run rfl here
  obtain ⟨_, at_, _⟩ := here.lower_drain laws (s := s.ifaceState) (set := s.sockets) run
  obtain ⟨_, _, _, _, _, _, live⟩ := at_.ipRel.1
  have early := at_.clock_early
  have later := waits.reasm_later live.routedAt
  have now_ : (Machines.callNow stack.last_now).val = stack.last_now.val := by
    rw [Machines.callNow_val]; dsimp only at early; omega
  rwa [now_] at later

/-- **No reassembly is due where the loop ends**, also when a step of it answered Full. -/
theorem egress_loop_reasm_later (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) : ReasmSettled out.ifaceState.stack :=
  have steps := reasm_steps_keep (p := p) (isIp := isIp) (now := now)
  (run.settles laws here (Settled := fun s => ReasmSettled s.ifaceState.stack) (fun _ _ => {
    lower := fun _ later ran => steps.lower_step ran later
    drained := fun here _ => here.drained_reasm laws
    pull := fun later _ => later
    pullTurn := fun later _ => later
    quiet := fun later _ => later
    turn := fun _ later _ ran => have kept := steps.turn ran later; ⟨kept, fun _ => kept⟩
    expire := fun later ran => later.expire StackDriven.ipMem_laws ran })
    { lookups := fun turned later => by
        cases turned with
        | turn => exact later
        | told _ heard => exact later.same (by rw [unblocked_shape heard])
      textWaits := fun _ later => later
      runTimers := fun _ later => later }
    (fun here => here.expired) (fun here => here.drained_reasm laws)).2

theorem ipNativeUnifiedRel_none_due {R MB : Usize} {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) {clock : Nat} (later : ReasmLater (ipMem R MB) s clock)
    {st : IpEvolvedState} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) : ∀ e ∈ st.q.reasm, clock < e.2.deadline := by
  obtain ⟨_, _, _, _, _, _, live⟩ := rel
  rw [(ipNativeRoutedRuns_det runs live.runsInit).2.2.2.2.1]
  exact later.none_due live.routedAt

#print axioms egress_loop_reasm_later
#print axioms ipNativeUnifiedRel_none_due

end StackGlue.Poll
