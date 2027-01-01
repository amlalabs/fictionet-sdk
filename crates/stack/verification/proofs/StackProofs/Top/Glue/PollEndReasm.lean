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
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- What IP is asked for to send opens no reassembly. -/
theorem reasmKeeper {im : IpMemory} (clock : Nat) : IpSendKeeper (im := im) (ReasmLater (ipMem im) · clock) where
  lower_progress ran later := later.lower_progress ran
  emit ran later := later.same (emit_reasm ran)
  unsent {_ _ now why} ran later := later.same (unsent_reasm (now := now) (why := why) ran)
  prepare ran later := later.prepare StackDriven.ipMem_laws ran
  path_mtu_clock _ later := later.same rfl
  want ran later := later.same (want_reasm ran)
  wrap ran later := later.same (wrap_reasm ran)
  inside _ later := later

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp udpEmpty : Bool}

/-- `ReasmLater` at the clock of the stack. -/
def ReasmSettled {im : IpMemory} (s : stackOn! lm im) : Prop := ReasmLater (ipMem im) s.ip s.last_now.val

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
  settle settles later := by
    rw [settles.beside]
    exact settles.keeps_ip (Kept := (ReasmLater (ipMem p.ip) · _)) (fun _ later => later)
      (fun ran later => later.expire StackDriven.ipMem_laws ran) later

/-- Once what IP owes the host itself is settled, also when there was nothing to settle. -/
theorem PublicLoopState.settled_reasm (laws : PublicPollStepLaws p) {s settled : p.State} (here : PublicLoopState p isIp s)
    (settles : PhaseSettles p.tcp p.udp s settled) : ReasmSettled settled.ifaceState.stack := by
  obtain ⟨m, at_, synced, _⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, there, _, _, ⟨_, owes, _⟩, _⟩ := laws.inside settles m at_ synced
  obtain ⟨_, _, _, _, _, _, live⟩ := there.ipRel.1
  exact live.routedAt.reasm_later owes.later

/-- **No reassembly is due where the loop ends**, also when a step of it answered Full. -/
theorem egress_loop_reasm_later (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) : ReasmSettled out.ifaceState.stack :=
  have steps := reasm_steps_keep (p := p) (isIp := isIp) (now := now)
  (run.settles laws here (Settled := fun s => ReasmSettled s.ifaceState.stack) (fun _ _ => {
    lower := fun _ later ran => steps.lower_step ran later
    drained := fun _ later drain => steps.drain drain later
    pull := fun later _ => later
    pullTurn := fun later _ => later
    quiet := fun later _ => later
    turn := fun _ later _ ran => have kept := steps.turn ran later; ⟨kept, fun _ => kept⟩
    inside := fun here _ settles => here.settled_reasm laws settles })
    { lookups := fun turned later => by
        cases turned with
        | turn => exact later
        | told _ heard => exact later.same (by rw [unblocked_shape heard])
      textWaits := fun _ later => later
      runTimers := fun _ later => later }
    fun here => here.settled_reasm laws).2

theorem ipNativeUnifiedRel_none_due {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) {clock : Nat} (later : ReasmLater (ipMem im) s clock)
    {st : IpEvolvedState} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) : ∀ e ∈ st.q.reasm, clock < e.2.deadline := by
  obtain ⟨_, _, _, _, _, _, live⟩ := rel
  rw [(ipNativeRoutedRuns_det runs live.runsInit).2.2.2.2.1]
  exact later.none_due live.routedAt

#print axioms egress_loop_reasm_later
#print axioms ipNativeUnifiedRel_none_due

end StackGlue.Poll
