import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.PollPublicReachedSettingsIpReceive
import StackProofs.Top.Glue.PollPublicReachedSettingsIpSend

/-! # The egress loop keeps what every IP call keeps -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {P : StackEffect.StackIp im → Prop} {D TM UM TE UE B G C O U P' Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P' Rows Addr

theorem egress_loop_keeps_ip_property (keep : IpQuietKeeper P) {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P' Rows Addr}
    {start out : State} {before changed : Bool} (deferral : DeferralKeeps start.ifaceState.stack.link.medium P)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    IpKept P start.ifaceState.stack.ip out.ifaceState.stack.ip ∧
      out.ifaceState.cx = start.ifaceState.cx ∧ out.ifaceState.changed = start.ifaceState.changed := by
  have steps : EgressLoopKeep (fun (s : ifaceOn! lm im) _ => s.stack.link.medium = start.ifaceState.stack.link.medium ∧
      IpKept P start.ifaceState.stack.ip s.stack.ip ∧ s.cx = start.ifaceState.cx ∧
      s.changed = start.ifaceState.changed) driver now tcp udp :=
    { lower_step := fun ran ⟨on, kept, cx, mark⟩ => ⟨(lower_step_keeps_medium ran).trans on,
        kept.trans (native_lower_step_keeps_ip_property keep.toIpLowerKeeper (on ▸ deferral) ran), cx, mark⟩
      tcp_step := fun {isIp} {_ _ _ _ _ _ _} ran ⟨on, kept, cx, mark⟩ =>
        have ⟨kept', cx', mark'⟩ := tcp_step_keeps_ip_property keep.toIpSendKeeper isIp driver tcp udp ran
        ⟨(tcp_step_keeps_medium ran).trans on, kept.trans kept', cx'.trans cx, mark'.trans mark⟩
      udp_step := fun {isIp} {_ _ _ _ _ _ _} ran ⟨on, kept, cx, mark⟩ =>
        have ⟨kept', cx', mark'⟩ := udp_step_keeps_ip_property keep.toIpSendKeeper isIp driver tcp udp ran
        ⟨(udp_step_keeps_medium ran).trans on, kept.trans kept', cx'.trans cx, mark'.trans mark⟩
      clocks := fun clocked ⟨on, kept, cx, mark⟩ => by
        obtain ⟨linked, ticks, drops⟩ := clocked
        exact ⟨(medium_keeps _).advance on linked, kept.trans ((keep.inside (.ticks ticks)).trans (keep.inside (.drops drops))),
          cx, mark⟩
      between := id
      place := fun taken ⟨on, kept, cx, mark⟩ =>
        ⟨taken.keeps_link (Kept := fun _ link => link.medium = _) (medium_keeps _).want on, by rw [taken.frame]; exact kept, cx, mark⟩
      lookups := fun ⟨_, _, same, heard⟩ ⟨on, kept, cx, mark⟩ =>
        same ▸ ⟨on, kept.trans (heard.elim (· ▸ .refl _) keep.unblocked), cx, mark⟩
      settle := fun settles ⟨on, kept, cx, mark⟩ =>
        ⟨(congrArg (·.link.medium) settles.beside).trans on, kept.trans (keep.settles settles), cx, mark⟩ }
  exact (steps.loop (fun ran ⟨on, kept, cx, mark⟩ =>
    have ⟨kept', cx', mark'⟩ := pull_phase_keeps_ip_property keep.toIpPullKeeper tcp udp ran
    ⟨(pull_phase_keeps_medium tcp udp ran).trans on, kept.trans kept', cx'.trans cx, mark'.trans mark⟩) run ⟨rfl, .refl _, rfl, rfl⟩).2

end StackGlue.Poll
