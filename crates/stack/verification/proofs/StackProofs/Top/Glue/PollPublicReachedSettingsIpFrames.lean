import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources

/-! # A property of IP that goes along the frames read

`IpAlong tcp udp medium I` says how `I read ip`, a property of IP and of the frames that came so far, goes on: a frame adds
itself, and every other call of IP keeps `I read`. `poll` then adds the frames it read, and `poll_ingress_single` its one.
A property that every IP call keeps is one that forgets the frames (`IpKeeper.along`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {medium : fictionet_layer_link.Medium} {I : List (List U8) → StackEffect.StackIp im → Prop} {read : List (List U8)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- How `I` goes on from call to call, on an interface of this medium. -/
structure IpAlong (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (medium : fictionet_layer_link.Medium) (I : List (List U8) → StackEffect.StackIp im → Prop) : Prop where
  quiet : ∀ read, IpQuietKeeper (I read)
  frame : ∀ {read} {s s' : stackOn! lm im} {set set' : Socks} {frame : Slice U8}, s.link.medium = medium →
    Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) s set frame = ok (s', set') → I read s.ip → I (read ++ [frame.val]) s'.ip

theorem IpKeeper.along {Q : StackEffect.StackIp im → Prop} (keep : IpKeeper Q) :
    IpAlong (lm := lm) tcp udp medium fun _ => Q :=
  ⟨fun _ => keep.toIpQuietKeeper, fun _ ran =>
    deliver_frame_keeps_ip_property keep.toIpAnswerKeeper _ (fun _ => keep.arrive) ran⟩

private theorem receive_frames_along (along : IpAlong (lm := lm) tcp udp medium I) {isIp acquiring received : Bool}
    {s : ifaceOn! lm im} {now : fictionet_core.Time} {dev : D} {set : Socks} {out}
    (run : ReceiveLoopRun isIp acquiring driver tcp udp now s dev set received out) (on : s.stack.link.medium = medium) (branch : acquiring = false → isIp = isIpMediumBool medium) (ready : I read s.stack.ip) :
    ∃ frames, RxDeviceTrace driver now dev frames out.2.2.1 ∧ I (read ++ frames.map (·.val)) out.2.1.stack.ip := by
  revert on ready
  induction run generalizing read with
  | stop none_ => exact fun _ ready => ⟨[], .none none_, by simpa using ready⟩
  | @step s _ _ _ _ set _ _ frame _ some_ delivered release _ ih =>
    intro on ready
    rw [deliver_branch_eq isIp acquiring tcp udp s.stack set frame fun plain => by
      obtain ⟨ip, ethernet, _⟩ := medium_of_isIpMediumBool (branch plain)
      rw [on]; exact ⟨ip, ethernet⟩] at delivered
    obtain ⟨frames, trace, there⟩ := ih ((deliver_frame_keeps_fields _ delivered).2.2.2.trans on)
      (along.frame on delivered ready)
    exact ⟨frame :: frames, .frame some_ release trace, by simpa using there⟩

/-- What a poll does before it sends goes along the frames it read. -/
theorem before_egress_ip_along {start : State} (along : IpAlong (lm := lm) tcp udp start.ifaceState.stack.link.medium I)
    {timestamp : fictionet_core.Time} {input : PollEgressInput lm im D TM UM TE UE B G C O U P Rows Addr}
    (prepared : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (begun : BegunWith start.ifaceState timestamp (I read)) :
    ∃ frames, RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      I (read ++ frames.map (·.val)) input.state.ifaceState.stack.ip := by
  obtain ⟨_, _, cfg, _, advance, routes, _, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have branch := (pollBeforeEgress_medium_and_isIp prepared).2.1
  have on := begun_medium advance routes
  have configured := begun advance routes
  cases rest with
  | regular firstPull rx pull =>
    obtain ⟨frames, trace, there⟩ := receive_frames_along along ((receive_frames_loop_iff ..).1 rx) ((pull_phase_keeps_medium tcp udp firstPull).trans on)
      (fun _ => branch) ((pull_phase_keeps_ip_property (along.quiet _).toIpPullKeeper tcp udp firstPull).1 configured)
    exact ⟨frames, trace, (pull_phase_keeps_ip_property (along.quiet _).toIpPullKeeper tcp udp pull).1 there⟩
  | bootstrap _ firstPull _ acquire rx clear lastPull _ =>
    obtain ⟨frames, trace, there⟩ := receive_frames_along along ((receive_frames_loop_iff ..).1 rx)
      ((set_acquiring4_keeps_medium acquire).trans ((pull_phase_keeps_medium tcp udp firstPull).trans on)) nofun
      (set_acquiring4_keeps_ip_property (along.quiet _) acquire
        ((pull_phase_keeps_ip_property (along.quiet _).toIpPullKeeper tcp udp firstPull).1 configured))
    exact ⟨frames, trace, (pull_phase_keeps_ip_property (along.quiet _).toIpPullKeeper tcp udp lastPull).1
      (set_acquiring4_keeps_ip_property (along.quiet _) clear there)⟩

/-- **`poll` goes along the frames it read.** -/
theorem poll_ip_along {start out : State} (along : IpAlong (lm := lm) tcp udp start.ifaceState.stack.link.medium I)
    (deferral : ∀ read, DeferralKeeps start.ifaceState.stack.link.medium (I read))
    {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (begun : BegunWith start.ifaceState timestamp (I read)) :
    ∃ input frames, pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      I (read ++ frames.map (·.val)) out.ifaceState.stack.ip := by
  obtain ⟨input, mid, _, _, prepared, egress, _, _, same, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 run
  obtain ⟨frames, trace, there⟩ := before_egress_ip_along along prepared begun
  refine ⟨input, frames, prepared, trace, ?_⟩
  rw [← same]
  exact (egress_loop_keeps_ip_property (along.quiet _) ((pollBeforeEgress_medium_and_isIp prepared).1 ▸ deferral _) egress).1 there

/-- **`poll_ingress_single` goes along the frame it read.** -/
theorem poll_ingress_single_ip_along {start out : State} (along : IpAlong (lm := lm) tcp udp start.ifaceState.stack.link.medium I)
    {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (begun : BegunWith start.ifaceState timestamp (I read)) :
    ∃ eff timed cfg acquiring active asked frame,
      IngressSingleRun driver tcp udp timestamp start eff timed cfg acquiring active asked frame answer out ∧
      I (read ++ frame.toList.map (·.val)) out.ifaceState.stack.ip := by
  obtain ⟨eff, timed, cfg, acquiring, active, asked, frame, ran⟩ := ingress_single_run_iff.1 run
  refine ⟨eff, timed, cfg, acquiring, active, asked, frame, ran, ?_⟩
  obtain ⟨advance, routes, entry, _, receive⟩ := ran
  have on := begun_medium advance routes
  have configured := begun advance routes
  have first : I read asked.ifaceState.stack.ip ∧ asked.ifaceState.stack.link.medium = start.ifaceState.stack.link.medium := by
    cases entry with
    | matched _ pull | regular _ _ _ pull | acquiring _ _ _ pull _ =>
      exact ⟨(pull_phase_keeps_ip_property (along.quiet _).toIpPullKeeper tcp udp pull).1 configured,
        (pull_phase_keeps_medium tcp udp pull).trans on⟩
  cases receive with
  | empty _ => simpa using first.1
  | @frame _ _ _ entered delivered cleared _ _ _ _ _ _ _ _ _ _ enter deliver leave _ pull _ _ =>
    refine (pull_phase_keeps_ip_property (along.quiet _).toIpPullKeeper tcp udp pull).1 ?_
    change I _ cleared.ip
    have into : I read entered.ip ∧ entered.link.medium = start.ifaceState.stack.link.medium := by
      split at enter
      · exact ⟨set_acquiring4_keeps_ip_property (along.quiet _) enter first.1, (set_acquiring4_keeps_medium enter).trans first.2⟩
      · cases Library.ok_inj enter; exact first
    have got := along.frame into.2 deliver into.1
    split at leave
    · exact set_acquiring4_keeps_ip_property (along.quiet _) leave got
    · cases Library.ok_inj leave; exact got

variable {Q : StackEffect.StackIp im → Prop}

/-- `poll` keeps what every IP call keeps. -/
theorem poll_keeps_ip_property (keep : IpKeeper Q) {start out : State}
    (deferral : DeferralKeeps start.ifaceState.stack.link.medium Q) {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (begun : BegunWith start.ifaceState timestamp Q) : Q out.ifaceState.stack.ip :=
  have ⟨_, _, _, _, there⟩ := poll_ip_along (read := []) keep.along (fun _ => deferral) run begun
  there

/-- `poll_ingress_single` keeps what every IP call keeps. -/
theorem poll_ingress_single_keeps_ip_property (keep : IpKeeper Q) {start out : State}
    {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (begun : BegunWith start.ifaceState timestamp Q) : Q out.ifaceState.stack.ip :=
  have ⟨_, _, _, _, _, _, _, _, there⟩ := poll_ingress_single_ip_along (read := []) keep.along run begun
  there

#print axioms poll_ip_along
#print axioms poll_ingress_single_ip_along

end StackGlue.Poll
