import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderLoop
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import Batteries.Tactic.OpenPrivate

/-! # The device calls of the receives, and of the three calls that poll

The receive loop takes and releases every frame, also one past the receive limit, up to the
first time the device has none. `poll_ingress_single` asks for one frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

open private receiveAndPull acquisitionBeforeEgress from StackProofs.Top.Glue.PollPublicRun

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem receive_run {dev next : D} {answer : Option (Slice U8)}
    (receive : driver.receive dev now = ok (answer, next)) (l : List (PublicDeviceEntry D)) :
    (recordingDevice driver).receive (dev, l) now = ok (answer, next, l ++ [.received now dev answer next]) := by
  simp only [recordingDevice, receive, Std.bind_ok, uncurry_apply_pair]

private theorem release_run {dev next : D} (release : driver.release dev = ok next) (l : List (PublicDeviceEntry D)) :
    (recordingDevice driver).release (dev, l) = ok (next, l ++ [.released dev next]) := by
  simp only [recordingDevice, release, Std.bind_ok]

private theorem nothing_run {dev next : D} (receive : driver.receive dev now = ok (none, next)) :
    PublicRecordedRun driver now dev next fun a b =>
      (recordingDevice driver).receive (dev, a) now = ok (none, next, b) :=
  ⟨_, _, .nothing receive (.done _), fun _ here => by rw [List.mem_singleton.mp here]; rfl, receive_run receive⟩

private theorem frame_run {dev lent next : D} {frame : Slice U8}
    (receive : driver.receive dev now = ok (some frame, lent)) (release : driver.release lent = ok next) :
    PublicRecordedRun driver now dev next fun a b => ∃ mid,
      (recordingDevice driver).receive (dev, a) now = ok (some frame, lent, mid) ∧
      (recordingDevice driver).release (lent, mid) = ok (next, b) :=
  ⟨_, _, .received (limit := core.num.Usize.MAX) receive release (.done _),
    fun _ here => by rw [List.mem_singleton.mp here]; rfl,
    fun l => ⟨_, receive_run receive l, by rw [release_run release, List.append_assoc]; rfl⟩⟩

theorem receive_loop_recorded {isIp acquiring : Bool} {s : ifaceOn! lm im} {dev : D} {set : Socks}
    {before : Bool} {result : Bool × ifaceOn! lm im × D × Socks}
    (run : ReceiveLoopRun isIp acquiring driver tcp udp now s dev set before result) :
    PublicRecordedRun driver now dev result.2.2.1 fun a b =>
      ReceiveLoopRun isIp acquiring (recordingDevice driver) tcp udp now s (dev, a) set before
        (result.1, result.2.1, (result.2.2.1, b), result.2.2.2) := by
  induction run with
  | stop none_ => exact (nothing_run none_).imp fun _ _ => .stop
  | step some_ delivered release _ ih =>
    exact (frame_run some_ release).then ih fun _ _ _ ⟨_, taken, released⟩ rest => .step taken delivered released rest

private theorem receive_frames_recorded {isIp acquiring received : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : Socks}
    (returned : iface.ingress.InterfaceOf.receive_frames isIp acquiring lm.mem im.mem driver tcp udp s now dev set =
      ok (received, s', dev', set')) :
    PublicRecordedRun driver now dev dev' fun a b =>
      iface.ingress.InterfaceOf.receive_frames isIp acquiring lm.mem im.mem (recordingDevice driver) tcp udp s now (dev, a) set =
        ok (received, s', (dev', b), set') :=
  (receive_loop_recorded ((receive_frames_loop_iff isIp acquiring driver tcp udp now s dev set false _).1 returned)).imp
    fun a _ again => (receive_frames_loop_iff isIp acquiring (recordingDevice driver) tcp udp now s (dev, a) set false
      _).2 again

/-- What egress starts from, with this list beside the device. -/
abbrev PollEgressInput.recorded (input : Input) (entries : List (PublicDeviceEntry D)) :
    PollEgressInput lm im (D × List (PublicDeviceEntry D)) TM UM TE UE B G C O U P Rows Addr :=
  ⟨input.state.recorded entries, input.now, input.isIp, input.received, input.udpEmpty⟩

private theorem receive_and_pull_recorded {isIp : Bool} {start : State} {input : Input}
    (returned : receiveAndPull driver tcp udp isIp start now = ok input) : input.now = now ∧
    PublicRecordedRun driver now start.dev input.state.dev fun a b =>
      receiveAndPull (recordingDevice driver) tcp udp isIp (start.recorded a) now = ok (input.recorded b) := by
  unfold receiveAndPull at returned
  obtain ⟨⟨_, _, _⟩, pull0, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨_, _, _, _⟩, receive, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨_, _, _⟩, pull, returned⟩ := Library.bind_ok_inv returned
  cases Library.ok_inj returned
  refine ⟨rfl, (receive_frames_recorded receive).imp fun _ _ again => ?_⟩
  unfold receiveAndPull
  simp only [pull0, again, pull, Std.bind_ok, uncurry_apply_pair]

private theorem acquisition_recorded {start : State} {input : Input}
    (returned : acquisitionBeforeEgress driver tcp udp start now = ok input) : input.now = now ∧
    PublicRecordedRun driver now start.dev input.state.dev fun a b =>
      acquisitionBeforeEgress (recordingDevice driver) tcp udp (start.recorded a) now = ok (input.recorded b) := by
  unfold acquisitionBeforeEgress at returned
  obtain ⟨⟨_, _⟩, prepare, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨_, _, _⟩, pull, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨_, _⟩, prepareAgain, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨_, acquire, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨_, _, _, _⟩, receive, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨_, clear, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨_, _, _⟩, pullAgain, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨_, medium, returned⟩ := Library.bind_ok_inv returned
  cases Library.ok_inj returned
  refine ⟨rfl, (receive_frames_recorded receive).imp fun _ _ again => ?_⟩
  unfold acquisitionBeforeEgress
  simp only [prepare, pull, prepareAgain, acquire, again, clear, pullAgain, medium, Std.bind_ok, uncurry_apply_pair]

/-- All of a poll before egress: the true receives, each with its release. -/
theorem poll_before_egress_recorded {start : State} {timestamp : fictionet_core.Time} {input : Input}
    (returned : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    PublicRecordedRun driver input.now start.dev input.state.dev fun a b =>
      pollBeforeEgress (recordingDevice driver) tcp udp (start.recorded a) timestamp = ok (input.recorded b) := by
  unfold pollBeforeEgress at returned ⊢
  obtain ⟨isIp, medium, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨tick, timed, clocked⟩, advance, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨cfg, routes, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨generation, read, returned⟩ := Library.bind_ok_inv returned
  simp only [medium, advance, routes, read, Std.bind_ok, uncurry_apply_pair]
  have received {sockets : Socks} {entry : ifaceOn! lm im}
      (ran : receiveAndPull driver tcp udp isIp ⟨entry, start.dev, sockets⟩ tick = ok input) :
      PublicRecordedRun driver input.now start.dev input.state.dev fun a b =>
        receiveAndPull (recordingDevice driver) tcp udp isIp ⟨entry, (start.dev, a), sockets⟩ tick =
          ok (input.recorded b) := by
    obtain ⟨same, run⟩ := receive_and_pull_recorded ran
    rw [same]; exact run
  by_cases differs : (clocked.config_gen != generation) = true
  · simp only [differs, ↓reduceIte] at returned ⊢
    obtain ⟨bootstrap, asked, returned⟩ := Library.bind_ok_inv returned
    simp only [asked, Std.bind_ok]
    cases bootstrap with
    | true =>
      simp only [↓reduceIte] at returned ⊢
      obtain ⟨same, run⟩ := acquisition_recorded returned
      rw [same]; exact run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢
      obtain ⟨synced, sync, returned⟩ := Library.bind_ok_inv returned
      simp only [sync, Std.bind_ok]
      exact received returned
  · simp only [differs] at returned ⊢
    exact received returned

/-- A native run over the device is one over the recording device, from the empty list. -/
private theorem PublicRecordedRun.list {dev next : D}
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicRecordedRun driver now dev next again) : ∃ entries, again [] entries := by
  obtain ⟨entries, _, _, _, all⟩ := run
  exact ⟨entries, by simpa only [List.nil_append] using all []⟩

/-- The native `poll`. The receives are all before the attempts to send. -/
theorem poll_recorded {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ eff, PublicRecordedRun driver eff start.dev out.dev fun a b =>
      iface.InterfaceOf.poll lm.mem im.mem (recordingDevice driver) tcp udp start.ifaceState timestamp (start.dev, a) start.sockets =
        ok (answer, (out.recorded b).toTuple) := by
  obtain ⟨input, mid, changed, swept, prepared, loop, sweep, result, sameIface, sameDev⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  refine ⟨input.now, (poll_before_egress_recorded prepared).then (sameDev ▸ egress_loop_recorded loop)
    fun a b c entered looped => ?_⟩
  exact (public_poll_run_iff (recordingDevice driver) tcp udp (start.recorded a) (out.recorded c) timestamp answer).2
    ⟨input.recorded b, mid.recorded c, changed, swept, entered, looped, sweep, result, sameIface,
      congrArg (·, c) sameDev⟩

/-- The native `poll_egress` takes no frame. -/
theorem poll_egress_recorded {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (returned : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff, PublicRecordedRun driver eff start.dev out.dev fun a b =>
      iface.egress.InterfaceOf.poll_egress lm.mem im.mem (recordingDevice driver) tcp udp start.ifaceState timestamp (start.dev, a)
        start.sockets = ok (answer, (out.recorded b).toTuple) := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, run⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 returned
  have loop := egress_loop_recorded run.loop
  have same : out.dev = mid.dev := by rw [run.final]
  rw [run.device, ← same] at loop
  refine ⟨eff, loop.imp fun a b again => ?_⟩
  refine (standalone_egress_run_iff (recordingDevice driver) tcp udp (start := start.recorded a)
    (out := out.recorded b)).2 ⟨eff, timed, cfg, synced, isIp, entry.recorded a, mid.recorded b, changed, swept, ?_⟩
  exact ⟨run.advance, run.routes, run.entered, congrArg (·, a) run.device, run.medium, again, run.sweep, run.answer,
    by rw [run.final]⟩

/-- The native `poll_ingress_single` asks for one frame, and sends none. -/
theorem poll_ingress_single_recorded {start out : State} {timestamp : fictionet_core.Time}
    {answer : iface.PollIngressSingleResult}
    (returned : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff, PublicRecordedRun driver eff start.dev out.dev fun a b =>
      iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem (recordingDevice driver) tcp udp start.ifaceState timestamp
        (start.dev, a) start.sockets = ok (answer, (out.recorded b).toTuple) := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, run⟩ := ingress_single_run_iff.1 returned
  have received : PublicRecordedRun driver eff ready.dev out.dev fun a b =>
      IngressSingleReceive (recordingDevice driver) tcp udp acquiring active eff (ready.recorded a) frame answer
        (out.recorded b) := by
    cases run.receive with
    | empty receive total finish totalAfter =>
      exact (nothing_run receive).imp fun a _ again => .empty (ready := ready.recorded a) again total finish totalAfter
    | frame receive total enter deliver leave release pull finish totalAfter =>
      exact (frame_run receive release).imp fun a _ ⟨_, taken, released⟩ =>
        .frame (ready := ready.recorded a) taken total enter deliver leave released pull finish totalAfter
  rw [run.device] at received
  refine ⟨eff, received.imp fun a b again => ?_⟩
  exact (ingress_single_run_iff (start := start.recorded a) (out := out.recorded b)).2
    ⟨eff, timed, cfg, acquiring, active, ready.recorded a, frame, run.advance, run.routes, run.entry,
      congrArg (·, a) run.device, again⟩

#print axioms receive_loop_recorded
#print axioms poll_recorded
#print axioms poll_egress_recorded
#print axioms poll_ingress_single_recorded

end StackGlue.Poll
