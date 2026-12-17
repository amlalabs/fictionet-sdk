import StackProofs.Top.Glue.PollNetTraceCall
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollDeviceGrantTrace
import StackProofs.Top.Glue.PollPublicIngressSingleRun

/-! # Finite traces of public calls, and their replay in the model -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A finite sequence of public calls. Each starts at the state the one before it
returned. -/
inductive PublicTrace (p : PublicProfile) : p.State → p.State → Type where
  | nil (state : p.State) : PublicTrace p state state
  | cons {before middle after : p.State} (call : PublicCall p before middle)
      (rest : PublicTrace p middle after) : PublicTrace p before after

/-- What crossed the device, in order. -/
inductive PublicDeviceEvent (D : Type) where
  | received (frame : Slice U8)
  | transmitted (write : DeviceTransmitFrame D)

namespace PublicObservation

variable {p : PublicProfile}

def device (seen : List (PublicObservation p)) : List (PublicDeviceEvent p.D) :=
  seen.filterMap fun
    | .received f | .overLimit f => some (.received f)
    | .transmitted w => some (.transmitted w)
    | _ => none

def framesRead (seen : List (PublicObservation p)) : List (Slice U8) :=
  seen.filterMap fun | .received f => some f | _ => none

def framesOverLimit (seen : List (PublicObservation p)) : List (Slice U8) :=
  seen.filterMap fun | .overLimit f => some f | _ => none

end PublicObservation

/-- What the native run of the call took from the device and wrote to it, read from that
run: its own clock, its own intermediate state, and each receive, release and
transmit it made. A call that takes no device shows nothing. -/
def PublicCall.DeviceCalls {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (events : List (PublicDeviceEvent p.D)) : Prop :=
  match call with
  | .poll timestamp _ next _ => ∃ input frames, ∃ writes : List (DeviceTransmitFrame p.D),
      pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input ∧
      RxDeviceTrace p.driver input.now before.dev frames input.state.dev ∧
      TxGrantTrace p.driver input.now input.state.dev (writes.map DeviceTransmitFrame.operation) next.dev ∧
      events = frames.map .received ++ writes.map .transmitted
  | .pollEgress timestamp _ next _ => ∃ eff timed, ∃ writes : List (DeviceTransmitFrame p.D),
      iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (eff, timed) ∧
      TxGrantTrace p.driver eff before.dev (writes.map DeviceTransmitFrame.operation) next.dev ∧
      events = writes.map .transmitted
  | .pollIngressSingle timestamp answer next _ => ∃ eff timed cfg acquiring active ready frame,
      IngressSingleRun p.driver p.tcp p.udp timestamp before eff timed cfg acquiring active ready frame answer next ∧
      events = frame.toList.map .received
  | _ => events = []

/-- The native calls of IP the call made, each with the clock it was given and the IP layer
before and after it. A setter of the stack is one call of IP, at the stack's last clock. A
poll makes as many as it needs: the list is a chain of literal calls from the IP layer
before it to the one after, and which step of the poll made each is not said. Any other
call makes none, so IP is then the very same. -/
def PublicCall.IpCalls {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (calls : List (IpCallAt p.R p.MB)) : Prop :=
  match call with
  | .poll .. | .pollEgress .. | .pollIngressSingle .. | .pollMaintenance .. => True
  | .configure asked answer .. => calls =
      [⟨.configure asked.v4 asked.n4 asked.v6 asked.n6 asked.routing answer, before.ifaceState.stack.last_now, before.ifaceState.stack.ip, after.ifaceState.stack.ip⟩]
  | .setAnyIp on .. => calls =
      [⟨.setAnyIp on, before.ifaceState.stack.last_now, before.ifaceState.stack.ip, after.ifaceState.stack.ip⟩]
  | .setReassemblyTimeout ms .. => calls =
      [⟨.setReassembly ms, before.ifaceState.stack.last_now, before.ifaceState.stack.ip, after.ifaceState.stack.ip⟩]
  | .joinGroup4 group answer .. => calls =
      [⟨.join4 group answer, before.ifaceState.stack.last_now, before.ifaceState.stack.ip, after.ifaceState.stack.ip⟩]
  | .joinGroup6 group answer .. => calls =
      [⟨.join6 group answer, before.ifaceState.stack.last_now, before.ifaceState.stack.ip, after.ifaceState.stack.ip⟩]
  | .leaveGroup4 group answer .. => calls =
      [⟨.leave4 group answer, before.ifaceState.stack.last_now, before.ifaceState.stack.ip, after.ifaceState.stack.ip⟩]
  | .leaveGroup6 group answer .. => calls =
      [⟨.leave6 group answer, before.ifaceState.stack.last_now, before.ifaceState.stack.ip, after.ifaceState.stack.ip⟩]
  | _ => calls = []

open PublicObservation in
/-- What the call showed: the model moved by exactly that, the device events are those of
this native run, Link counts the same frames, and the receive limit chose between the
frames. The call itself holds its inputs, its answer and its run. -/
structure PublicCall.Valid (p : PublicProfile) {before after : p.State} (call : PublicCall p before after)
    (start next : PublicModel p) (seen : List (PublicObservation p)) : Prop where
  follows : start.Follows seen next
  device : call.DeviceCalls (device seen)
  /-- The book of the control messages went on by exactly those calls of IP. -/
  ipCalls : ∃ calls, call.IpCalls calls ∧ IpOwedCalls calls start.owed.ip start.owed.book next.owed.ip next.owed.book
  frames : linkDeviceFrames (links seen) = deviceLinkFrames seen
  /-- Only a transport on bare IP writes past the native Link. -/
  bypass : ∀ op, .transmitted (.fromIp op) ∈ seen → before.ifaceState.stack.link.medium = .Ip
  read : ∀ frame ∈ framesRead seen, frame.length ≤ before.ifaceState.stack.link.receive_limit.val
  overLimit : ∀ frame ∈ framesOverLimit seen, before.ifaceState.stack.link.receive_limit.val < frame.length

/-- The law of one call at one reached state. -/
def PublicCall.Steps {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (start : PublicModel p) : Prop :=
  ∃ next seen, call.Valid p start next seen ∧ PublicReached p after next

/-- The answers and observations of one native sequence, in order. -/
inductive PublicReplay (p : PublicProfile) : {before after : p.State} → PublicTrace p before after →
    PublicModel p → PublicModel p → List (PublicObservation p) → Prop where
  | nil (state : p.State) (model : PublicModel p) : PublicReplay p (.nil state) model model []
  | cons {before middle after : p.State} {call : PublicCall p before middle} {rest : PublicTrace p middle after}
      {start next final : PublicModel p} {head tail : List (PublicObservation p)}
      (step : call.Valid p start next head) (continued : PublicReplay p rest next final tail) :
      PublicReplay p (.cons call rest) start final (head ++ tail)

theorem PublicReplay.follows {p : PublicProfile} {before after : p.State} {calls : PublicTrace p before after}
    {start final : PublicModel p} {seen : List (PublicObservation p)}
    (replay : PublicReplay p calls start final seen) : start.Follows seen final := by
  induction replay with
  | nil _ model => exact .refl model
  | cons step _ ih => exact step.follows.trans ih

theorem PublicReplay.frames {p : PublicProfile} {before after : p.State} {calls : PublicTrace p before after}
    {start final : PublicModel p} {seen : List (PublicObservation p)}
    (replay : PublicReplay p calls start final seen) :
    linkDeviceFrames (PublicObservation.links seen) = PublicObservation.deviceLinkFrames seen := by
  induction replay with
  | nil => rfl
  | cons step _ ih => simp only [PublicObservation.links_append, linkDeviceFrames_append,
      PublicObservation.deviceLinkFrames_append, step.frames, ih]

/-- Laws for the calls give the replay of every finite sequence of them. -/
theorem public_trace_replays {p : PublicProfile}
    (laws : ∀ {before after : p.State} (call : PublicCall p before after) {model : PublicModel p},
      PublicReached p before model → call.Steps model)
    {initial final : p.State} (calls : PublicTrace p initial final) {model : PublicModel p}
    (reached : PublicReached p initial model) :
    ∃ last seen, PublicReplay p calls model last seen ∧ PublicReached p final last := by
  induction calls generalizing model with
  | nil state => exact ⟨model, [], .nil state model, reached⟩
  | cons call _ ih =>
    obtain ⟨next, head, valid, there⟩ := laws call reached
    obtain ⟨last, tail, replay, done⟩ := ih there
    exact ⟨last, head ++ tail, .cons valid replay, done⟩

#print axioms PublicReplay.follows
#print axioms PublicReplay.frames
#print axioms public_trace_replays

end StackGlue.Poll
