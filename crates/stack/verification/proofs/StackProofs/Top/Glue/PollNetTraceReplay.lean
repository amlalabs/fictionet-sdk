import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollDeviceGrantTrace
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollNetTraceIpSteps
import StackProofs.Top.Glue.PollNetTraceStepsMade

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
      iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed) ∧
      TxGrantTrace p.driver eff before.dev (writes.map DeviceTransmitFrame.operation) next.dev ∧
      events = writes.map .transmitted
  | .pollIngressSingle timestamp answer next _ => ∃ eff timed cfg acquiring active ready frame,
      IngressSingleRun p.driver p.tcp p.udp timestamp before eff timed cfg acquiring active ready frame answer next ∧
      events = frame.toList.map .received
  | _ => events = []

open PublicObservation in
/-- What a native run from `before` showed: the model moved by exactly that, the device events are those
`onDevice` names, Link counts the same frames, and the receive limit chose between the frames. -/
structure PublicStepValid (p : PublicProfile) (before : p.State) (onDevice : List (PublicDeviceEvent p.D) → Prop)
    (onIp : List (IpStepMade p.ip p.TransportTurn) → Prop) (start next : PublicModel p)
    (seen : List (PublicObservation p)) : Prop where
  follows : start.Follows seen next
  device : onDevice (device seen)
  /-- The calls of IP under the steps that made them, and what these steps did. -/
  ipSteps : ∃ rows, onIp (rows.map (·.step)) ∧ PublicStepsMade p rows start seen next
  frames : linkDeviceFrames (links seen) = deviceLinkFrames seen
  /-- Only a transport on bare IP writes past the native Link. -/
  bypass : ∀ op, .transmitted (.fromIp op) ∈ seen → before.ifaceState.stack.link.medium = .Ip
  read : ∀ frame ∈ framesRead seen, frame.length ≤ before.ifaceState.stack.link.receive_limit.val
  overLimit : ∀ frame ∈ framesOverLimit seen, before.ifaceState.stack.link.receive_limit.val < frame.length

/-- What a call showed, on the device and at IP as its own run did. The call itself holds its inputs, its answer
and its run. -/
abbrev PublicCall.Valid (p : PublicProfile) {before after : p.State} (call : PublicCall p before after)
    (start next : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  PublicStepValid p before call.DeviceCalls call.IpSteps start next seen

/-- A run that took nothing from the device, and then one that did not either. -/
theorem PublicStepValid.then_still {p : PublicProfile} {before mid : p.State}
    {onIp onIp₁ onIp₂ : List (IpStepMade p.ip p.TransportTurn) → Prop} {start middle next : PublicModel p}
    {first later : List (PublicObservation p)} (one : PublicStepValid p before (· = []) onIp₁ start middle first)
    (two : PublicStepValid p mid (· = []) onIp₂ middle next later) (steps : ∀ a b, onIp₁ a → onIp₂ b → onIp (a ++ b)) :
    PublicStepValid p before (· = []) onIp start next (first ++ later) := by
  have silent : PublicObservation.device later = [] := two.device
  have untouched := List.filterMap_eq_nil_iff.mp silent
  have untouched₁ := List.filterMap_eq_nil_iff.mp (show PublicObservation.device first = [] from one.device)
  have none_ {o : PublicObservation p} (here : o ∈ first ++ later) := (List.mem_append.mp here).elim (untouched₁ o) (untouched o)
  obtain ⟨rows, made, ran⟩ := one.ipSteps
  obtain ⟨rows', made', ran'⟩ := two.ipSteps
  exact {
    follows := one.follows.trans two.follows
    device := List.filterMap_eq_nil_iff.mpr fun _ here => none_ here
    ipSteps := ⟨rows ++ rows', by rw [List.map_append]; exact steps _ _ made made', ran.trans ran'⟩
    frames := by simp only [PublicObservation.links_append, linkDeviceFrames_append,
      PublicObservation.deviceLinkFrames_append, one.frames, two.frames]
    bypass := fun _ here => nomatch none_ here
    read := fun _ here => by
      obtain ⟨_, there, is_⟩ := List.mem_filterMap.mp here
      split at is_
      · exact nomatch none_ there
      · exact nomatch is_
    overLimit := fun _ here => by
      obtain ⟨_, there, is_⟩ := List.mem_filterMap.mp here
      split at is_
      · exact nomatch none_ there
      · exact nomatch is_ }

open PublicObservation in
/-- A run without a step that can call IP: it gives IP no unit and ends no datagram. -/
theorem PublicStepValid.stepless {p : PublicProfile} {before : p.State} {onDevice : List (PublicDeviceEvent p.D) → Prop}
    {onIp : List (IpStepMade p.ip p.TransportTurn) → Prop}
    {start next : PublicModel p} {seen : List (PublicObservation p)} (follows : start.Follows seen next)
    (device_ : onDevice (PublicObservation.device seen)) (ip : onIp []) (linkLog : next.linkLog = start.linkLog)
    (owed : next.owed = start.owed)
    (ipEvents : next.ipEvents = start.ipEvents) (ended : next.ended = start.ended)
    (accepted : start.accepted.map (·.accepted) <+: next.accepted.map (·.accepted))
    (unlinked : links seen = []) (frames : linkDeviceFrames (links seen) = deviceLinkFrames seen)
    (bypass : ∀ op, .transmitted (.fromIp op) ∈ seen → before.ifaceState.stack.link.medium = .Ip)
    (read : ∀ frame ∈ framesRead seen, frame.length ≤ before.ifaceState.stack.link.receive_limit.val)
    (overLimit : ∀ frame ∈ framesOverLimit seen, before.ifaceState.stack.link.receive_limit.val < frame.length)
    (silent : PublicSentStill start next := by exact rfl) : PublicStepValid p before onDevice onIp start next seen :=
  ⟨follows, device_, ⟨[], ip, .none follows (.same linkLog) owed (.same ipEvents) ended accepted unlinked silent⟩, frames, bypass,
      read, overLimit⟩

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

/-- The steps of a whole trace that can call IP: those of its first call, then those of the rest. -/
def PublicTrace.IpSteps {p : PublicProfile} : {before after : p.State} → PublicTrace p before after →
    List (IpStepMade p.ip p.TransportTurn) → Prop
  | _, _, .nil _, steps => steps = []
  | _, _, .cons call rest, steps => ∃ first later, call.IpSteps first ∧ rest.IpSteps later ∧ steps = first ++ later

/-- A trace has one list of them. -/
theorem PublicTrace.IpSteps.one {p : PublicProfile} {before after : p.State} {calls : PublicTrace p before after}
    {a b : List (IpStepMade p.ip p.TransportTurn)} (x : calls.IpSteps a) (y : calls.IpSteps b) : a = b := by
  induction calls generalizing a b with
  | nil => exact Eq.trans x (Eq.symm y)
  | cons call rest ih =>
    obtain ⟨_, _, first, later, rfl⟩ := x
    obtain ⟨_, _, first', later', rfl⟩ := y
    rw [first.one first', ih later later']

/-- The model went on by the steps of the trace's own list. -/
theorem PublicReplay.ipSteps {p : PublicProfile} {before after : p.State} {calls : PublicTrace p before after}
    {start final : PublicModel p} {seen : List (PublicObservation p)} (replay : PublicReplay p calls start final seen) :
    ∃ rows, calls.IpSteps (rows.map (·.step)) ∧ PublicStepsMade p rows start seen final := by
  induction replay with
  | nil _ model => exact ⟨[], rfl, .none (.refl model) (.same rfl) rfl (.same rfl) rfl List.prefix_rfl rfl⟩
  | cons step _ ih =>
    obtain ⟨first, made, ran⟩ := step.ipSteps
    obtain ⟨later, made', ran'⟩ := ih
    exact ⟨first ++ later, ⟨_, _, made, made', List.map_append ..⟩, ran.trans ran'⟩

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
