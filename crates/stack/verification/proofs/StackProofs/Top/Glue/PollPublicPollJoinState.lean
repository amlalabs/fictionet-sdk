import StackProofs.Top.Glue.DeviceFramesKept
import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollPublicPollJoinReportsKept
import StackProofs.Top.Glue.PollPublicOnClock
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedContinuation
import StackProofs.Top.Glue.PollLinkDeviceFramesLower
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull

/-! # One step inside a public poll

`PublicPollAt` is what holds between any two native calls of a poll. A native step
takes it at one state and gives it back at the state it returned, with what it showed
in order: the Link, IP, TCP and UDP events of that one step, its device calls, and the
ends of datagrams. Steps chain, so a loop is one induction. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- What holds between two native calls of a poll is what holds between two public calls. -/
abbrev PublicPollAt (p : PublicProfile) (state : p.State) (m : PublicModel p) : Prop := PublicReached p state m

/-- The clock of a public state is far from the end of the times. -/
theorem PublicPollAt.clock_early {p : PublicProfile} {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) :
    state.ifaceState.stack.last_now.val < U64.max / 2 := by
  have most : state.ifaceState.stack.last_now.val ≤ U64.max / 1000 := at_.lower.maxTime
  rw [U64.max_eq] at most
  have : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  change _ ≤ 18446744073709551 at most
  omega

/-- What a transport turn needs besides: the IPv6 route cache is of this clock, Link is at its clock, and nothing that IP owes
is for the host itself. A lower drain that goes on gives it. And a report of IP `finds` its place, which a turn that sends
nothing does not need. -/
structure PublicTurnReady (p : PublicProfile) (state : p.State) (m : PublicModel p) (finds : Prop := True) : Prop where
  ip : IpEgressClockReadyAt state.ifaceState.stack.last_now state.ifaceState.stack.ip
  lower : ColdWildcardIngressLower m.base.link m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
    (unlimitedStack state.ifaceState.stack) m.linkLog m.linkEvents m.ipLog m.ipEvents
  settled : InsideSettled state.ifaceState.stack
  head : finds → HeadReady (StackEffect.Tx.ipMem p.ip) (callTime state.ifaceState.stack.last_now) state.ifaceState.stack.ip.host

/-- IP is ready for a packet to the host itself. -/
theorem PublicTurnReady.turn {p : PublicProfile} {state : p.State} {m : PublicModel p} (ready : PublicTurnReady p state m) :
    IpTurnReadyAt state.ifaceState.stack.last_now state.ifaceState.stack.ip :=
  { ready.ip with head := ready.head trivial }

open PublicObservation in
/-- A native step from `before` to `after` at the model `m`. `device` says which device
calls it made, and `extra` what else holds where it returned. Only a transport on bare IP
writes past the native Link. `T` is the clock the step ran at, the one it began with unless said: the
clock is `T` where it returned, and what it added to TCP's log is on that clock. `told` is what says of the step
that a transport heard something: the marks of the sockets unless said. -/
def PublicPollRan (p : PublicProfile) (before after : p.State) (m : PublicModel p)
    (device : List (PublicDeviceEvent p.D) → Prop) (extra : PublicModel p → Prop := fun _ => True)
    (T : PollClock := pollClock before) (told : Prop := SocketsMarked after.sockets) : Prop :=
  ∃ next seen, m.Follows seen next ∧ device (PublicObservation.device seen) ∧
    linkDeviceFrames (links seen) = deviceLinkFrames seen ∧
    (∀ op, .transmitted (.fromIp op) ∈ seen → m.base.medium = .Ip) ∧
    (∀ frame ∈ framesRead seen, frame.length ≤ before.ifaceState.stack.link.receive_limit.val) ∧
    (∀ frame ∈ framesOverLimit seen, before.ifaceState.stack.link.receive_limit.val < frame.length) ∧
    after.ifaceState.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit ∧
    PublicPollKept before after seen m told ∧
    PublicOnClock after m next T ∧ PublicPollAt p after next ∧ extra next

/-- No device call. -/
def PublicNoDevice {p : PublicProfile} (before after : p.State) (events : List (PublicDeviceEvent p.D)) : Prop :=
  events = [] ∧ after.dev = before.dev

/-- Writes only, each with what the device answered. -/
def PublicDeviceSent (p : PublicProfile) (now : fictionet_core.Time) (before after : p.State)
    (events : List (PublicDeviceEvent p.D)) : Prop :=
  ∃ writes : List (DeviceTransmitFrame p.D),
    TxGrantTrace p.driver now before.dev (writes.map DeviceTransmitFrame.operation) after.dev ∧
      events = writes.map .transmitted

/-- No frame came in the device calls that `d` tells of. -/
def NoFrameCame {p : PublicProfile} (d : List (PublicDeviceEvent p.D) → Prop) : Prop :=
  ∀ {events}, d events → ∀ {frame}, .received frame ∉ events

namespace NoFrameCame

variable {p : PublicProfile} {before after : p.State}

theorem nothing : NoFrameCame (p := p) (· = []) := by rintro _ rfl _ no; cases no

theorem noDevice : NoFrameCame (PublicNoDevice before after) := fun none_ => nothing none_.1

theorem sent {now : fictionet_core.Time} : NoFrameCame (PublicDeviceSent p now before after) := by
  rintro _ ⟨_, -, rfl⟩ _ came
  obtain ⟨_, -, no⟩ := List.mem_map.mp came
  cases no

theorem unread {d : List (PublicDeviceEvent p.D) → Prop} {seen : List (PublicObservation p)} (none_ : NoFrameCame d)
    (device : d (PublicObservation.device seen))
    (frames : linkDeviceFrames (PublicObservation.links seen) = PublicObservation.deviceLinkFrames seen) :
    PublicObservation.Unread seen := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun frame came => ?_
  obtain ⟨item, there, took⟩ := List.mem_filterMap.mp came
  have read : .received frame.bytes.val ∈ PublicObservation.deviceLinkFrames seen :=
    frames ▸ List.mem_filterMap.mpr ⟨item, there, by cases item <;> cases took <;> rfl⟩
  obtain ⟨event, here, is⟩ := List.mem_filterMap.mp read
  cases event with
  | received frame => exact none_ device (List.mem_filterMap.mpr ⟨_, here, rfl⟩)
  | _ => cases is

end NoFrameCame

/-- Frames taken and released, up to the first time the device had none. -/
def PublicDeviceTook (p : PublicProfile) (now : fictionet_core.Time) (before after : p.State)
    (events : List (PublicDeviceEvent p.D)) : Prop :=
  ∃ frames, RxDeviceTrace p.driver now before.dev frames after.dev ∧ events = frames.map .received

open PublicObservation in
/-- `PublicPollRan` with the model after it and what was seen. -/
structure PublicPollSeen (p : PublicProfile) (before after : p.State) (m : PublicModel p)
    (device_ : List (PublicDeviceEvent p.D) → Prop) (next : PublicModel p) (seen : List (PublicObservation p))
    (T : PollClock := pollClock before) (told : Prop := SocketsMarked after.sockets) : Prop where
  follows : m.Follows seen next
  device : device_ (device seen)
  frames : linkDeviceFrames (links seen) = deviceLinkFrames seen
  bypass : ∀ op, .transmitted (.fromIp op) ∈ seen → m.base.medium = .Ip
  read : ∀ frame ∈ framesRead seen, frame.length ≤ before.ifaceState.stack.link.receive_limit.val
  overLimit : ∀ frame ∈ framesOverLimit seen, before.ifaceState.stack.link.receive_limit.val < frame.length
  limit : after.ifaceState.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit
  quiet : PublicPollKept before after seen m told
  timed : PublicOnClock after m next T
  there : PublicPollAt p after next

/-- The stack's clock is the interface's in milliseconds at every reached state, so a step that left the
interface's clock left the stack's. -/
theorem PublicPollAt.sameClock {p : PublicProfile} {before : p.State} {m next : PublicModel p} {after : p.Iface}
    (at_ : PublicPollAt p before m) (there : PublicLowerReached p after next)
    (now : after.now = before.ifaceState.now) : after.stack.last_now = before.ifaceState.stack.last_now := by
  have read := there.timeRead
  rw [now] at read
  exact Library.ok_inj (read.symm.trans at_.lower.timeRead)

theorem PublicPollSeen.trans {p : PublicProfile} {a b c : p.State} {m mid last : PublicModel p}
    {d₁ d₂ d : List (PublicDeviceEvent p.D) → Prop} {seen₁ seen₂ : List (PublicObservation p)} {T : PollClock}
    {told₁ told₂ : Prop}
    (first : PublicPollSeen p a b m d₁ mid seen₁ T told₁)
    (next : PublicPollSeen p b c mid d₂ last seen₂ (pollClock b) told₂)
    (device : ∀ x y, d₁ x → d₂ y → d (x ++ y)) (carry : told₁ → SocketsMarked b.sockets ∨ told₂) :
    PublicPollSeen p a c m d last (seen₁ ++ seen₂) T told₂ := by
  obtain ⟨follows₁, device₁, frames₁, bypass₁, read₁, over₁, limit₁, quiet₁, timed₁, at₁⟩ := first
  obtain ⟨follows₂, device₂, frames₂, bypass₂, read₂, over₂, limit₂, quiet₂, timed₂, at₂⟩ := next
  refine ⟨follows₁.trans follows₂, ?_, ?_, ?_, ?_, ?_, limit₂.trans limit₁,
    quiet₁.trans follows₁ at₁.tcp quiet₂ carry timed₂.time timed₂.micros, timed₁.trans timed₂ follows₁.base, at₂⟩
  · simpa only [PublicObservation.device, List.filterMap_append] using device _ _ device₁ device₂
  · simp only [PublicObservation.links_append, linkDeviceFrames_append, PublicObservation.deviceLinkFrames_append,
      frames₁, frames₂]
  · intro op here
    rcases List.mem_append.mp here with here | here
    · exact bypass₁ op here
    · rw [← follows₁.base]; exact bypass₂ op here
  · intro frame here
    rw [PublicObservation.framesRead, List.filterMap_append] at here
    rcases List.mem_append.mp here with here | here
    · exact read₁ _ here
    · exact limit₁ ▸ read₂ _ here
  · intro frame here
    rw [PublicObservation.framesOverLimit, List.filterMap_append] at here
    rcases List.mem_append.mp here with here | here
    · exact over₁ _ here
    · exact limit₁ ▸ over₂ _ here

theorem PublicPollRan.then {p : PublicProfile} {a b c : p.State} {m : PublicModel p}
    {d₁ d₂ d : List (PublicDeviceEvent p.D) → Prop} {e₁ e₂ : PublicModel p → Prop} {T : PollClock} {told₁ told₂ : Prop}
    (first : PublicPollRan p a b m d₁ e₁ T told₁)
    (next : ∀ m', PublicPollAt p b m' → e₁ m' → PublicPollRan p b c m' d₂ e₂ (pollClock b) told₂)
    (device : ∀ x y, d₁ x → d₂ y → d (x ++ y))
    (carry : told₁ → SocketsMarked b.sockets ∨ told₂ := by exact .inl) : PublicPollRan p a c m d e₂ T told₂ := by
  obtain ⟨mid, seen₁, follows₁, device₁, frames₁, bypass₁, read₁, over₁, limit₁, quiet₁, timed₁, at₁, extra₁⟩ := first
  obtain ⟨last, seen₂, follows₂, device₂, frames₂, bypass₂, read₂, over₂, limit₂, quiet₂, timed₂, at₂, extra₂⟩ := next
    mid at₁ extra₁
  have both := PublicPollSeen.trans ⟨follows₁, device₁, frames₁, bypass₁, read₁, over₁, limit₁, quiet₁, timed₁, at₁⟩
    ⟨follows₂, device₂, frames₂, bypass₂, read₂, over₂, limit₂, quiet₂, timed₂, at₂⟩ device carry
  exact ⟨last, _, both.follows, both.device, both.frames, both.bypass, both.read, both.overLimit, both.limit,
    both.quiet, both.timed,
    at₂, extra₂⟩

theorem PublicPollRan.still {p : PublicProfile} {state : p.State} {m : PublicModel p} {e : PublicModel p → Prop}
    (at_ : PublicPollAt p state m) (extra : e m) : PublicPollRan p state state m (PublicNoDevice state state) e := by
  exact ⟨m, [], .refl m, ⟨rfl, rfl⟩, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here), (fun _ here =>
    nomatch here), rfl, .of_none rfl rfl (.refl _), .same rfl rfl rfl rfl, at_, extra⟩

/-- Whether a device event is a frame that came. -/
def brought {D : Type} : PublicDeviceEvent D → Bool
  | .received _ => true
  | _ => false

/-- Link takes no more frames than the device gave. -/
theorem arrivals_le_brought {p : PublicProfile} {s s' : p.State} {m : PublicModel p}
    {device : List (PublicDeviceEvent p.D) → Prop} {T : PollClock} {told : Prop}
    {next : PublicModel p} {seen : List (PublicObservation p)} (ran : PublicPollSeen (T := T) (told := told) p s s' m device next
        seen) :
    (arrivals (PublicObservation.links seen)).length ≤ (PublicObservation.device seen).countP brought := by
  have alike := ran.frames.trans (deviceLinkFrames_keptAt seen ran.read ran.overLimit)
  let came : LinkDeviceFrame → Bool := fun | .received _ => true | _ => false
  have left (es : List PollLinkEv) : (arrivals es).length = (linkDeviceFrames es).countP came := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | down d | below d | offered d =>
        cases d <;> first | exact ih | exact (congrArg (· + 1) ih).trans (List.countP_cons_of_pos (by rfl)).symm
      | _ => exact ih
  rw [left, alike]
  generalize PublicObservation.device seen = es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases e with
    | received f =>
      by_cases short : f.val.length ≤ s.ifaceState.stack.link.receive_limit.val <;>
        simp [List.countP_cons, keptAt, short, came, brought] at ih ⊢ <;> omega
    | _ => simpa [keptAt, came, brought] using ih

#print axioms PublicPollRan.then
#print axioms PublicPollRan.still

end StackGlue.Poll
