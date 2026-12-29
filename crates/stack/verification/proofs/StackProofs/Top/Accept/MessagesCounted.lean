import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.CallsLeaveIp
import StackProofs.Top.Accept.MessagesBrought
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Accept.SettingsTold
import StackProofs.Top.Glue.PollIpIdle
import StackProofs.Top.Glue.PollIpNoWaitKept
import StackProofs.Top.Glue.PollNativeErrorsCounted4Start
import StackProofs.Top.Glue.PollPublicRoutesInstalled

/-! # What the frames that came tell of IP, at every public call

What `FramesTell` says of the frames that came holds when the stack is made and after every public call on bare IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

/-- What the device lends from one state on is one list of frames. -/
theorem rx_frames_unique {D : Type} {driver : device.Device D} {now : time.Instant} {dev one two : D}
    {frames others : List (Slice U8)} (first : RxDeviceTrace driver now dev frames one)
    (second : RxDeviceTrace driver now dev others two) : frames = others := by
  induction first generalizing others with
  | none ran =>
    cases second with
    | none => rfl
    | frame other => cases Library.ok_pair_inj (ran.symm.trans other) |>.1
  | frame ran release _ ih =>
    cases second with
    | none other => cases Library.ok_pair_inj (ran.symm.trans other) |>.1
    | frame other release' rest =>
      obtain ⟨same, rfl⟩ := Library.ok_pair_inj (ran.symm.trans other)
      cases same
      obtain rfl := Library.ok_inj (release.symm.trans release')
      rw [ih rest]

/-- The one frame that `poll_ingress_single` reads is what the device lends. -/
private theorem single_frame_unique {before after after' : p.State} {timestamp eff eff' : time.Instant}
    {timed cfg timed' cfg' : p.Iface} {acquiring active acquiring' active' : Bool} {ready ready' : p.State}
    {frame frame' : Option (Slice U8)} {answer answer' : iface.PollIngressSingleResult}
    (one : IngressSingleRun p.driver p.tcp p.udp timestamp before eff timed cfg acquiring active ready frame answer after)
    (two : IngressSingleRun p.driver p.tcp p.udp timestamp before eff' timed' cfg' acquiring' active' ready' frame' answer' after') :
    frame = frame' := by
  have lends {acquiring active} {ready : p.State} {frame answer out}
      (receive : IngressSingleReceive p.driver p.tcp p.udp acquiring active eff ready frame answer out) :
      ∃ dev, p.driver.receive ready.dev eff = ok (frame, dev) := by
    cases receive with | empty receive | frame receive => exact ⟨_, receive⟩
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (one.advance.symm.trans two.advance)
  obtain ⟨_, first⟩ := lends one.receive
  obtain ⟨_, second⟩ := lends two.receive
  rw [one.device] at first
  rw [two.device] at second
  exact (Library.ok_pair_inj (first.symm.trans second)).1

/-- **After every public call on bare IP** the frames that came tell of IP, with those that the call read. -/
theorem PublicCall.frames_after {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) (bare : before.ifaceState.stack.link.medium = .Ip) {rx : List (Slice U8)}
    {tx : List (DeviceTransmitFrame p.D)} (device : call.DeviceCalls (rx.map .received ++ tx.map .transmitted))
    {read : List (List U8)} (held : FramesTell read before.ifaceState.stack.ip) :
    FramesTell (read ++ rx.map (·.val)) after.ifaceState.stack.ip := by
  have along := frames_tell (lm := p.link) (R := p.R) (MB := p.MB) (tcp := p.tcp) (udp := p.udp)
  have still (none_ : rx = []) (left : LeavesIp before.ifaceState.stack.ip after.ifaceState.stack.ip) :
      FramesTell (read ++ rx.map (·.val)) after.ifaceState.stack.ip := by
    subst none_
    rw [List.map_nil, List.append_nil]
    obtain ⟨same, kept⟩ := left
    simp only [heldByIp, Prod.mk.injEq] at same
    obtain ⟨limit, host, reasm⟩ := same
    exact fun whole => have ⟨errors, brought, waits⟩ := held whole
      ⟨by rw [limit]; exact errors, .step (.inl (congrArg Prod.snd host)) (fun _ => by rw [reasm]; exact id) brought, kept waits⟩
  have shown (frames : List (Slice U8)) (writes : List (DeviceTransmitFrame p.D))
      (events : rx.map PublicDeviceEvent.received ++ tx.map .transmitted = frames.map .received ++ writes.map .transmitted) :
      rx = frames := by
    have reads := congrArg (List.filterMap fun | .received f => some f | _ => none) events
    simpa [List.filterMap_map, Function.comp_def] using reads
  have silent (events : rx.map PublicDeviceEvent.received ++ tx.map PublicDeviceEvent.transmitted = []) : rx = [] :=
    shown [] [] events
  have left := PublicCall.leaves_ip call reached
  cases call
  case poll ran =>
    obtain ⟨input, frames, writes, prepared, trace, -, events⟩ := device
    obtain ⟨input', others, prepared', trace', there⟩ := poll_ip_along (bare ▸ along) (bare ▸ fun _ => bare_deferral_keeps _) ran
      ((frames_tell_configure read).begun held)
    obtain rfl := Library.ok_inj (prepared.symm.trans prepared')
    rw [shown _ _ events, rx_frames_unique trace trace']
    exact there
  case pollIngressSingle ran =>
    obtain ⟨_, _, _, _, _, _, frame, one, events⟩ := device
    obtain ⟨_, _, _, _, _, _, frame', two, there⟩ := poll_ingress_single_ip_along (bare ▸ along) ran
      ((frames_tell_configure read).begun held)
    rw [shown _ [] (events.trans (List.append_nil _).symm), single_frame_unique one two]
    exact there
  case pollEgress ran =>
    obtain ⟨_, _, writes, _, _, events⟩ := device
    rw [shown [] writes events, List.map_nil, List.append_nil]
    exact poll_egress_keeps_ip_property (along.quiet read) (bare ▸ bare_deferral_keeps _) ran
      ((frames_tell_configure read).begun held)
  case applyRoutes waits ran =>
    rw [silent device, List.map_nil, List.append_nil]
    exact (frames_tell_configure read).interface (reached.routes_due_configures (StackEffect.apply_routes_ran waits ran).1) held
  case setIpAddrs ran =>
    rw [silent device, List.map_nil, List.append_nil]
    change FramesTell read _
    obtain ⟨given, gives, told⟩ := StackEffect.set_ip_addrs_ran ran
    have taken : FramesTell read given.stack.ip := by
      rcases set_ip_addrs_made gives with ⟨-, -, same⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨-, rfl, rfl⟩ | ⟨-, configured⟩, same⟩
      · rw [same]; exact held
      · rw [same]; exact held
      · have kept := (frames_tell_configure read).interface configured held
        rw [same]
        split <;> exact kept
    rcases told with ⟨-, rfl, -⟩ | ⟨-, tells⟩
    · exact taken
    · exact tell_ip_addrs_keeps_ip_property (along.quiet read).toIpPullKeeper tells taken
  all_goals exact still (silent device) left

/-- The frames that the ledger says came tell of IP, on bare IP. -/
def FramesHeld (state : p.State) (g : Program) : Prop :=
  state.ifaceState.stack.link.medium = .Ip → FramesTell (g.got.map (·.2)) state.ifaceState.stack.ip

theorem FramesHeld.start {initial : p.State} (start : PublicNetStart p initial) {g : Program} (none_ : g.got = []) :
    FramesHeld initial g := by
  intro _ _
  rw [none_, start.iface]
  have made := iface_new_initial_facts _ _ _ _ _ _ _ _ _ start.ifaceNew
  obtain ⟨no, free⟩ := made.ip_brought_none
  exact ⟨(errorsCounted_of_iface_new start.ifaceNew 0).within,
    ⟨fun r is => (Option.some_ne_none r (is.symm.trans no)).elim, fun i here => free i here.used⟩, made.ip_no_wait⟩

/-- **After every public call** the frames of the ledger tell of IP. -/
theorem FramesHeld.step {before after : p.State} {m next : PublicModel p} {call : PublicCall p before after}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    (reached : PublicReached p before m) (ordered : call.Ordered m next seen entries calls) {o : Offsets} {s : Settings}
    {r r' more : Records} {g told : Program} {step : Step} {tcpNow : Nat} (held : FramesHeld before g)
    (there : PublicReached p after next) (ran : RunStepOf call step) (tells : Tells o s r more g told step) : FramesHeld after (told.after o s step r' more tcpNow) := by
  intro bare
  rw [there.lower.medium, ordered.valid.follows.base, ← reached.lower.medium] at bare
  obtain ⟨rx, tx, order⟩ := device_read_then_written ordered.valid.device
  have tell := PublicCall.frames_after call reached bare (order ▸ ordered.valid.device) (held bare)
  change FramesTell ((told.got ++ step.read.map (step.now, ·)).map (·.2)) _
  rw [List.map_append, List.map_map, tells.got, (run_lists ordered ran order).1, show (Prod.snd ∘ (step.now, ·)) = id from rfl,
    List.map_id]
  exact tell

#print axioms PublicCall.frames_after
#print axioms FramesHeld.step

end StackAccept
