import StackProofs.Top.Accept.PolledRoom
import StackProofs.Top.Accept.PollStates
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Accept.SingleFrame
import StackProofs.Top.Glue.PollNetTraceStepRowAt
import StackProofs.Top.Glue.PollNetTraceTurnStarts
import StackProofs.Top.Glue.PollPublicIngressSingleRun

/-! # The frames of a poll, one after the other

`InPoll`: what stands in a poll that took `n` frames so far, with a model that the call's own record went through.
`PollFrames`: the poll delivers these frames from here on, and then ends without another. `frames_read`: a poll that
read frames is such a run. The states are those of native code (`PollThrough`), and the models are those of the rows of the
steps that the call made (`PublicStepRow.Stands.took`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls (arrivals arrivals_append)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {start s after : p.State} {m next final : PublicModel p} {n k : Nat}
  {all seen : List (PublicObservation p)}

/-- At `s` and `next` a poll that shows `all` took `n` frames at most. -/
structure InPoll (start : p.State) (m : PublicModel p) (all : List (PublicObservation p)) (n : Nat) (s : p.State)
    (next : PublicModel p) : Prop extends PollKeeps m.base.medium start s where
  reached : PublicReached p s next
  follows : ∃ seen, seen <+: all ∧ m.Follows seen next ∧ (arrivals (PublicObservation.links seen)).length ≤ n

/-- The poll ends from here without another frame, at the clock it has. -/
structure PollEnds (all : List (PublicObservation p)) (s after : p.State) (next final : PublicModel p) : Prop where
  rest : ∃ seen, seen <:+ all ∧ next.Follows seen final ∧ arrivals (PublicObservation.links seen) = []
  now : after.ifaceState.stack.last_now = s.ifaceState.stack.last_now
  moved : TcpTablePolled p.tcp p.udp s.ifaceState.stack.last_now s.sockets.tcp after.sockets

/-- From a state `s` in a poll of `start` that took `n` frames: the poll delivers these frames and ends in `after`. -/
inductive PollFrames (start : p.State) (m : PublicModel p) (all : List (PublicObservation p)) (after : p.State)
    (final : PublicModel p) : Nat → p.State → PublicModel p → List (Slice U8) → Prop
  | over {n : Nat} {s : p.State} {next : PublicModel p} (here : InPoll start m all n s next)
      (synced : PublicSynced p s next) (ends : PollEnds all s after next final) : PollFrames start m all after final n s next []
  | frame {n : Nat} {s : p.State} {next last : PublicModel p} {frame : Slice U8} {more : List (Slice U8)}
      {stack : stackOn! p.link p.ip} {set : p.Sockets} {dev : p.D} (here : InPoll start m all n s next)
      (synced : PublicSynced p s next)
      (delivered : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.ifaceState.stack s.sockets frame
        = ok (stack, set))
      (rest : PollFrames start m all after final (n + 1) ⟨{ s.ifaceState with stack }, dev, set⟩ last more) :
      PollFrames start m all after final n s next (frame :: more)

/-- What the rest of the poll moves of the TCP table. -/
theorem PollFrames.moved {frames : List (Slice U8)} (run : PollFrames start m all after final n s next frames) :
    TcpTablePolled p.tcp p.udp s.ifaceState.stack.last_now s.sockets.tcp after.sockets := by
  induction run with
  | over _ _ ends => exact ends.moved
  | frame _ _ delivered _ ih =>
    have one := deliver_frame_tcp_polled p.storage.tcpLayer.rows le_rfl delivered
    rw [(deliver_frame_keeps_fields _ delivered).1] at ih
    cases ih with
    | polled kept => exact .polled (one.trans kept)
    | swept kept sweep same => exact .swept (one.trans kept) sweep same

/-- The rest of the poll keeps the clock. -/
theorem PollFrames.now {frames : List (Slice U8)} (run : PollFrames start m all after final n s next frames) :
    after.ifaceState.stack.last_now = s.ifaceState.stack.last_now := by
  induction run with
  | over _ _ ends => exact ends.now
  | frame _ _ delivered _ ih => exact ih.trans (deliver_frame_keeps_fields _ delivered).1

/-- The call shows `seen` from the model `next` on, and `n` frames at most came before it. -/
private def Left (m : PublicModel p) (all : List (PublicObservation p)) (n : Nat) (next : PublicModel p)
    (seen : List (PublicObservation p)) : Prop :=
  ∃ before, before ++ seen = all ∧ m.Follows before next ∧ (arrivals (PublicObservation.links before)).length ≤ n

private theorem Left.more {mid : PublicModel p} {part : List (PublicObservation p)} (left : Left m all n next (part ++ seen))
    (follows : next.Follows part mid) (few : (arrivals (PublicObservation.links part)).length ≤ k) :
    Left m all (n + k) mid seen := by
  obtain ⟨before, is, first, count⟩ := left
  refine ⟨before ++ part, by rw [List.append_assoc, is], first.trans follows, ?_⟩
  rw [PublicObservation.links_append, arrivals_append, List.length_append]
  exact Nat.add_le_add count few

/-- A native state that the call's own model `next` is of. -/
private theorem Left.at_ {dev : p.D} (left : Left m all n next seen) (keeps : PollKeeps m.base.medium start s)
    (reached : PublicReached p ⟨s.ifaceState, dev, s.sockets⟩ next) :
    InPoll start m all n ⟨s.ifaceState, dev, s.sockets⟩ next :=
  have ⟨_, is, follows, few⟩ := left
  { keeps with reached, follows := ⟨_, ⟨_, is⟩, follows, few⟩ }

variable {rows : List (PublicStepRow p)} {a b later : List (IpStepMade p.ip p.TransportTurn)}

/-- The rows after plain steps. -/
private theorem past_plain (listed : rows.map (·.step) = a ++ b) (plain : ∀ step ∈ a, step.kind.plain = true)
    (made : PublicStepRows p rows m all final) :
    ∃ rest next seen, rest.map (·.step) = b ∧ PublicStepRows p rest next seen final ∧ Left m all 0 next seen := by
  obtain ⟨_, _, rfl, rfl, is⟩ := List.map_eq_append_iff.mp listed
  obtain ⟨next, before, seen, rfl, first, rest⟩ := made.split
  refine ⟨_, next, seen, is, rest, before, rfl, first.follows, Nat.le_zero.mpr (List.length_eq_zero_iff.mpr ?_)⟩
  exact first.unread fun _ here _ _ is => by simpa [is] using plain _ (List.mem_map_of_mem here)

/-- The step that delivers a frame, and what follows it. -/
private theorem PollFrames.of_row {frame : Slice U8} {more : List (Slice U8)} {stack : stackOn! p.link p.ip} {set : p.Sockets}
    {calls : List (IpCallAt p.ip)} (keeps : PollKeeps m.base.medium start s)
    (delivered : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.ifaceState.stack s.sockets frame
      = ok (stack, set))
    (listed : rows.map (·.step) =
      ⟨.frame frame ⟨s.ifaceState, s.sockets, { s.ifaceState with stack }, set⟩, calls⟩ :: later)
    (made : PublicStepRows p rows next seen final) (left : Left m all n next seen)
    (rest : ∀ rows last seen, rows.map (·.step) = later → PublicStepRows p rows last seen final → Left m all (n + 1) last seen →
      (∃ dev, PublicReached p ⟨{ s.ifaceState with stack }, dev, set⟩ last ∧
        PublicSynced p ⟨{ s.ifaceState with stack }, dev, set⟩ last) →
      ∃ dev last, PollFrames start m all after final (n + 1) ⟨{ s.ifaceState with stack }, dev, set⟩ last more) :
    ∃ dev next, PollFrames start m all after final n ⟨s.ifaceState, dev, s.sockets⟩ next (frame :: more) := by
  obtain ⟨row, rows, rfl, is, listed⟩ := List.map_eq_cons_iff.mp listed
  cases made with
  | step follows made stands unread read _ _ _ then_ =>
    obtain ⟨⟨dev, reached, synced⟩, there, -⟩ := stands.took _ _ (congrArg (·.kind) is)
    have one := read.elim (fun none_ => (List.length_eq_zero_iff.mpr none_).trans_le (Nat.zero_le 1)) (·.2)
    have left := left.more (k := 0) follows (List.length_eq_zero_iff.mpr unread).le
    obtain ⟨_, _, rest⟩ := rest rows _ _ listed then_ (left.more made one) there
    exact ⟨dev, _, .frame (left.at_ keeps reached) synced delivered rest⟩

/-- No step is left that takes a frame. -/
private theorem PollFrames.of_none (keeps : PollKeeps m.base.medium start s)
    (none_ : ∀ step ∈ rows.map (·.step), ∀ octets turn, step.kind ≠ .frame octets turn)
    (made : PublicStepRows p rows next seen final) (left : Left m all n next seen)
    (at_ : ∃ dev, PublicReached p ⟨s.ifaceState, dev, s.sockets⟩ next ∧ PublicSynced p ⟨s.ifaceState, dev, s.sockets⟩ next)
    (now : after.ifaceState.stack.last_now = s.ifaceState.stack.last_now)
    (moved : TcpTablePolled p.tcp p.udp s.ifaceState.stack.last_now s.sockets.tcp after.sockets) :
    ∃ dev next, PollFrames start m all after final n ⟨s.ifaceState, dev, s.sockets⟩ next [] := by
  obtain ⟨dev, reached, synced⟩ := at_
  have ⟨_, is, _⟩ := left
  exact ⟨dev, next, .over (left.at_ keeps reached) synced
    ⟨⟨seen, ⟨_, is⟩, made.follows, made.unread fun _ here => none_ _ (List.mem_map_of_mem here)⟩, now, moved⟩⟩

/-- The frames of a receive loop, one after the other, and then what ends the poll after it. -/
private theorem loop_frames {isIp acquiring marked : Bool} {now : fictionet_core.Time} {s : p.Iface} {dev : p.D}
    {set : p.Sockets} {frames : List (Slice U8)} {result : Bool × p.Iface × p.D × p.Sockets} {native : PublicModel p}
    (run : ReceiveLoopRun isIp acquiring p.driver p.tcp p.udp now s dev set marked result)
    (fits : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet))
    (trace : RxDeviceTrace p.driver now dev frames result.2.2.1) (steps : FrameSteps p isIp acquiring now ⟨s, dev, set⟩ a)
    (here : PollThrough start m ⟨s, dev, set⟩ native) (synced : PublicSynced p ⟨s, dev, set⟩ native)
    (ends : EndsAt ⟨result.2.1, result.2.2.1, result.2.2.2⟩ after) (listed : rows.map (·.step) = a ++ later)
    (none_ : ∀ step ∈ later, ∀ octets turn, step.kind ≠ .frame octets turn)
    (made : PublicStepRows p rows next seen final) (left : Left m all n next seen)
    (at_ : frames = [] → ∃ dev, PublicReached p ⟨s, dev, set⟩ next ∧ PublicSynced p ⟨s, dev, set⟩ next) :
    ∃ dev next, PollFrames start m all after final n ⟨s, dev, set⟩ next frames := by
  induction run generalizing n next rows seen native frames a with
  | stop empty =>
    cases trace with
    | frame some_ => cases (Library.ok_pair_inj (empty.symm.trans some_)).1
    | none =>
      cases steps with
      | frame some_ => cases (Library.ok_pair_inj (empty.symm.trans some_)).1
      | stop =>
        obtain ⟨now, moved⟩ := ends native (here.reached.of_same_link rfl rfl rfl here.reached.lower here.reached.tcp
          here.reached.udp here.reached.crossed here.reached.synced) synced
        exact PollFrames.of_none here.keeps (listed ▸ none_) made left (at_ rfl) now moved
  | step taken delivered released _ ih =>
    cases trace with
    | none empty => cases (Library.ok_pair_inj (empty.symm.trans taken)).1
    | frame some_ rel trace =>
      obtain ⟨is, rfl⟩ := Library.ok_pair_inj (taken.symm.trans some_)
      cases is
      cases Library.ok_inj (released.symm.trans rel)
      cases steps with
      | stop empty => cases (Library.ok_pair_inj (empty.symm.trans taken)).1
      | frame some' _ delivered' rel' then_ =>
        obtain ⟨is, rfl⟩ := Library.ok_pair_inj (taken.symm.trans some')
        cases is
        cases Library.ok_inj (released.symm.trans rel')
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (delivered.symm.trans delivered')
        rw [deliver_branch_eq isIp acquiring p.tcp p.udp _ _ _ fits] at delivered
        obtain ⟨-, -, -, same⟩ := deliver_frame_keeps_fields (socketUpper p.tcp p.udp) delivered
        obtain ⟨_, here', synced'⟩ := here.frame synced taken delivered released
        exact PollFrames.of_row here.keeps delivered listed made left fun _ _ _ listed made left at_ =>
          ih (by dsimp only; rw [same]; exact fits) trace then_ here' synced' ends listed made left fun _ => at_

/-- `poll` and the frames it takes. -/
private theorem poll_frames (reached : PublicReached p start m) {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, after.toTuple)) {frames : List (Slice U8)} (some_ : frames ≠ [])
    (trace : ∃ input, pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input ∧
      RxDeviceTrace p.driver input.now start.dev frames input.state.dev)
    (steps : PollSteps p start timestamp (rows.map (·.step))) (made : PublicStepRows p rows m all final) :
    ∃ mid next, PollFrames start m all after final 0 mid next frames := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, -, sameIface, sameDev⟩ := (public_poll_run_iff ..).1 run
  obtain ⟨last, rfl⟩ : ∃ last, after = mid.withSockets last := ⟨after.sockets, by
    cases after; cases sameIface; cases sameDev; rfl⟩
  obtain ⟨_, same, trace⟩ := trace
  cases Library.ok_inj (same.symm.trans prepared)
  obtain ⟨_, _, _, _, _, _, _, _, _, advance, owed, entry, same, routes, receive, sends, listed⟩ := steps
  cases Library.ok_inj (same.symm.trans prepared)
  have laws := public_poll_step_laws p
  have clock := reached.poll_entry_clock prepared
  obtain ⟨kept, medium, -⟩ := pollBeforeEgress_medium_and_isIp prepared
  obtain ⟨_, answered, _⟩ := egress_loop_answered egress
  obtain ⟨_, _, _, _, -, pulled, -⟩ := public_poll_before_egress_ran laws prepared reached
  have ends : EndsAt input.state (mid.withSockets last) :=
    .last (fun _ reached synced =>
        (egress_and_sweep laws (kept ▸ medium) egress answered id sweep clock reached ⟨synced, pulled.2⟩).weaken (fun _ h => h)
          fun _ _ _ ends => ends.1)
      fun bound =>
        have loop := egress_loop_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries egress
        .ended p.storage.tcpLayer.rows p.storage.tcpEntries (loop.clock ▸ bound) (loop.tcp bound) sweep
  obtain ⟨_, at0⟩ := PollThrough.begun reached advance owed
  obtain ⟨_, at1, synced1⟩ := at0.sync entry
  have others {a : List (IpStepMade p.ip p.TransportTurn)} (plain : ∀ step ∈ a, step.kind.plain = true) :
      ∀ step ∈ a, ∀ octets turn, step.kind ≠ .frame octets turn := fun _ here _ _ is => by simpa [is] using plain _ here
  cases receive with
  | regular _ pull first ran taken last pull' =>
    obtain ⟨_, at2, synced2⟩ := at1.pull synced1 pull
    have is := medium_of_isIpMediumBool (medium.trans (congrArg isIpMediumBool (reached.lower.medium.trans
      ((congrArg PublicBase.medium at2.base).symm.trans at2.reached.lower.medium.symm))))
    obtain ⟨_, _, _, listed, made, left⟩ := past_plain (a := _ ++ _) (listed.trans (by simp only [List.append_assoc]; rfl))
      (List.forall_mem_append.mpr ⟨routes.others, first.others⟩) made
    obtain ⟨_, _, run⟩ := loop_frames ((receive_frames_loop_iff ..).1 ran) (fun _ => ⟨is.1, is.2.1⟩) trace taken at2 synced2
      (.pull last ends) listed (List.forall_mem_append.mpr ⟨others pull'.others, sends.no_frames⟩)
      made left fun none_ => (some_ none_).elim
    exact ⟨_, _, run⟩
  | acquiring pull first prepare enter ran taken leave last pull' _ =>
    obtain ⟨_, at2, _⟩ := at1.pull synced1 pull
    obtain ⟨_, at3, synced3⟩ := at2.prepare prepare
    obtain ⟨_, at4, synced4⟩ := at3.acquiring (acquiring := true) synced3 enter
    obtain ⟨_, _, _, listed, made, left⟩ := past_plain (a := _ ++ (_ ++ [_]))
      (listed.trans (by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)) (List.forall_mem_append.mpr
      ⟨routes.others, List.forall_mem_append.mpr ⟨first.others, List.forall_mem_singleton.mpr rfl⟩⟩) made
    obtain ⟨_, _, run⟩ := loop_frames (acquiring := true) ((receive_frames_loop_iff ..).1 ran) nofun trace taken at4 synced4
      (.acquiring (acquiring := true) leave (.pull last ends)) listed (List.forall_mem_cons.mpr
        ⟨fun _ _ => by simp [acquiringStep],
        List.forall_mem_append.mpr ⟨others pull'.others, sends.no_frames⟩⟩)
      made left fun none_ => (some_ none_).elim
    exact ⟨_, _, run⟩

/-- `poll_ingress_single` and the frame it takes. -/
private theorem single_frames (reached : PublicReached p start m) {timestamp eff : fictionet_core.Time} {timed cfg : p.Iface}
    {acquiring active : Bool} {ready : p.State} {frame : Slice U8} {answer : iface.PollIngressSingleResult} {first : p.Sockets}
    (run : IngressSingleRun p.driver p.tcp p.udp timestamp start eff timed cfg acquiring active ready (some frame) answer after)
    (routes : RoutesSteps p timed cfg a) (pull : PullSteps p cfg.stack first b)
    (single : SingleFrameSteps p acquiring active eff ready later) (listed : rows.map (·.step) = a ++ b ++ later)
    (made : PublicStepRows p rows m all final) : ∃ mid next, PollFrames start m all after final 0 mid next [frame] := by
  obtain ⟨advance, owed, entry, dev, receive⟩ := run
  obtain ⟨cfg', _, asked⟩ := ready
  cases dev
  have laws := public_poll_step_laws p
  obtain ⟨_, at0⟩ := PollThrough.begun reached advance owed
  obtain ⟨_, at1, synced1⟩ : ∃ next, PollThrough start m ⟨cfg', start.dev, asked⟩ next ∧
      PublicSynced p ⟨cfg', start.dev, asked⟩ next := by
    cases entry with
    | matched same pull =>
      obtain ⟨_, at1, synced1⟩ := at0.sync (.matched same)
      exact at1.pull synced1 pull
    | regular other none_ sync pull =>
      obtain ⟨_, at1, synced1⟩ := at0.sync (.regular other none_ sync)
      exact at1.pull synced1 pull
    | acquiring _ _ prepare pull again =>
      obtain ⟨_, at1, synced1⟩ := at0.prepare prepare
      obtain ⟨_, at2, _⟩ := at1.pull synced1 pull
      exact at2.prepare again
  cases receive with
  | @frame _ _ released _ _ _ final _ _ last _ _ _ _ take _ enter deliver leave release pulled finish _ =>
    cases single with
    | empty none_ => cases (Library.ok_pair_inj (none_.symm.trans take)).1
    | frame take' enter' _ deliver' leave' pull' =>
      cases (Library.ok_pair_inj (take.symm.trans take')).1
      obtain rfl := Library.ok_inj (enter.symm.trans enter')
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (deliver.symm.trans deliver')
      obtain rfl := Library.ok_inj (leave.symm.trans leave')
      obtain ⟨_, at2, synced2⟩ := at1.acquiring synced1 enter
      obtain ⟨_, at3, synced3⟩ := at2.frame synced2 take deliver release
      have ends := fun rest => EndsAt.acquiring (after := ⟨final, released, last⟩) leave rest _ at3.reached synced3
      obtain ⟨now, moved⟩ := ends (.pull pulled (.last (now := eff) (fun _ reached synced =>
        .quiet (PublicPollRan.madeNone reached (laws.finishPoll finish rfl _ reached synced)))
        fun bound => .finished p.storage.tcpLayer.rows bound (.refl _) finish))
      obtain ⟨_, _, _, listed, made, left⟩ := past_plain (a := (_ ++ _) ++ _)
        (listed.trans (by simp only [List.append_assoc, List.cons_append]; rfl)) (List.forall_mem_append.mpr
        ⟨List.forall_mem_append.mpr ⟨routes.others, pull.others⟩, by cases acquiring <;> simp [acquiringStep]⟩) made
      obtain ⟨_, _, run⟩ := PollFrames.of_row at2.keeps deliver listed made left fun _ _ _ listed made left at_ =>
        PollFrames.of_none at3.keeps (listed ▸ List.forall_mem_append.mpr ⟨by cases acquiring <;> simp [acquiringStep],
          fun _ here _ _ is => by simpa [is] using pull'.others _ here⟩) made left at_ now moved
      exact ⟨_, _, run⟩

/-- **A finished poll that read frames** delivered them one after the other, along the record of the call. -/
theorem frames_read {call : PublicCall p start after} (reached : PublicReached p start m) (valid : call.Valid p m final all)
    {step : Step} (ran : RunStepOf call step) (finished : FinishesPoll (shownBy call)) (some_ : step.read ≠ []) :
    ∃ (frames : List (Slice U8)) (mid : p.State) (next : PublicModel p), step.read = frames.map (·.val) ∧
      PollFrames start m all after final 0 mid next frames := by
  obtain ⟨_, _, _, _, ordered, -⟩ :=
    call.ordered reached fun _ => public_call_steps call reached
  obtain ⟨rows, steps, made⟩ := valid.ipSteps
  cases call with
  | poll timestamp answer _ run =>
    obtain ⟨input, frames, _, prepared, trace, -, events⟩ := ordered.valid.device
    have read := (run_lists ordered ran events).1
    obtain ⟨mid, next, frames_⟩ := poll_frames reached run (fun none_ => some_ (by rw [read, none_]; rfl))
      ⟨input, prepared, trace⟩ steps made.models
    exact ⟨frames, mid, next, read, frames_⟩
  | pollIngressSingle timestamp answer _ run =>
    obtain ⟨_, _, _, _, _, _, frame, single, events⟩ := ordered.valid.device
    obtain ⟨_, _, _, _, _, _, frame', _, _, _, _, _, _, native, _, routes, pull, one, listed⟩ := steps
    obtain rfl := EgressState.toTuple_inj
      (Library.ok_pair_inj ((ingress_single_run_iff.mpr ⟨_, _, _, _, _, _, _, native⟩).symm.trans run)).2
    have read := (run_lists (tx := []) ordered ran (events.trans (List.append_nil _).symm)).1
    obtain rfl := single_frame_unique single native
    cases frame with
    | none => exact (some_ read).elim
    | some frame =>
      obtain ⟨mid, next, frames_⟩ := single_frames reached native routes pull one listed made.models
      exact ⟨[frame], mid, next, read, frames_⟩
  | pollEgress timestamp answer _ run =>
    obtain ⟨_, _, _, -, -, events⟩ := ordered.valid.device
    exact (some_ (run_lists (rx := []) ordered ran events).1).elim
  | _ => cases finished

end StackAccept
