import StackProofs.Top.Accept.Answered
import StackProofs.Top.Accept.AnsweredMessage
import StackProofs.Top.Accept.SynFrameTime
import StackProofs.Top.Accept.AnswersKeptStep
import StackProofs.Top.Accept.AtRestRefused
import StackProofs.Top.Accept.CallItems
import StackProofs.Top.Accept.DialsTimedStep
import StackProofs.Top.Accept.FinalDone
import StackProofs.Top.Accept.FinalRecords
import StackProofs.Top.Accept.FinalShows
import StackProofs.Top.Accept.Hop6
import StackProofs.Top.Accept.KeepsJoined
import StackProofs.Top.Accept.LateRefused
import StackProofs.Top.Accept.LimitsKeptStep
import StackProofs.Top.Accept.LostPlaced
import StackProofs.Top.Accept.Replays
import StackProofs.Top.Accept.RunStepsShown
import StackProofs.Top.Accept.ServicesKeptStep
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Accept.TellsJoined
import StackProofs.Top.Accept.TextSincePollsStep
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # The last join: the law of one call

`callReplays` is `CallReplays` for the code's offsets, the steps of the run (`RunStepOf`) and what
stands between two calls (`Stands`): from a state that stands, a call has its step, what came on record in
it, what the program was told and TCP's time, with every clause `Replay.next` asks, and the state
stands again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- What stands before a call stands after it. -/
theorem CallRan.stoodAfter (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (shows : CallShows codeOffsets s g r (recordsSeen seen items) step (CallRan.tcpNow g step))
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced after.sockets told step.call) :
    Stood codeOffsets s n after next
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step))
      (r.and (recordsSeen seen items)) :=
  have with_ := c.stood.with_.step (keepsProgram call) c.saw c.ordered c.low c.there c.ran c.items tells placed
    (tcpClock g step)
  have tcp := c.stood.tcp.step shows tells
  have ipHeld := c.stood.ipHeld.step c.stood.with_.reached c.stood.settings.addresses c.ordered.valid c.there c.saw
  { with_
    settings := c.stood.settings.step c.stood.with_.reached c.stood.with_.settings c.ran.shown tells
    sizes := c.stood.sizes.step c.stood.with_.reached call
    starts := c.starts
    tcp
    texts := c.stood.texts.step c.stood.with_.tcpDue c.stood.with_.reached c.there c.saw c.ordered.valid.follows c.ran.shown tells
      with_.records (tcp.inTime.host_clock with_.program c.there with_.holds with_.records)
    link := c.stood.link.step c.stood.with_.reached c.low c.ordered.valid.follows
    paths := PathsWait.step c.saw c.stood.with_.reached c.stood.with_.table c.stood.tcp_clock c.stood.paths
    datagramPaths := DatagramsWait.step call c.stood.with_.reached c.there c.stood.datagramPaths
    datagramSources := c.stood.datagramSources.step c.saw c.items
    opensLocal := c.stood.opensLocal.step c.stood.with_.reached c.stood.with_.records c.saw
      c.ordered.valid.follows.base c.there with_.records c.ran.shown tells
    commitsNonZero6 := c.stood.commitsNonZero6.step c.stood.with_.reached c.there
      c.ordered.valid.follows c.saw c.ran.shown
    messages := c.stood.messages.step c.stood.with_.reached c.ordered c.there c.ran tells
    cause := c.stood.cause.step c.stood.with_ c.saw c.ordered.valid c.there c.ran.shown shows.frames tells
      with_.program
    stale := (c.stood.stale.step c.stood.with_ c.ordered.valid c.saw c.there c.ran.shown c.items tells :)
    ipHeld
    assigned := fun ethernet =>
      have ethernet := (congrArg (·.medium) c.ordered.valid.follows.base).symm.trans ethernet
      (c.stood.assigned ethernet).step c.stood.with_.reached c.there c.ordered.valid.follows c.saw c.stood.ipHeld ethernet
    bare := fun ip =>
      have ip := (congrArg (·.medium) c.ordered.valid.follows.base).symm.trans ip
      (c.stood.bare ip).step c.stood.with_.reached c.there c.ordered.valid.follows c.saw ip
    routers := c.routersStand
    stations := c.stood.stations.step c.stood.with_.reached (clocked_of_stands c.stood.with_.standsAt call c.ran.shown)
      c.stood.with_.settings.limit c.ordered c.there c.low c.ran c.ipTimes tells c.left
    lost := c.lostPlaced c.stood.lost
    timed := c.dialsTimed c.stood.timed tells with_.notLeft (CallRan.tcpNow g step)
    frameClocks := c.frameClocksAfter tells
    limits := c.limitsKept c.stood.limits tells with_
    services := c.servicesKept c.stood.services
    answers := c.answersKept tells with_
      (tcp.inTime.host_clock with_.program c.there with_.holds with_.records)
    installs := c.stood.installs.step fun a new => (shows.settings.link4 _ new).2 a rfl }

/-- **What a call from a state that stands replays**: every clause that `Replay.next` asks. -/
theorem CallRan.replays (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced after.sockets told step.call) :
    RecordsHold codeOffsets s (r.and (recordsSeen seen items)) ∧
      CallShows codeOffsets s g r (recordsSeen seen items) step (CallRan.tcpNow g step) ∧
      (sends step.call = true → PollDoes codeOffsets s (told.after codeOffsets s step (r.and (recordsSeen seen items))
        (recordsSeen seen items) (CallRan.tcpNow g step)) r (recordsSeen seen items) step) := by
  have hold := c.recordsHold
  have stoodAfter := c.stoodAfter (c.callShows hold) tells placed
  exact ⟨hold, c.callShows hold, fun sending =>
    { late := by
        by_cases took : step.refused = []
        · by_cases full : InsideFull (recordsSeen seen items)
          · exact c.lateFull sending stoodAfter (c.lower_rest sending took) full
          · rw [eq_false full]; exact stoodAfter.late sending took full
        · exact c.lateRefused sending took
      left := by
        by_cases took : step.refused = []
        · by_cases full : InsideFull (recordsSeen seen items)
          · exact stoodAfter.left_full (c.lower_rest sending took) full
          · rw [eq_false full]; exact stoodAfter.left c.ran.shown sending took full
        · exact left_of_refused hold took _
      answered := fun room => c.answered sending tells room _ stoodAfter
      answeredMessage := fun room => c.answeredMessage sending (not_not.mp room)
      link := c.allDoneLink sending
      ip := c.allDoneIp sending
      tcp := fun took room _ => c.allDoneTcp sending took room }⟩

section

variable {iface iface' : p.Iface} {sockets sockets' : p.Sockets} {D : Type} {driver : device.Device D} {device left : D}

/-- One call from a state that stands, with what the program was told. -/
theorem Stands.call_ran (stands : Stands codeOffsets s n iface sockets g r)
    (call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩) :
    ∃ m next seen entries calls items step told, CallRan codeOffsets s n call m next seen entries calls items g r step ∧
      Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step ∧
      DraftAsPlaced (p := p.on driver) sockets' told step.call := by
  obtain ⟨_, m, stood⟩ := stands
  have stood' := stood.on driver device
  obtain ⟨next, seen, entries, calls, saw, ordered, there⟩ := public_call_saw stood'.with_.reached call
  obtain ⟨⟨step, ran⟩, -⟩ := run_step call stood'.with_.reached
  obtain ⟨items, read⟩ := call_items saw
  obtain ⟨told, tells, placed⟩ := tellsCall_joined call stood'.settings.addresses stood'.sizes stood'.with_ saw
    ordered.valid there ran.shown read
  exact ⟨_, next, seen, entries, calls, items, step, told, ⟨stood', saw, ordered, saw.lowerShown, there, ran, read⟩, tells, placed⟩

/-- What stands after the call. -/
theorem CallRan.stands {call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩}
    {m next : PublicModel (p.on driver)} {seen : List (PublicObservation (p.on driver))}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced (p := p.on driver) sockets' told step.call) (dev : p.D) :
    Stands codeOffsets s n iface' sockets'
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step))
      (r.and (recordsSeen seen items)) :=
  ⟨dev, modelBack next, (c.stoodAfter (c.callShows c.recordsHold) tells placed).back dev⟩

end

/-- **The law of one call.** -/
theorem callReplays (s : Settings) (n : Nat) :
    CallReplays (p := p) codeOffsets s (fun _ _ _ => RunStepOf) (Stands codeOffsets s n) := by
  intro iface iface' sockets sockets' D driver device left call g r stands
  obtain ⟨_, _, seen, _, _, items, step, told, c, tells, placed⟩ := stands.call_ran call
  obtain ⟨hold, shows, does⟩ := c.replays tells placed
  exact ⟨step, recordsSeen seen items, told, _, c.ran, hold, shows, tells, does, c.stands tells placed stands.choose⟩

end StackAccept
