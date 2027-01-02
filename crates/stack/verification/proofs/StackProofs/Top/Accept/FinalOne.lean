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
import StackProofs.Top.Accept.MessagesStandStep
import StackProofs.Top.Accept.Replays
import StackProofs.Top.Accept.RunStepsShown
import StackProofs.Top.Accept.ServicesKeptStep
import StackProofs.Top.Accept.SynsApartStep
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Accept.TellsJoined
import StackProofs.Top.Accept.TellsQueues
import StackProofs.Top.Accept.TextSincePollsStep
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # The last join: a call on one socket at most

From a state that stands, a call that is not on a listener has its step, what came on record in it and what the program was
told, with every clause that `Replay.next` asks, and the state stands again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

private theorem onListener_shownBy (call : PublicCall p before after) : onListener (shownBy call) = call.onListener := by
  cases call <;> rfl

private theorem CallRan.opensLocal (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step) : OpensLocal (r.and (recordsSeen seen items)) :=
  c.stood.opensLocal.step c.stood.with_.reached c.stood.with_.records c.saw c.ordered.valid.follows.base c.there c.records
    c.ran.shown tells

private theorem CallRan.commitsNonZero6 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    CommitsNonZero6 next :=
  c.stood.commitsNonZero6.step c.stood.with_.reached c.there c.ordered.valid.follows c.saw c.ran.shown

/-- The records meet the rules, with what the program was told. -/
theorem CallRan.recordsTold (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step) :
    RecordsHold codeOffsets s (r.and (recordsSeen seen items)) := c.recordsHold (c.synsApart (c.opensLocal tells) c.commitsNonZero6)

/-- What stands before a call stands after it. -/
theorem CallRan.stoodAfter (c : CallRan codeOffsets s n call m next seen entries calls items g r step) (one : call.onListener = false)
    {told : Program}
    (shows : CallShows codeOffsets s g told r (recordsSeen seen items) step (CallRan.tcpNow g step))
    (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced after.sockets told step.call) :
    Stood codeOffsets s n after next
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step))
      (r.and (recordsSeen seen items)) :=
  have with_ := c.stood.with_.step (keepsProgram call one) c.saw c.ordered c.low c.there c.ran c.items tells placed
    (tcpClock g step) (c.tcp_clock.trans_eq (by
      rw [c.ran.shown.clock_after, last_now_eq_msOf c.there.lower.timeRead]))
  have tcp := c.stood.tcp.step shows tells
  have ipHeld := c.stood.ipHeld.step c.stood.with_.reached c.ordered.valid c.there c.saw
  have link := c.stood.link.step c.stood.with_.reached c.low c.ordered.valid.follows
  have paths := PathsWait.step c.saw c.stood.with_.reached c.stood.with_.table c.stood.tcp_clock c.stood.paths
  { with_
    settings := c.stood.settings.step c.ran.shown tells
    starts := c.starts
    tcp
    texts := c.stood.texts.step c.stood.with_.tcpDue c.stood.with_.reached c.there c.saw c.ordered.valid.follows c.ran.shown tells
      with_.records with_.tcpDue.clock
    link
    paths
    datagramPaths := DatagramsWait.step call c.stood.with_.reached c.stood.datagramPaths
    datagramSources := c.stood.datagramSources.step c.saw c.items
    opensLocal := c.opensLocal tells
    commitsNonZero6 := c.commitsNonZero6
    synsApart := c.synsApart (c.opensLocal tells) c.commitsNonZero6
    messages := c.stood.messages.step c.stood.with_ c.stood.stations.named c.stood.settings one c.ordered c.ran tells with_ link paths.waits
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
    carries := c.stood.carries.step c.stood.with_.reached c.there c.ordered.valid
    stations := c.stood.stations.step c.stood.with_.reached (clocked_of_stands c.stood.with_.standsAt call c.ran.shown)
      c.stood.with_.settings.limit c.ordered c.there c.low c.ran c.ipTimes tells c.left
    lost := c.lostPlaced c.stood.lost
    timed := c.dialsTimed c.stood.timed tells with_.notLeft (CallRan.tcpNow g step)
    frameClocks := c.frameClocksAfter tells
    limits := c.limitsKept c.stood.limits tells with_
    services := c.servicesKept c.stood.services
    answers := c.answersKept tells with_
      with_.tcpDue.clock
    installs := c.stood.installs.step fun a new => (shows.settings.link4 _ new).2 a rfl }

/-- What new memory on record in the call is for. -/
theorem CallRan.memoryTold (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step) :
    MemoryTold s (recordsSeen seen items).tcpLog told step.call :=
  have with_ := c.stood.with_
  tells.memory_told c.ran.shown.said with_.places.atOpen with_.program.tcpTable c.saw with_.reached
    c.ordered.valid.follows c.there with_.table.seated.sized (with_.reached.tcpTableKept with_.table call).seated

/-- What the program was told, the memory of its sockets with it. -/
theorem CallRan.told (c : CallRan codeOffsets s n call m next seen entries calls items g r step) (one : call.onListener = false)
    {told : Program} (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced after.sockets told step.call) :
    Tells codeOffsets s r (recordsSeen seen items) g told step := by
  have with_ := c.stood.with_
  have after_ := (c.stoodAfter one (c.callShows (c.recordsTold tells) tells) tells placed).with_
  have queues := tellsQueues c.saw c.ordered.valid.follows with_.reached c.there after_.program after_.sizes c.records c.holds
  rw [← c.items.ordinary_eq, ← c.ran.shown.said] at queues
  exact ⟨tells.sockets (by rw [c.ran.shown.said, onListener_shownBy, one]), tells.tellsMemory (c.memoryTold tells),
    after_.memory_known, queues,
    fun h mine => after_.sizes.inForce after_.reached after_.records after_.holds after_.program mine⟩

/-- **What a call from a state that stands replays**: every clause that `Replay.next` asks. -/
theorem CallRan.replays (c : CallRan codeOffsets s n call m next seen entries calls items g r step) (one : call.onListener = false)
    {told : Program}
    (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced after.sockets told step.call) :
    RecordsHold codeOffsets s (r.and (recordsSeen seen items)) ∧
      CallShows codeOffsets s g told r (recordsSeen seen items) step (CallRan.tcpNow g step) ∧
      (sends step.call = true → PollDoes codeOffsets s (told.after codeOffsets s step (r.and (recordsSeen seen items))
        (recordsSeen seen items) (CallRan.tcpNow g step)) r (recordsSeen seen items) step) := by
  have hold := c.recordsTold tells
  have stoodAfter := c.stoodAfter one (c.callShows hold tells) tells placed
  exact ⟨hold, c.callShows hold tells, fun sending =>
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
    (call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩)
    (one : call.onListener = false) :
    ∃ m next seen entries calls items step told, CallRan codeOffsets s n call m next seen entries calls items g r step ∧
      TellsOne codeOffsets s r (recordsSeen seen items) g told step ∧
      DraftAsPlaced (p := p.on driver) sockets' told step.call := by
  obtain ⟨_, m, stood⟩ := stands
  have stood' := stood.on driver device
  obtain ⟨next, seen, entries, calls, saw, ordered, there⟩ := public_call_saw stood'.with_.reached call one
  obtain ⟨⟨step, ran⟩, -⟩ := run_step call stood'.with_.reached
  obtain ⟨items, read⟩ := call_items saw
  obtain ⟨told, tells, placed⟩ := tellsCall_joined call one stood'.settings.addresses stood'.with_ saw
    ordered.valid there ran.shown read
  exact ⟨_, next, seen, entries, calls, items, step, told, ⟨stood', saw, ordered, saw.lowerShown, there, ran, read⟩, tells, placed⟩

/-- What stands after the call. -/
theorem CallRan.stands {call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩}
    {m next : PublicModel (p.on driver)} {seen : List (PublicObservation (p.on driver))}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (c : CallRan codeOffsets s n call m next seen entries calls items g r step) (one : call.onListener = false) {told : Program}
    (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced (p := p.on driver) sockets' told step.call) (dev : p.D) :
    Stands codeOffsets s n iface' sockets'
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step))
      (r.and (recordsSeen seen items)) :=
  ⟨dev, modelBack next, (c.stoodAfter one (c.callShows (c.recordsTold tells) tells) tells placed).back dev⟩

end

end StackAccept
