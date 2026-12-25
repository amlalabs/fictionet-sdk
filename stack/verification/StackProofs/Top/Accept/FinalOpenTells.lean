import StackProofs.Top.Accept.FinalDone

/-! # OPEN: `Tells`, `PollDoes` and the ledger after one call

NOT PROVED. `tells` is the clause `Tells` of `Replay.next` for one call of a program, with the arm of its
one "or" that the native state names (`DraftAsPlaced`). `late`, `left`, `allDoneLink` and `allDoneIp` are the open fields of `PollDoes`.
The TCP field follows from the returned table and its wake; `left` is open for a poll in which the device took every
frame, and proved for the others (`left_of_refused`). `keepsProgram` is the ledger after the call
(`KeepsProgram`, the part of what stands that is not proved for every call) for the calls the text does
not show as a read. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem tells (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∃ told, Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step ∧ DraftAsPlaced after.sockets told step.call := sorry

theorem late (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (sending : sends step.call = true) :
    ¬ Late codeOffsets s (r.and (recordsSeen seen items)) (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step)).polledAt step.noRoom (msOf step.now) := sorry

theorem left (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (sending : sends step.call = true)
    (took : step.refused = []) :
    NothingLeft codeOffsets s (r.and (recordsSeen seen items)) (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step)) step.noRoom step.addressing step.now := sorry

theorem allDoneLink (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (sending : sends step.call = true) :
    step.refused = [] → AllDone (linkRules s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) ∧
      AllDone (linkDuties s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) := sorry

theorem allDoneIp (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (sending : sends step.call = true) :
    step.refused = [] → AllDone (ipRules s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) ∧
      AllDone (ipDuties s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) := sorry

theorem allDoneTcp (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (_tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (sending : sends step.call = true) :
    step.refused = [] → ConnectionRuns (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step)) →
      AllDone (tcpRules codeOffsets s) r.tcpLog (recordsSeen seen items).tcpLog (msOf step.now) := by
  intro took _
  exact c.allDoneTcp sending took

theorem keepsProgram (s : Settings) {before after : p.State} (call : PublicCall p before after)
    (notRead : ∀ what, shownBy call ≠ .reads what) : KeepsProgram codeOffsets s call := sorry

end StackAccept.FinalOpen
