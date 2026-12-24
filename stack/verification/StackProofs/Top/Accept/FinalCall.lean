import StackProofs.Top.Accept.FinalOpenSaw
import StackProofs.Top.Accept.FinalOpenTells
import StackProofs.Top.Accept.FinalRecords
import StackProofs.Top.Accept.FinalShows
import StackProofs.Top.Accept.Replays
import StackProofs.Top.Accept.RunStepsShown

/-! # The last join: the law of one call

`callReplays` is `CallReplays` for the code's offsets, the steps the stack shows (`StepOf`) and what
stands between two calls (`Stands`): from a state that stands, a call has its step, what came on record in
it, what the program was told and TCP's time, with every clause `Replay.next` asks, and the state
stands again.

It is NOT proved: it rests on every open lemma of the FinalOpen files. Proved here from what stands:
that the ledger is kept for a call the text shows as a read (`keepsProgram_reads`), and of what stands
again the model, the records, the TCP table, the settings and what the single clauses carry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- The ledger is kept by every call. Proved for the calls shown as a read; open for every other. -/
theorem keepsProgram_every (s : Settings) {before after : p.State} (call : PublicCall p before after) :
    KeepsProgram codeOffsets s call := by
  cases said : shownBy call with
  | reads what => exact keepsProgram_reads call said
  | _ => exact FinalOpen.keepsProgram s call (by simp [said])

/-- What stands before a call stands after it. -/
theorem CallRan.stoodAfter (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {told : Program}
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced after.sockets told step.call) :
    Stood codeOffsets s n after next
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) (CallRan.tcpNow g step)) (r.and (recordsSeen seen items)) :=
  { c.stood with
    with_ := c.stood.with_.step (keepsProgram_every s call) c.saw c.ordered.valid c.there c.ran.shown c.items tells
      placed (tcpClock g step)
    holds := c.holds
    starts := c.starts
    settings := SettingsHeld.step c.stood.with_.reached c.stood.settings c.ran.shown tells
    addresses := c.stood.addresses.step call
    groups := by
      show GroupsSound _ (groupsAfter told.groups step.call)
      rw [tells.groups, c.ran.shown.said]
      exact GroupsSound.step c.stood.with_.reached c.stood.settings.groups c.stood.groups
    addrs := c.stood.addrs.step c.stood.addresses c.ran.shown }

/-- **The law of one call.** NOT proved: see the FinalOpen files. -/
theorem callReplays (s : Settings) (n : Nat) :
    CallReplays (p := p) codeOffsets s (fun _ _ _ => StepOf) (Stands codeOffsets s n) := by
  intro iface iface' sockets sockets' D driver device left call g r stands
  obtain ⟨dev, m, stood⟩ := stands
  have stood' := stood.on driver device
  obtain ⟨next, seen, entries, calls, saw, ordered, low, there⟩ := FinalOpen.call_saw stood'.with_.reached call
  obtain ⟨⟨step, ran⟩, -⟩ := run_step call stood'.with_.reached
  obtain ⟨items, read⟩ := FinalOpen.call_items stood'.with_.reached saw ordered.valid there
  have c : CallRan codeOffsets s n call (modelOn m driver) next seen entries calls items g r step :=
    ⟨stood', saw, ordered, low, there, ran, read⟩
  obtain ⟨told, tells, placed⟩ := FinalOpen.tells c
  have hold := c.recordsHold
  exact ⟨step, recordsSeen seen items, told, CallRan.tcpNow g step, ran.shown, hold, c.callShows hold, tells,
    fun sending =>
      { late := FinalOpen.late c tells sending
        left := FinalOpen.left c tells sending
        link := FinalOpen.allDoneLink c tells sending
        ip := FinalOpen.allDoneIp c tells sending
        tcp := FinalOpen.allDoneTcp c tells sending },
    dev, modelBack next, (c.stoodAfter tells placed).back dev⟩

end StackAccept
