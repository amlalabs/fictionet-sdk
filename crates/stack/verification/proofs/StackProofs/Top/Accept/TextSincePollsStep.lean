import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.SettingsTold
import StackProofs.Top.Accept.TextPolled
import StackProofs.Top.Accept.TextSincePolls
import StackProofs.Top.Glue.PollNetTraceSawTexts

/-! # Every call keeps since when text waits after the program's polls

Text that waited through a call counts its wait as before (`PublicCall.Saw.texts`), so what `TextSincePolls` says of the
polls before the call stays (`TextSincePolls.follows`). A poll that sends adds itself to them, and text that waits after it
counts from it at the latest (`TextSincePolls.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {g : Program}

/-- What is said of the polls before a call holds after it. -/
theorem TextSincePolls.follows (texts : TextSincePolls before m g) (reached : PublicReached p before m)
    (there : PublicReached p after next) (saw : call.Saw m next seen) (follows : m.Follows seen next) :
    TextSincePolls after next g := by
  have stood := (saw.stood reached there follows).texts
  have timed := stood.timed (h := next.tcpEvents) (by
    rw [← follows.tcpLog, ← follows.base]; exact there.tcp.1) texts.timed
  refine ⟨by rwa [follows.base], fun t past polled => ?_⟩
  obtain ⟨by_, then_, since, log, waits⟩ := texts.polls t past polled
  have rel := reached.tcp.1
  have rel' := there.tcp.1
  rw [PublicTextStood, log] at stood
  rw [follows.base, follows.tcpLog, log] at rel'
  rw [log] at rel
  refine ⟨by_.trans (last_now_later reached there call), by rwa [follows.base], since ++ PublicObservation.tcpSteps seen,
    by rw [follows.tcpLog, log, List.append_assoc], fun nm waited => ?_⟩
  rw [follows.base] at waited ⊢
  obtain ⟨first, second⟩ := waited.split rel (List.append_assoc .. ▸ rel' :)
  exact stood.now rel' (waits nm first) second

/-- **Every public call.** -/
theorem TextSincePolls.step {n : Nat} {o : Offsets} {s : Settings} {told : Program} {r rNext more : Records} {step : Step}
    {tcpNow : Nat} (texts : TextSincePolls before m g) (due : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after next) (saw : call.Saw m next seen) (follows : m.Follows seen next)
    (shown : StepOf call step) (tells : TellsOne o s r more g told step) (records : RecordsOf n next rNext)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) :
    TextSincePolls after next (told.after o s step rNext more tcpNow) := by
  have old := texts.follows reached there saw follows
  refine ⟨old.timed, fun t past polled => ?_⟩
  by_cases sending : sends step.call = true
  · have polled : (t, past) ∈ told.polledAt ++ [(step.now.toNat / 1000, rNext)] := by
      cases said : step.call <;> simp only [said, sends, Bool.false_eq_true] at sending <;>
        simpa only [Program.after, said] using polled
    rcases List.mem_append.mp polled with was | last
    · exact old.polls t past (tells.polledAt ▸ was)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
      have clock := StackAcceptJoin.last_now_eq_msOf there.lower.maxTime there.lower.timeRead
      have most : after.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := there.lower.maxTime
      rw [max_instant_ms_val] at most
      have same : after.ifaceState.stack.last_now.val = step.now.toNat / 1000 := by
        rw [clock, shown.clock_after] at *; unfold msOf at *; scalar_tac
      refine ⟨same.ge, by rw [records.tcpLog]; exact ⟨_, _, there.tcp.1⟩, [], by rw [records.tcpLog, List.append_nil], fun nm waited => ?_⟩
      rw [records.tcpLog] at waited
      exact same ▸ due.text_polled reached there call (shown.said ▸ sending) early old.timed waited
  · refine old.polls t past (tells.polledAt ▸ ?_)
    cases said : step.call <;> first | exact absurd (by rw [said]; rfl) sending | simpa only [Program.after, said] using polled

#print axioms TextSincePolls.follows
#print axioms TextSincePolls.step

end StackAccept
