import StackProofs.Acceptance.WholeStack

/-! # The whole-stack statement, `PollDoes.link` and `PollDoes.tcp`: joins that wait

NOT a proved clause. `AllDone` for a poll follows from two facts about the layer's events in the
poll, split as `first ++ last`: the calls before the last one kept every deadline at the poll's
time (rows 23, 24 and 27 of the table: `OnClock` per layer call), and the last one, a prepare that
answered nothing, left nothing due at that time (row 59). This file only puts the two together.
Both facts are hypotheses here, and so is the split: that the last Link or TCP event of a poll in
which the device refused no frame is such a prepare is a fact about the poll's own run that the
trace theorem (`PublicCall.Valid`) does not hold. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open Machines.Calls

/-- What was due is done after `first ++ last` when `first` kept the deadlines at the time and
`last` left nothing due at it. -/
theorem allDone_of_last {E B U W D : Type} (rules : Machines.Rfc E B U W D) {log more first last : List E}
    {now : Nat} (split : more = first ++ last)
    (earlier : OnTime rules log first (max now (rules.latest log)) (max now (rules.latest log)))
    (quiet : OnTime rules (log ++ first) last (max now (rules.latest log) + 1) (max now (rules.latest log))) :
    AllDone rules log more now := by
  intro can
  rw [split, ← List.append_assoc]
  exact quiet (earlier can)

/-- Row 59, `PollDoes.link`. `earlier` and `quiet` are L3 (the rules) and L4 (the duties), for the
Link calls of the poll; `split` is the poll's own fact. -/
private theorem L3_L4_link_all_done {s : Settings} {r more : Records} {step : Step} {first last : List _}
    (split : step.refused = [] → more.linkLog = first ++ last)
    (earlier : OnTime (linkRules s) r.linkLog first (max (msOf step.now) ((linkRules s).latest r.linkLog))
        (max (msOf step.now) ((linkRules s).latest r.linkLog)) ∧
      OnTime (linkDuties s) r.linkLog first (max (msOf step.now) ((linkDuties s).latest r.linkLog))
        (max (msOf step.now) ((linkDuties s).latest r.linkLog)))
    (quiet : OnTime (linkRules s) (r.linkLog ++ first) last (max (msOf step.now) ((linkRules s).latest r.linkLog) + 1)
        (max (msOf step.now) ((linkRules s).latest r.linkLog)) ∧
      OnTime (linkDuties s) (r.linkLog ++ first) last (max (msOf step.now) ((linkDuties s).latest r.linkLog) + 1)
        (max (msOf step.now) ((linkDuties s).latest r.linkLog))) :
    step.refused = [] → AllDone (linkRules s) r.linkLog more.linkLog (msOf step.now) ∧
      AllDone (linkDuties s) r.linkLog more.linkLog (msOf step.now) :=
  fun none_ => ⟨allDone_of_last _ (split none_) earlier.1 quiet.1, allDone_of_last _ (split none_) earlier.2 quiet.2⟩

/-- Row 59, `PollDoes.tcp`. `earlier` and `quiet` are O11, for TCP's calls of the poll; `split`
is the poll's own fact. -/
private theorem O11_tcp_all_done {o : Offsets} {s : Settings} {g : Program} {r more : Records} {step : Step}
    {first last : List _}
    (split : step.refused = [] → ConnectionRuns g → more.tcpLog = first ++ last)
    (earlier : OnTime (tcpRules o s) r.tcpLog first (max (msOf step.now) ((tcpRules o s).latest r.tcpLog))
      (max (msOf step.now) ((tcpRules o s).latest r.tcpLog)))
    (quiet : OnTime (tcpRules o s) (r.tcpLog ++ first) last (max (msOf step.now) ((tcpRules o s).latest r.tcpLog) + 1)
      (max (msOf step.now) ((tcpRules o s).latest r.tcpLog))) :
    step.refused = [] → ConnectionRuns g → AllDone (tcpRules o s) r.tcpLog more.tcpLog (msOf step.now) :=
  fun none_ runs => allDone_of_last _ (split none_ runs) earlier quiet

end StackAccept
