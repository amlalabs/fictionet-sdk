import LinkLayer.Top.OpenLookup
import LinkLayer.Top.StateReads
import StackProofs.Acceptance.Sent
import StackProofs.Top.Accept.CrossedLower
import StackProofs.Top.Accept.StartsWithTicks
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # A lookup in Link's tables is one on the record

`LinkAsks.waits`: at a reached state on Ethernet, Link waits, by the records, for every hop its tables hold an open
lookup of. `PublicReached.linkNow` goes from the state behind the tables to the record. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkLayerState StackAccept StackGlue.Poll
open LinkLayerTop (LinkAsks)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAcceptJoin


/-- What the state of the rules behind Link's tables says, but for the clock, Link's record says too: it leaves out only the
ticks that the link starts with. -/
theorem _root_.StackGlue.Poll.PublicReached.linkNow {p : PublicProfile} {n : Nat} {clock : U64} {state : p.State}
    {m : PublicModel p} {s : Settings} {r : Records} (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r) {P : _root_.Link.Calls.State → Prop}
    (ends : ∃ cs, Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs ∧
      P cs.state)
    (timeless : ∀ q t, P (q.at t) → P q) : LinkNow s r fun q => P q.state := by
  obtain ⟨_, -, held⟩ := reached.link_log_held
  have setters : BySetters (m.linkLog.drop n) := fun e there =>
    bySetters_of_kept (configured_kept held) (noAddressCall_of_linked reached.crossed.lower.linked) e
      (List.mem_of_mem_drop there)
  obtain ⟨cs, runs, now⟩ := ends
  rw [← List.take_append_drop n m.linkLog] at runs
  obtain ⟨cs', runs', same⟩ := ticks_left_out starts.ticks starts.late runs
  refine ⟨.of cs', ?_, ?_⟩
  · rw [records.linkLog, linkEventOf_eq setters, holds.link]
    exact runs_of setters runs'
  · rcases same with rfl | ⟨-, -, -, -, _, rfl⟩
    exacts [now, timeless _ _ now]

end StackAcceptJoin
