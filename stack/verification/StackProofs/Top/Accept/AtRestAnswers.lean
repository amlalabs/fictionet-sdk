import LinkLayer.Top.Called.NeverDeferred
import LinkLayer.Top.NoneOwed
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Glue.HopWaits

/-! # At rest, Link owes no answer

`answers_at_rest`: the field `answers` of `NothingLeft` with no frame refused, in a stack that stood between two calls. A Link
whose wake is later has an empty queue, and the rules then owe no ARP reply and no Neighbor Advertisement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : Nat}

/-- A Link with an empty queue owes no answer, by a run of its rules over the whole log. -/
theorem _root_.StackGlue.Poll.PublicReached.link_owes_none (reached : PublicReached p state m) (none_ : NoAnycast m.linkLog)
    (empty : state.ifaceState.stack.link.owed_len.val = 0) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs ∧
      cs.state.arp.owed = [] ∧ cs.state.nd.owedNa = [] := by
  obtain ⟨_, -, held⟩ := reached.link_log_held
  generalize m.base.medium = medium at held
  unfold configuredLinkLogRelForMedium at held
  split at held
  · obtain ⟨cs, runs, reads⟩ := BareIpLogRel.reads held.1
    exact ⟨cs, runs, reads.replies, reads.advertisements⟩
  · split at held
    · obtain ⟨cs, runs, reads, owed⟩ := LinkConfigRel.none_owed held.1 none_ (congrArg owedNds (owedFrames_nil empty))
      exact ⟨cs, runs, reads.replies.mpr (congrArg owedArps (owedFrames_nil empty)), owed⟩
    · obtain ⟨cs, runs, reads, owed, -⟩ := DisabledV6EthConfigRel.reads held.1
      exact ⟨cs, runs, reads.replies.mpr (congrArg owedArps (owedFrames_nil empty)), owed⟩

theorem answers_at_rest (stood : Stood o s n state m g r) (rest : AtRest state t) :
    LinkNow s r fun q => q.state.arp.owed = [] ∧ q.state.nd.owedNa = [] := by
  have reached := stood.with_.reached
  obtain ⟨link, _, wakes, past, -⟩ := rest.lower_layers reached stood.with_.table.ready
  obtain ⟨empty, -⟩ := link_quiet (past := 0) (by rw [stood.link.called.never_deferred]; exact nofun) wakes (by scalar_tac)
  exact reached.linkNow stood.with_.holds stood.starts stood.with_.records
    (P := fun q => q.arp.owed = [] ∧ q.nd.owedNa = [])
    (reached.link_owes_none (no_anycast_of_reached reached stood.link.noAnycast) empty) fun _ _ => id

end StackAccept
