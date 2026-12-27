import StackProofs.Top.Accept.KnownStands
import StackProofs.Top.Accept.NoMessage
import StackProofs.Top.Glue.QuietAt

/-! # A neighbor whose place is given up was known when the poll began to send -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after begun mid : p.State}
  {call : PublicCall p before after} {m mb mm next : PublicModel p} {seen received quiet rest : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
  {r : Records} {step : Step} {a : _root_.Link.Nd.Ip6}

/-- **A neighbor whose place was given up in a poll** had its link address in Link when the poll had received its frames. -/
theorem CallRan.resolved_begun (c : CallRan o s n call m next seen entries calls items g r step)
    (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) (gave : GaveUp s r (recordsSeen seen items) a) :
    ∃ hop : U128, LinkLayerState.bytes16 hop = a.toList ∧ LinkLayerTop.Resolved6 begun.ifaceState.stack.link hop := by
  obtain ⟨eth, six⟩ := c.gave_up_six gave
  obtain ⟨es, log, placed⟩ := at_.placed eth six
  obtain rfl := List.append_cancel_left (at_.received.linkLog.symm.trans log)
  have split : PublicObservation.linkSteps seen =
      PublicObservation.linkSteps received ++ PublicObservation.linkSteps (quiet ++ rest) := by
    rw [at_.parts, PublicObservation.linkSteps_append]
  obtain ⟨early, _, _, is, -, q, runs, known⟩ := c.gave_up_later split placed gave
  rw [List.map_append, ← List.append_assoc] at runs
  obtain ⟨_, start, runs⟩ := _root_.Link.Calls.Logs.runs_split runs
  have untaught : ∀ e ∈ early.map linkEventOf, Untaught e := by
    rintro _ here own rfl
    obtain ⟨_, here, same⟩ := List.mem_map.mp here
    obtain rfl := normal_of_rule same
    exact no_message at_.reachedBegun c.there (at_.quiet.trans at_.rest) at_.unread (is ▸ List.mem_append_left _ here)
  obtain ⟨_, there, held⟩ := at_.reachedBegun.resolved6
  rw [at_.received.base, log] at there
  obtain ⟨hop, rfl, resolved⟩ := held a (((c.link_at split there).2 _ start) ▸ (runs_learn_none runs untaught).known a known)
  exact ⟨hop, (LinkLayerState.ip6Of_toList hop).symm, resolved⟩

#print axioms CallRan.resolved_begun

end StackAccept
