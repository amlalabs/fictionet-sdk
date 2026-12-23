import StackProofs.Top.Glue.PollNativeRoutedLiftBase

/-! The end of an IPv4 reassembly about a destination the host takes in: the timed event with
its Time Exceeded, from any valid one, by the reassembly's own deadline. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st : IpEvolvedState}

/-- A valid error `owe` about the first fragment `z` of the reassembly `k`, whose destination the
host takes in at the clock `now` of its end, with room for it, is one step of the relation. -/
theorem expire4_owes_step {k : Key} {r : Reassembly} {z : Zero} {now : U64} {owe : List StackBoundary.Frame}
    (entry : (k, r) ∈ st.q.reasm) (key : ∃ a b p i, k = .v4 a b p i)
    (ended : r.deadline ≤ now.val) (open_ : ¬ ∃ n z, Finished r n z)
    (zero : r.zero = some z) (live : r.abandoned = false)
    (taken : (st.takenFor4 now z.invoking).v4.isSome = true)
    (reply : TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths (st.takenFor4 now z.invoking)
      (selectRoute4 st.routes4 (wireSource4 z.invoking) now) z owe) :
    IpNativeRoutedStep c₀ st (.evolved (.taken (.expireReasm4 now.val k owe) now (st.takenFor4 now z.invoking)
        (selectRoute4 st.routes4 (wireSource4 z.invoking) now) none))
      { st with q := { st.q with
          owed := st.q.owed ++ owe, reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } } := by
  refine ⟨⟨id, (fun no => by cases no), .inr rfl, IpEvolvedState.takenFor4_taking now _,
    fun gw chosen => ⟨_, selectRoute4_longest _ _ _ chosen⟩, (fun _ no => by cases no), _, ?_, rfl⟩,
    rfl, rfl, r, z, entry, zero, rfl, taken, rfl, reply⟩
  obtain ⟨some_, owed, full, out, x, response, cut, fits, _⟩ := reply
  exact StepExpireReasm4Facts.step (ch := ipChoices) (r := r) {
    mem := entry, key_v4 := key
    timed_out := ended
    unfinished := open_
    reply := Or.inr ⟨some_, z, full, out, x, zero, live, owed, cut, fits, response⟩
    state_eq := rfl }

#print axioms expire4_owes_step

end StackGlue.Poll
