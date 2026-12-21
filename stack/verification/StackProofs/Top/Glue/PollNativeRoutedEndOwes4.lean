import StackProofs.Top.Glue.PollNativeRoutedLiftBase

/-! The end of an IPv4 reassembly about a destination the host takes in: the timed event with
its Time Exceeded, from any valid one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st : IpEvolvedState}

/-- The host for the expiry of `k` goes by the timeout that reassembly was opened under. -/
theorem hostConfigFor_expire {k : Key} {r : Reassembly} (entry : (k, r) ∈ st.q.reasm)
    (alone : ∀ r', (k, r') ∈ st.q.reasm → r' = r) (now : Nat) (owe : List StackBoundary.Frame) :
    st.hostConfigFor c₀ (.expireReasm4 now k owe) = { st.hostConfig c₀ with timeout4 := st.lifetime k r.first } := by
  have found : st.q.reasm.find? (fun open_ => decide (open_.1 = k)) = some (k, r) := by
    cases is : st.q.reasm.find? (fun open_ => decide (open_.1 = k)) with
    | none => exact absurd rfl (of_decide_eq_false (Bool.eq_false_iff.mpr (List.find?_eq_none.mp is _ entry)))
    | some other =>
      have key : other.1 = k := by
        have found := List.find?_some is; exact of_decide_eq_true found
      have inside := List.mem_of_find?_eq_some is
      obtain ⟨k', r'⟩ := other
      obtain rfl : k' = k := key
      rw [alone r' inside]
  unfold IpEvolvedState.hostConfigFor timedKey4
  simp only [Option.bind_some, found, Option.map_some]

/-- A valid error `owe` about the first fragment `z` of the reassembly `k`, whose destination the
host takes in at the clock `now` of its end, with room for it, is one step of the relation. -/
theorem expire4_owes_step {k : Key} {r : Reassembly} {z : Zero} {now : U64} {owe : List StackBoundary.Frame}
    (entry : (k, r) ∈ st.q.reasm) (alone : ∀ r', (k, r') ∈ st.q.reasm → r' = r) (key : ∃ a b p i, k = .v4 a b p i)
    (ended : r.first + st.lifetime k r.first ≤ now.val) (open_ : ¬ ∃ n z, Finished r n z)
    (zero : r.zero = some z) (live : r.abandoned = false)
    (taken : (st.takenFor4 c₀ now z.invoking).v4.isSome = true)
    (reply : TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths (st.takenFor4 c₀ now z.invoking)
      (selectRoute4 st.routes4 (wireSource4 z.invoking) now) z owe) :
    IpNativeRoutedStep c₀ st (.timed (.own (.expireReasm4 now.val k owe) now (st.takenFor4 c₀ now z.invoking)
        (selectRoute4 st.routes4 (wireSource4 z.invoking) now) none))
      { st with q := { st.q with
          owed := st.q.owed ++ owe, reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } } := by
  refine ⟨⟨k, rfl⟩, ⟨.inr rfl, rfl, r, z, entry, zero, rfl, taken, rfl, reply⟩,
    IpEvolvedState.takenFor4_taking now _, fun gw chosen => ⟨_, selectRoute4_longest _ _ _ chosen⟩,
    (fun _ no => by cases no), _, ?_, rfl⟩
  rw [hostConfigFor_expire entry alone]
  obtain ⟨some_, owed, out, x, response, fits, _⟩ := reply
  exact StepExpireReasm4Facts.step (ch := ipChoices) (r := r) {
    mem := entry, key_v4 := key
    timed_out := by
      rw [hostConfigTaking_timeout, hostConfigWithStatic_timeout]
      obtain ⟨_, _, _, _, rfl⟩ := key
      exact ended
    unfinished := open_
    reply := Or.inr ⟨some_, z, out, x, zero, live, owed, fits, response⟩
    state_eq := rfl }

#print axioms hostConfigFor_expire
#print axioms expire4_owes_step

end StackGlue.Poll
