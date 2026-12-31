import LinkLayer.Step.Driven.Notices.TimerRuns
import LinkLayer.Top.Form.Ethernet.Rel

/-! # A neighbor that Link looks up and has not asked for yet

Before its next timer, Link owes a neighbor its first solicitation for one of two reasons. No address of the host is assigned
to send it from. Or more than eight others lost their entries that were solicited less than RetransTimer ago: Link has room
for the times of eight, so it does not know that this neighbor is not one of them. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {t : Nat}

/-- An entry that is owed a multicast solicitation began less than RetransTimer ago, and so did the last one to its neighbor go
out, or more than eight others lost their entries that were solicited since. -/
theorem owed_lately {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (sends : ¬ awaitsTest s.nd)
    (rests : s.due.val = U64.max ∨ t < s.due.val) {a : _root_.Link.Nd.Ip6} (owed : (a, .multicastNs) ∈ q.nd.owedNs) :
    t < q.nd.since a + q.nd.vars.retransTimer ∧
      ((∃ w ∈ (q.nd.nsTimes a).getLast?, t < w + q.nd.vars.retransTimer) ∨
        ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ a ∉ others ∧ 8 < others.length ∧
          ∀ b ∈ others, ∃ w ∈ q.nd.lost b, t < w + q.nd.vars.retransTimer) := by
  obtain ⟨n, member, read⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp owed)
  obtain ⟨some_, asks, rfl⟩ : n.address ≠ 0#u128 ∧ n.want_ns ≠ .Nothing ∧ ip6Of n.address = a := by
    cases is : n.want_ns <;> simp_all [readSolicit]
  have live : n.failed = false := by
    cases failed : n.failed with
    | false => rfl
    | true => exact absurd (inv.cache_failed n member some_ failed).2.1 asks
  obtain ⟨w, spaced, due⟩ := LinkDriven.spaced_lately inv sends rests member some_ asks
  have since := (inv.cache_spaced_le_since n member some_ w spaced).trans ((inv.cache_fields n member some_).since_owed live).1
  have later {w' : Nat} (le : w.val ≤ w') := due.trans_le (Nat.add_le_add_right le s.nd.retrans_ms.val)
  rw [inv.vars_eq]
  refine ⟨later since, ?_⟩
  rcases inv.ns_sourced.rows n member some_ w spaced with ⟨w', last, le⟩ | ⟨others, distinct, more, all⟩
  · exact .inl ⟨w', last, later le⟩
  by_cases mine : ip6Of n.address ∈ others
  · obtain ⟨_, gone, le⟩ := all _ mine
    obtain ⟨w', last, le'⟩ := inv.ns_sourced.earlier _ _ gone
    exact .inl ⟨w', last, later (le.trans le')⟩
  · exact .inr ⟨others, distinct, mine, more, fun b other =>
      have ⟨w', gone, le⟩ := all b other
      ⟨w', gone, later le⟩⟩

theorem LinkConfigRel.unasked6 (rel : LinkConfigRel c₀ s l h) (rests : s.due.val = U64.max ∨ t < s.due.val) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      ∀ a, (a, .multicastNs) ∈ cs.state.nd.owedNs → cs.state.nd.nsTimes a = [] →
        (¬ ∃ b, cs.state.nd.assignedUnicast b = true) ∨
          t < cs.state.nd.since a + cs.state.nd.vars.retransTimer ∧
            ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ a ∉ others ∧ 8 < others.length ∧
              ∀ b ∈ others, ∃ w ∈ cs.state.nd.lost b, t < w + cs.state.nd.vars.retransTimer := by
  obtain ⟨cs, body⟩ := rel
  refine ⟨cs, body.runs, fun a owed never => or_iff_not_imp_left.mpr fun source => ?_⟩
  exact (owed_lately body.inv (fun waits => source (body.inv.awaitsTest_iff.mp waits).1) rests owed).imp_right
    (·.resolve_left (by simp [never]))

end LinkLayerForm
