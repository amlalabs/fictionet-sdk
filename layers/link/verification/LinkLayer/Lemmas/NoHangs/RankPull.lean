import LinkLayer.Lemmas.NoHangs.RankArp
import LinkLayer.Lemmas.NoHangs.RankTimers
import LinkLayer.Step.Driven.Plan.Pulled

/-! # `pull` does not raise `nhRank`

A `pull` at the link's clock answers nothing and changes nothing, or runs
the timers when due, the ARP failure pass when due, and pops the owed-up
ring, which the rank does not read (`LinkDriven.pull_rest`). The timers
and the pass keep or lower the rank (`pull_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerNdCore

set_option autoImplicit false

namespace LinkNoHangs

/-- **A `pull` at the link's clock does not raise the rank.** -/
theorem pull_rank {c : _root_.Link.Calls.Config} {y y' : ArrayLink} {q : _root_.Link.Calls.State}
    {now : U64} {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (inv : StateInv c y q) (le : min now.val (U64.max - 1) ≤ y.now.val)
    (run : linkTakes.pull y now = ok (p, y')) : nhRank y' ≤ nhRank y := by
  rcases LinkDriven.pull_rest le run with ⟨rfl, -⟩ | ⟨z, y2, hz, which, ey⟩
  · exact le_refl _
  obtain ⟨qz, invz, rz⟩ : ∃ qz, StateInv c z qz ∧ nhRank z ≤ nhRank y := by
    by_cases hge : y.now ≥ y.due
    · rw [ite_eq_left hge] at hz
      have hdue : y.due.val ≤ y.now.val := hge
      obtain ⟨z', _, qz, tpost⟩ := timers_spec inv hdue
      rw [tpost.run, ok.injEq] at hz
      subst hz
      exact ⟨qz, tpost.inv, (timers_rank inv hdue tpost.run).2.2.2.2⟩
    · rw [ite_eq_right hge, ok.injEq] at hz
      subst hz
      exact ⟨q, inv, le_refl _⟩
  have r2 : nhRank y2 ≤ nhRank z := by
    rcases which with rfl | fail
    · exact le_refl _
    · obtain ⟨failed, scan⟩ := fail_rank invz.owed_up_start_lt invz.owed_up_len_le fail
      exact (scan_rank scan).1
  have r3 : nhRank y' = nhRank y2 :=
    nhRank_congr (by rw [ey]) (by rw [ey]) (by rw [ey]) (by rw [ey]) (by rw [ey]) (by rw [ey])
      (by rw [ey]) (by rw [ey])
  omega

end LinkNoHangs
