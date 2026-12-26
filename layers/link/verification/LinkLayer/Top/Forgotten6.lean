import LinkLayer.Top.TimersRest

/-! # A neighbor that Link looks up and has not asked for yet

With no timer due, Link owes a neighbor its first solicitation for one of two reasons. No address of the host is assigned to
send it from. Or more than eight others lost their entries that were solicited less than RetransTimer ago: Link has room for
the times of eight, so it does not know that this neighbor is not one of them. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed} {now t : U64}

/-- As in `LinkConfigRel.ahead_of_rests`, the link's own clock may be behind its log, whose time is `now`. -/
theorem LinkConfigRel.unasked6 (rel : LinkConfigRel c₀ { s with now } l h) (le : s.now.val ≤ now.val)
    (le' : now.val ≤ t.val) (rests : TimersRest s t) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      ∀ a, (a, .multicastNs) ∈ cs.state.nd.owedNs → cs.state.nd.nsTimes a = [] →
        (¬ ∃ b, cs.state.nd.assigned b = true) ∨
          t.val < cs.state.nd.since a + cs.state.nd.vars.retransTimer ∧
            ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ a ∉ others ∧ 8 < others.length ∧
              ∀ b ∈ others, ∃ w ∈ cs.state.nd.lost b, t.val < w + cs.state.nd.vars.retransTimer := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  refine ⟨cs, body.runs, fun a owed never => ?_⟩
  rcases rests with ip | small | ⟨here, rows, -⟩
  · cases ip.symm.trans inv.medium
  · have : 1280 ≤ s.device_mtu.val := inv.mtu_bounds.1.trans inv.mtu_bounds.2
    omega
  obtain rfl : s.now = now := UScalar.eq_of_val_eq (by omega)
  refine or_iff_not_imp_left.mpr fun source => ?_
  have sends : ¬ awaitsTest s.nd := fun waits => source (inv.awaitsTest_iff.mp waits).1
  obtain ⟨n, member, read⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp owed)
  obtain ⟨some_, asks, rfl⟩ : n.address ≠ 0#u128 ∧ n.want_ns ≠ .Nothing ∧ ip6Of n.address = a := by
    cases is : n.want_ns <;> simp_all [readSolicit]
  have live : n.failed = false := by
    cases failed : n.failed with
    | false => rfl
    | true => exact absurd (inv.cache_failed n member some_ failed).2.1 asks
  have due := rows.solicitations sends n member some_ asks
  cases spaced : n.ns_spaced_from with
  | Never => simp [spaced] at due
  | At w =>
    rw [spaced] at due
    have since := (inv.cache_spaced_le_since n member some_ w spaced).trans ((inv.cache_fields n member some_).since_owed live).1
    obtain ⟨others, distinct, more, all⟩ :=
      (inv.ns_sourced.rows n member some_ w spaced).resolve_left (by simp [never])
    rw [inv.vars_eq]
    refine ⟨by dsimp only at *; omega, others, distinct, fun mine => ?_, more, fun b other => ?_⟩
    · obtain ⟨w, gone, -⟩ := all _ mine
      obtain ⟨_, asked, -⟩ := inv.ns_sourced.earlier _ w gone
      simp [never] at asked
    · obtain ⟨w, gone, le⟩ := all b other
      exact ⟨w, gone, by dsimp only at *; omega⟩

end LinkLayerForm
