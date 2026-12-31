import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Effect.WhenElapsed

/-! # `discovery::Link::unsendable6`, the one place proofs read it

A solicitation that no address can send: its lookup ends once its solicitation
is due (when no address is tested) or once three `RetransTimer`s pass since the
last solicitation sent or state entry (while an address is tested), unless IP
has no room for the notice. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerResCap

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

theorem unsendable_base_spec (row : nd.Neighbour6) :
    ∃ b, discovery.unsendable_base row = ok b ∧ b.val = unsendableBaseVal row := by
  unfold discovery.unsendable_base unsendableBaseVal
  by_cases hs : row.sent > 0#u8
  · have hpos : 0 < row.sent.val := by scalar_tac
    simp only [hs, ↓reduceIte, hpos]
    cases hsp : row.ns_spaced_from <;> exact ⟨_, rfl, rfl⟩
  · have hnot : ¬ (0 < row.sent.val) := by scalar_tac
    simp only [hs, ↓reduceIte, hnot]
    exact ⟨row.since, rfl, rfl⟩

theorem unsendable_wait_spec (retrans : U64) :
    ∃ w, discovery.unsendable_wait retrans = ok w ∧ w.val = unsendableWaitVal retrans.val := by
  unfold discovery.unsendable_wait unsendableWaitVal
  refine ⟨core.num.U64.saturating_add (core.num.U64.saturating_add retrans retrans) retrans, by simp [lift], ?_⟩
  simp [Library.u64_saturating_add_val]

/-- Row `row` wants a solicitation and has no unicast address to send it from,
and either no address is tested (and its spacing elapsed) or an address is
tested and three `RetransTimer`s (plus spacing) elapsed. -/
structure Unsendable (s : lm.State) (now : U64) (row : nd.Neighbour6) : Prop where
  wants : row.want_ns ≠ .Nothing
  source : nd.Nd.assigned_source lm.mem s.nd = ok 0#u128
  spaced : discovery.Link.ns_ready lm.mem s row.ns_spaced_from now = ok true
  due : nd.Nd.has_tentative lm.mem s.nd = ok false ∨
    (nd.Nd.has_tentative lm.mem s.nd = ok true ∧
      unsendableBaseVal row + unsendableWaitVal s.nd.retrans_ms.val ≤ now.val)

/-- Only the own addresses, `RetransTimer` and the row matter. -/
theorem Unsendable.of_same {s s' : lm.State} {now : U64} {row : nd.Neighbour6} (unsendable : Unsendable s now row)
    (own : s'.nd.own = s.nd.own) (len : s'.nd.own_len = s.nd.own_len) (retrans : s'.nd.retrans_ms = s.nd.retrans_ms) :
    Unsendable s' now row := by
  obtain ⟨wants, source, spaced, due⟩ := unsendable
  refine ⟨wants, ?_, ?_, ?_⟩
  · simpa only [nd.Nd.assigned_source, nd.Nd.owned, own, len] using source
  · simpa only [discovery.Link.ns_ready, retrans] using spaced
  · rcases due with untested | ⟨tested, elapsed⟩
    · exact .inl (by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using untested)
    · exact .inr ⟨by simpa only [nd.Nd.has_tentative, nd.Nd.owned, own, len] using tested, by rw [retrans]; exact elapsed⟩

/-- The effect relation of `discovery::Link::unsendable6` on row `row` at `place`. -/
inductive Unsendable6Run (s : lm.State) (now : U64) (place : Usize) (row : nd.Neighbour6) : lm.State → Prop
  | stays (sendable : ¬ Unsendable s now row) : Unsendable6Run s now place row s
  | full (unsendable : Unsendable s now row)
      (refused : discovery.Link.no_source_place lm.mem s row = ok (false, s)) : Unsendable6Run s now place row s
  | ends {told s' : lm.State} (unsendable : Unsendable s now row)
      (giveUp : discovery.Link.no_source_place lm.mem s row = ok (true, told))
      (forget : discovery.Link.forget6 lm.mem told place = ok s') : Unsendable6Run s now place row s'

theorem unsendable6_run {s s' : lm.State} {now : U64} {place : Usize}
    (run : discovery.Link.unsendable6 lm.mem s now place = ok s') :
    ∃ row, s.nd.cache.val[place.val]? = some row ∧ Unsendable6Run s now place row s' := by
  unfold discovery.Link.unsendable6 at run
  rw [mem_cache_ref, Std.bind_ok] at run
  obtain ⟨row, index, run⟩ := result_bind_eq_ok run
  refine ⟨row, (cache_index_bounds s.nd.cache place row index).2, ?_⟩
  obtain ⟨wait, hwait, hwaitv⟩ := unsendable_wait_spec s.nd.retrans_ms
  rw [hwait, Std.bind_ok] at run
  obtain ⟨tests, test, run⟩ := result_bind_eq_ok run
  obtain ⟨due, hdue, run⟩ := result_bind_eq_ok run
  obtain ⟨nothing, read, run⟩ := result_bind_eq_ok run
  have same : nothing = true ↔ row.want_ns = .Nothing := by
    cases asked : row.want_ns <;> rw [asked] at read <;>
      obtain rfl := Library.ok_inj read <;> simp
  obtain ⟨source, assigned, answer⟩ := result_bind_eq_ok run
  have hdue_iff : due = true ↔
      discovery.Link.ns_ready lm.mem s row.ns_spaced_from now = ok true ∧
      (tests = false ∨ (tests = true ∧ unsendableBaseVal row + unsendableWaitVal s.nd.retrans_ms.val ≤ now.val)) := by
    cases tests with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdue
      have hr : discovery.Link.ns_ready lm.mem s row.ns_spaced_from now = ok due := hdue
      constructor
      · intro h; subst h; exact ⟨hr, .inl rfl⟩
      · rintro ⟨hr', _⟩; exact Library.ok_inj (hr.symm.trans hr')
    | true =>
      simp only [↓reduceIte] at hdue
      obtain ⟨base, hbase, hbasev⟩ := unsendable_base_spec row
      rw [hbase, Std.bind_ok] at hdue
      obtain ⟨b1, hb1, hdue⟩ := result_bind_eq_ok hdue
      obtain ⟨b2, hb2, hdue⟩ := result_bind_eq_ok hdue
      obtain rfl := Library.ok_inj hdue
      rw [LinkLayerState.elapsed_spec] at hb1
      have hb1v : b1 = decide (base.val + wait.val ≤ now.val) := (Library.ok_inj hb1).symm
      constructor
      · intro h
        rw [Bool.and_eq_true] at h
        have h1 : base.val + wait.val ≤ now.val := of_decide_eq_true (hb1v ▸ h.1)
        exact ⟨h.2 ▸ hb2, .inr ⟨rfl, by rw [← hbasev, ← hwaitv]; exact h1⟩⟩
      · rintro ⟨hr', hcase⟩
        rcases hcase with hfalse | ⟨-, hle⟩
        · cases hfalse
        · have h2 : b2 = true := Library.ok_inj (hb2.symm.trans hr')
          have h1 : b1 = true := by rw [hb1v, decide_eq_true (by rw [hbasev, hwaitv]; exact hle)]
          simp [h1, h2]
  split at answer
  · rename_i ends
    obtain ⟨⟨wants_nb, rfl⟩, hdue_t⟩ : ((¬ nothing = true) ∧ source = 0#u128) ∧ due = true := by
      simpa using ends
    have wants : row.want_ns ≠ .Nothing := fun h => wants_nb (same.mpr h)
    obtain ⟨hspaced, htest_or⟩ := hdue_iff.mp hdue_t
    have unsendable : Unsendable s now row :=
      ⟨wants, assigned, hspaced, htest_or.imp (fun (h : tests = false) => by subst h; exact test)
        (fun ⟨(h : tests = true), hle⟩ => ⟨by subst h; exact test, hle⟩)⟩
    obtain ⟨⟨told, mid⟩, giveUp, rest⟩ := result_bind_eq_ok answer
    cases told with
    | true => exact .ends unsendable giveUp rest
    | false =>
      obtain rfl := (no_source_place_fields giveUp).2.2.2.2.1 rfl
      obtain rfl := Library.ok_inj rest
      exact .full unsendable giveUp
  · rename_i stays
    obtain rfl := Library.ok_inj answer
    refine .stays fun ⟨wants, source', spaced', due'⟩ => stays ?_
    obtain rfl := Library.ok_inj (assigned.symm.trans source')
    have hnot : nothing = false := Bool.eq_false_iff.mpr fun h => wants (same.mp h)
    have hdue_t : due = true := hdue_iff.mpr ⟨spaced', due'.imp
      (fun h => Library.ok_inj (test.symm.trans h))
      (fun ⟨h, hle⟩ => ⟨Library.ok_inj (test.symm.trans h), hle⟩)⟩
    simp [hnot, hdue_t]

end LinkEffect
