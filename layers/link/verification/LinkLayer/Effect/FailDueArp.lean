import LinkLayer.Inv.State.Memory
import LinkLayer.Effect.QueueUp
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend
import Library

/-! # `Link::fail_due_arp`: what each pass does

`fail_due_arp` walks the ARP table once. At each `Unresolved` row out of
requests it queues an unreachable notice up (`Link::queue_up`) and, when the
notice was queued, writes a new row in that place; every other row and every
other part is kept. So a property of the link that a queued notice keeps,
and that writing any row over an `Unresolved` one keeps, holds after the
pass (`fail_due_arp_preserves`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkEffect

/-- **`fail_due_arp` keeps what each of its steps keeps.** -/
theorem fail_due_arp_preserves {P : ArrayLink → Prop} {s s' : ArrayLink} {now : U64}
    (queued : ∀ {a b : ArrayLink} {item : OwedUp} {limit : Usize} {flag : Bool},
      P a → Link.queue_up Mem a item limit = ok (flag, b) → P b)
    (cleared : ∀ {a : ArrayLink} {at' : Usize} {n : Neighbour} {put : Neighbour → Slice Neighbour}
      {x : Neighbour}, P a → a.neighbours.val[at'.val]? = some n → n.kept = .Unresolved →
      Slice.index_mut_usize a.neighbours.to_slice at' = ok (n, put) →
      P { a with neighbours := arrayMutBack a.neighbours (put x) })
    (start : P s) (h : Link.fail_due_arp Mem s now = ok s') : P s' := by
  have hloop : ∀ (fuel : Nat) (st st' : ArrayLink) (at_ : Usize),
      8 - at_.val ≤ fuel → P st →
      Link.fail_due_arp_loop Mem st now at_ = ok st' → P st' := by
    intro fuel
    induction fuel with
    | zero =>
      intro st st' at_ hfuel p hl
      rw [Link.fail_due_arp_loop] at hl
      rw [neighbours_len_eq, Std.bind_ok] at hl
      have hge : ¬ (at_ < 8#usize) := by scalar_tac
      rw [ite_eq_right hge, ok.injEq] at hl
      subst hl; exact p
    | succ k ih =>
      intro st st' at_ hfuel p hl
      rw [Link.fail_due_arp_loop] at hl
      rw [neighbours_len_eq, Std.bind_ok] at hl
      by_cases hlt : at_ < 8#usize
      · rw [ite_eq_left hlt] at hl
        rw [mem_nb_ref, Std.bind_ok] at hl
        obtain ⟨n, hread, hl⟩ := Library.bind_ok_inv hl
        have hn_get : st.neighbours.val[at_.val]? = some n :=
          (LinkLayerResCap.slice_index_ok_bounds st.neighbours at_ n hread).2
        obtain ⟨b, hb, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨st1, hst1, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨at1, hat1, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hv, ok.injEq] at hat1; subst hat1
        have h1v : (1#usize : Usize).val = 1 := rfl
        have p1 : P st1 := by
          cases hb_val : b with
          | false =>
            rw [hb_val, ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
            subst hst1; exact p
          | true =>
            have hunres : n.kept = .Unresolved := by
              cases hk : n.kept <;> rw [hk, ok.injEq] at hb <;> simp [hb_val] at hb ⊢
            rw [hb_val, ite_eq_left rfl] at hst1
            by_cases hsent : n.sent = ARP_ATTEMPTS
            · rw [ite_eq_left hsent] at hst1
              obtain ⟨b1, -, hst1⟩ := Library.bind_ok_inv hst1
              cases b1 with
              | false =>
                rw [ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
                subst hst1; exact p
              | true =>
                rw [ite_eq_left rfl] at hst1
                obtain ⟨i1, -, hst1⟩ := Library.bind_ok_inv hst1
                obtain ⟨⟨b2, st2⟩, hqu, hst1⟩ := Library.bind_ok_inv hst1
                simp only [Std.uncurry_apply_pair] at hst1
                have p2 : P st2 := queued p hqu
                have keep := queue_up_keeps_parts Mem hqu
                cases b2 with
                | false =>
                  rw [ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
                  subst hst1; exact p2
                | true =>
                  rw [ite_eq_left rfl] at hst1
                  obtain ⟨⟨s1, back⟩, hmut0, hst1⟩ := Library.bind_ok_inv hst1
                  rw [array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hmut0
                  obtain ⟨rfl, rfl⟩ := hmut0
                  simp only [Std.uncurry_apply_pair] at hst1
                  obtain ⟨⟨n1, put⟩, hmut, hst1⟩ := Library.bind_ok_inv hst1
                  simp only [Std.uncurry_apply_pair] at hst1
                  obtain ⟨i2, -, hst1⟩ := Library.bind_ok_inv hst1
                  rw [ok.injEq] at hst1
                  subst hst1
                  obtain ⟨_, hn1_get, -⟩ :=
                    LinkLayerResCap.slice_index_mut_ok_bounds st2.neighbours at_ n1 put hmut
                  have hn1_unres : n1.kept = .Unresolved := by
                    rw [keep.neighbours, hn_get] at hn1_get
                    cases hn1_get
                    exact hunres
                  exact cleared p2 hn1_get hn1_unres hmut
            · rw [ite_eq_right hsent, ok.injEq] at hst1
              subst hst1; exact p
        exact ih st1 st' v (by omega) p1 hl
      · rw [ite_eq_right hlt, ok.injEq] at hl
        subst hl; exact p
  exact hloop 8 s s' 0#usize (by decide) start h

end LinkEffect
