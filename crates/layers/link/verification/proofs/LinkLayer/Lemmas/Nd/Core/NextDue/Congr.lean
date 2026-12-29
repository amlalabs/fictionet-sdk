import LinkLayer.Lemmas.Nd.Core.NextDue

/-! # `next_due` reads Neighbor Discovery's state alone -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The last reported router does not affect the next deadline. -/
theorem next_due_congr {s s' : lm.State} {d : U64}
    (nd : s'.nd = { s.nd with router_told := s'.nd.router_told }) (own : s.nd.own_len.val ≤ 4)
    (h : discovery.Link.next_due lm.mem s = ok d) : discovery.Link.next_due lm.mem s' = ok d := by
  obtain ⟨d1, hd1, hdb1, hw1⟩ := next_due_spec s' (by rw [nd]; exact own)
  obtain ⟨d2, hd2, hdb2, hw2⟩ := next_due_spec s own
  rw [h, ok.injEq] at hd2
  subst hd2
  have b1 : dueBound { s with due := d1 } := by
    unfold dueBound at hdb1 ⊢
    dsimp only at hdb1 ⊢
    rw [nd] at hdb1
    exact hdb1
  rw [nd] at hw1
  have le1 : d1.val ≤ d.val := by
    rcases hw2 with e | ⟨i, hi, o, ho, htent, e⟩ | ⟨nb, hnb, hnbz, e | ⟨hwn, e⟩⟩ | ⟨r, hr, hnz, e⟩
    · rw [e]; exact b1.1
    · rw [e]; exact b1.2.1 i hi o ho htent
    · rw [e]; exact (b1.2.2.1 nb hnb hnbz).1
    · rw [e]; exact (b1.2.2.1 nb hnb hnbz).2 hwn
    · rw [e]; exact b1.2.2.2 r hr hnz
  have le2 : d.val ≤ d1.val := by
    rcases hw1 with e | ⟨i, hi, o, ho, htent, e⟩ | ⟨nb, hnb, hnbz, e | ⟨hwn, e⟩⟩ | ⟨r, hr, hnz, e⟩
    · rw [e]; exact hdb2.1
    · rw [e]; exact hdb2.2.1 i hi o ho htent
    · rw [e]; exact (hdb2.2.2.1 nb hnb hnbz).1
    · rw [e]; exact (hdb2.2.2.1 nb hnb hnbz).2 hwn
    · rw [e]; exact hdb2.2.2.2 r hr hnz
  rw [hd1, UScalar.eq_of_val_eq (show d1.val = d.val by omega)]

end LinkLayerNdCore
