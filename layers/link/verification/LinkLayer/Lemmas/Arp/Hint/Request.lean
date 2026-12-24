import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.WriteRequest
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.ResCap.Helpers

/-! # IPv4 neighbour-hint coherence across the ARP failure scan and requests

`Link::owe_up`, `Link::fail_due_arp` (which clears only `Unresolved` rows,
below `neighbours_used`, never the hint's `Resolved` row),
`Link::request_header` and `Link::write_request` keep `LinkCoherent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-! ## Part 5: ARP failure scan, request header, and request emission -/

/-- `Link::owe_up` preserves `LinkCoherent`. -/
theorem owe_up_preserves_coherent {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (coh : LinkCoherent s) (h : Link.owe_up Mem s item = ok (b, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (queue_up_arp_unchanged ((LinkEffect.owe_up_run Mem).mp h))

/-- `Link::fail_due_arp` preserves `LinkCoherent`: it only clears `Unresolved`
slots (which lie below `neighbours_used` and cannot match a live `Resolved`
hint). -/
theorem fail_due_arp_preserves_coherent {s s' : ArrayLink} {now : U64}
    (coh : LinkCoherent s)
    (h : Link.fail_due_arp Mem s now = ok s') :
    LinkCoherent s' := by
  refine fail_due_arp_preserves (P := LinkCoherent)
    (fun p hq => p.of_unchanged (queue_up_arp_unchanged hq)) ?_ coh h
  intro a at' n put free _ p hget hunres hmut
  generalize ({ n with kept := .Empty, want := .No, «until» := free } : Neighbour) = x
  obtain ⟨hat8, -, hback⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at' n put hmut
  have hat8' : at'.val < 8 := by rwa [nb_len_8] at hat8
  have hat_lt_u : at'.val < a.neighbours_used.val := by
    by_contra hge
    have hempty := (p.tail_empty at'.val (by omega)
      (by rw [slice_len_8]; exact hat8') n
      (by rw [slice_getElem_eq_array]; exact hget)).1
    exact LinkEffect.isPending_ne_empty hunres hempty
  have hval : (arrayMutBack a.neighbours (put x)).val = a.neighbours.val.set at'.val x := hback x
  refine ⟨by rw [slice_len_8]; have := p.used_le; rwa [slice_len_8] at this, ?_, ?_⟩
  · intro j hge hj8 m hm
    change a.neighbours_used.val ≤ j at hge
    rw [slice_len_8] at hj8
    rw [slice_getElem_eq_array] at hm
    change (arrayMutBack a.neighbours (put x)).val[j]? = some m at hm
    rw [hval, List.getElem?_set_ne (by omega)] at hm
    exact p.tail_empty j hge (by rw [slice_len_8]; exact hj8) m
      (by rw [slice_getElem_eq_array]; exact hm)
  · intro hnz
    obtain ⟨hlt_u, m, hget_m, row⟩ := p.hint_valid hnz
    have hne : at'.val ≠ a.neighbour_hint.at.val := by
      intro heq
      rw [← heq, slice_getElem_eq_array, hget] at hget_m
      cases hget_m
      have hres := row.1
      exact LinkEffect.isPending_ne_resolved hunres hres
    refine ⟨hlt_u, m, ?_, row⟩
    show (arrayMutBack a.neighbours (put x)).to_slice.val[a.neighbour_hint.at.val]? = some m
    rw [Array.val_to_slice, hval, List.getElem?_set_ne hne]
    simpa [Array.val_to_slice] using hget_m

/-- `Link::request_header` preserves `LinkCoherent`. -/
theorem request_header_preserves_coherent {s s' : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (coh : LinkCoherent s)
    (h : Link.request_header Mem s = ok (o, s')) :
    LinkCoherent s' := by
  cases (request_header_effect Mem s o s').mp h with
  | early _ => exact coh
  | scanned _ hfail hscan =>
    have coh1 := fail_due_arp_preserves_coherent coh hfail
    exact coh1.of_unchanged ⟨by rw [hscan.frame], by rw [hscan.frame], by rw [hscan.frame]⟩

/-- `Link::write_request` preserves `LinkCoherent`: it only increments `sent`
and stamps `asked` on an `Unresolved` slot returned by `wanted`. -/
theorem write_request_preserves_coherent {s s' : ArrayLink} {out out' : Slice U8}
    (coh : LinkCoherent s)
    (h : Link.write_request Mem s out = ok (s', out')) :
    LinkCoherent s' := by
  obtain ⟨at_, count, hwanted, rest⟩ := write_request_effect Mem h
  obtain ⟨hlen, same, other⟩ := rest
  rw [neighbours_len_eq, ok.injEq] at hlen
  subst hlen
  by_cases h8 : at_ = 8#usize
  · rw [same h8]; exact coh
  · have written := other h8
    have hused := written.keeps.neighbours_used
    have hhint := written.keeps.neighbour_hint
    obtain ⟨s1, back, asMut, rows⟩ := written.rows
    obtain ⟨n1, put, sent, rows⟩ := rows
    obtain ⟨index, hnb⟩ := rows
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨hat8, hn1_get, hback⟩ :=
      LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours at_ n1 put index
    have hat8' : at_.val < 8 := by rwa [nb_len_8] at hat8
    have hval : s'.neighbours.val =
        s.neighbours.val.set at_.val { n1 with kept := .Unresolved, sent := sent, asked := .At s.now } := by
      rw [hnb]; exact hback _
    obtain ⟨idx, wpost⟩ := wanted_spec s s.now
    rw [wpost.run, ok.injEq] at hwanted
    have hat_eq : idx = at_ := hwanted
    rw [hat_eq] at wpost
    obtain ⟨-, nw, hnw_get, found⟩ := wpost.found hat8'
    have hn1_unres : isPending n1.kept := by
      rw [hnw_get] at hn1_get; cases hn1_get; exact found.1
    have hat_lt_u : at_.val < s.neighbours_used.val := by
      by_contra hge
      have hempty := (coh.tail_empty at_.val (by omega)
        (by rw [slice_len_8]; exact hat8') n1
        (by rw [slice_getElem_eq_array]; exact hn1_get)).1
      exact LinkEffect.isPending_ne_empty hn1_unres hempty
    refine ⟨by rw [slice_len_8, hused]; have := coh.used_le; rwa [slice_len_8] at this, ?_, ?_⟩
    · intro j hge hj8 m hm
      rw [hused] at hge
      rw [slice_len_8] at hj8
      rw [slice_getElem_eq_array, hval, List.getElem?_set_ne (by omega)] at hm
      exact coh.tail_empty j hge (by rw [slice_len_8]; exact hj8) m
        (by rw [slice_getElem_eq_array]; exact hm)
    · intro hnz
      rw [hhint] at hnz ⊢
      rw [hused]
      obtain ⟨hlt_u, m, hget_m, row⟩ := coh.hint_valid hnz
      have hne : at_.val ≠ s.neighbour_hint.at.val := by
        intro heq
        rw [← heq, slice_getElem_eq_array, hn1_get] at hget_m
        cases hget_m
        have hres := row.1
        exact LinkEffect.isPending_ne_resolved hn1_unres hres
      refine ⟨hlt_u, m, ?_, row⟩
      rw [Array.val_to_slice, hval, List.getElem?_set_ne hne]
      simpa [Array.val_to_slice] using hget_m

end LinkLayerArp
