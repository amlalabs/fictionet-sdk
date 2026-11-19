import TcpEngineRefines.Send.Lookup
import TcpEngineRefines.Send.Ranges

/-! # The retransmission queue's updates

The Send fork's structure lemmas for `send::SentRing` against `SentView`
(`View/Send.lean`): the ring's `len` entries from `head`, oldest first,
are the spec's `outstanding` (RFC 9293 sections 3.3.1 and 3.10.7.4).

- `texts_spec`: `texts` counts an entry with text.
- `ringEntries_push`: storing an entry in the place after the live ones
  appends it.
- `sent_clear_spec`: `clear` holds the empty queue, with no timestamp record.
- `sent_push_back_spec`, both sides: `push_back` appends an entry exactly when
  a place is free (the spec's `sentCapacity`, RFC 9293 section 3.8.1) and
  then the view holds `outstanding ++ [s]`; with no free place it answers
  `false` and leaves the ring unchanged.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {SENT : Usize}

/-- `texts` is 1 for an entry with text, else 0. -/
theorem texts_spec (e : send.Sent) :
    ∃ n : Usize, send.texts e = ok n ∧ n.val = if 0 < e.len.val then 1 else 0 := by
  unfold send.texts
  by_cases h : e.len > 0#u64
  · have h' : 0 < e.len.val := h
    exact ⟨1#usize, by simp only [h, ↓reduceIte], by simp [h']⟩
  · have h' : ¬ 0 < e.len.val := h
    exact ⟨0#usize, by simp only [h, ↓reduceIte], by simp [h']⟩

/-- Storing an entry at the place after the live ones appends it. -/
theorem ringEntries_push (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val < SENT.val) (e : send.Sent) (at_ : Usize)
    (hat : at_.val = (q.head.val + q.len.val) % SENT.val) (len' : Usize)
    (hlen : len'.val = q.len.val + 1) (text' : Usize) :
    ringEntries ({ q with entries := q.entries.set at_ e, len := len', text := text' } :
      send.SentRing SENT) = ringEntries q ++ [e] := by
  have hs : q.entries.val.length = SENT.val := q.entries.property
  have hlt : at_.val < SENT.val := by rw [hat]; exact Nat.mod_lt _ (by omega)
  unfold ringEntries
  simp only [hlen, Array.set_val_eq]
  apply List.ext_getElem?
  intro j
  have hsl : (q.entries.val.set at_.val e).length = SENT.val := by simp [hs]
  rw [List.getElem?_take, List.getElem?_append]
  by_cases hj : j < q.len.val + 1
  · simp only [hj, ↓reduceIte]
    rw [List.getElem?_rotate (by rw [hsl]; omega), hsl]
    by_cases hjl : j < q.len.val
    · have hne : (j + q.head.val) % SENT.val ≠ at_.val := by
        rw [hat, mod_lt_two _ _ (by omega), mod_lt_two _ _ (by omega)]
        split_ifs <;> omega
      rw [List.getElem?_set_ne hne.symm]
      simp only [List.length_take, List.length_rotate, show j < min q.len.val SENT.val by omega,
        ↓reduceIte, List.getElem?_take, hjl, List.getElem?_rotate (show j < q.entries.val.length
          by omega), hs]
    · have hje : j = q.len.val := by omega
      subst hje
      have heq : (q.len.val + q.head.val) % SENT.val = at_.val := by rw [hat, Nat.add_comm]
      rw [heq, List.getElem?_set_self (by omega)]
      simp [List.length_take, List.length_rotate, hs]
      rw [Nat.min_eq_left (by omega), Nat.sub_self]; rfl
  · simp only [hj, ↓reduceIte]
    simp only [List.length_take, List.length_rotate, hs,
      show ¬ j < min q.len.val SENT.val by omega, ↓reduceIte]
    rw [List.getElem?_eq_none (by simp; omega)]

/-- `clear`: the empty queue and no timestamp record. -/
theorem sent_clear_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val) (base : Int)
    (text : List UInt8) :
    ∃ q', send.SentRing.clear q = ok q' ∧ SentView q' base text [] [] ∧
      q'.entries = q.entries := by
  refine ⟨_, rfl, ⟨by simp; omega, by simp, ?_, by simp [ringEntries], by simp [ringEntries],
    List.nodup_nil⟩, rfl⟩
  simp [ringEntries]

/-- `push_back`, both sides. With a free place it appends the entry, and
the view holds `outstanding ++ [s]`; an entry with no timestamp adds no
record. With no free place it answers `false` and changes nothing. -/
theorem sent_push_back_spec (q : send.SentRing SENT) (base : Int) (text : List UInt8)
    (out : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int))
    (view : SentView q base text out live) (e : send.Sent) (s : TcpSpec.Sent)
    (hrel : SentRel base text e s) (hts : e.ts = none) :
    ∃ b q', send.SentRing.push_back q e = ok (b, q') ∧
      (b = true ↔ q.len.val < SENT.val) ∧
      (b = true → SentView q' base text (out ++ [s]) live) ∧
      (b = false → q' = q) := by
  unfold send.SentRing.push_back
  by_cases hfull : q.len >= SENT
  · have hf : SENT.val ≤ q.len.val := hfull
    simp only [hfull, ↓reduceIte]
    exact ⟨false, q, rfl, ⟨fun h => (by cases h), fun h => (by omega)⟩, fun h => (by cases h),
      fun _ => rfl⟩
  have hl : q.len.val < SENT.val := by
    have : ¬ SENT.val ≤ q.len.val := hfull
    omega
  simp only [hfull, ↓reduceIte]
  have hh := view.head
  obtain ⟨at_, hat, hatv⟩ := slot_spec q hh q.len hl
  obtain ⟨n, hn, hnv⟩ := texts_spec e
  have hs : q.entries.val.length = SENT.val := q.entries.property
  have hcount : q.text.val ≤ q.len.val := by
    rw [view.texts, ← ringEntries_length q view.len]
    exact List.length_filter_le _ _
  obtain ⟨t1, ht1, ht1v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := q.text) (y := n) (by
      have : n.val ≤ 1 := by rw [hnv]; split <;> omega
      have := SENT.hBounds
      scalar_tac))
  obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec
    (Array.update_spec q.entries at_ e (by
      have : at_.val < SENT.val := by rw [hatv]; exact Nat.mod_lt _ (by omega)
      scalar_tac))
  obtain ⟨l, hl', hlv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  have hlv' : l.val = q.len.val + 1 := by simpa using hlv
  simp only [hat, hn, ht1, ha, hl', bind_ok]
  refine ⟨true, _, rfl, ⟨fun _ => hl, fun _ => rfl⟩, fun _ => ?_, fun h => by cases h⟩
  have hring : ringEntries ({ q with entries := a, len := l, text := t1 } : send.SentRing SENT) =
      ringEntries q ++ [e] := by
    rw [hav]; exact ringEntries_push q hh hl e at_ hatv l hlv' t1
  refine
    { head := hh
      len := by show l.val ≤ SENT.val; omega
      entries := ?_
      texts := ?_
      stamps := ?_
      keyed := view.keyed }
  · rw [hring]
    exact List.rel_append view.entries (List.Forall₂.cons hrel List.Forall₂.nil)
  · rw [hring, List.filter_append, List.length_append, ← view.texts]
    show t1.val = _
    rw [ht1v, hnv]
    by_cases h0 : 0 < e.len.val <;> simp [h0]
  · intro h
    rw [hring, view.stamps h]
    constructor
    · rintro ⟨x, hx, rest⟩
      exact ⟨x, List.mem_append_left _ hx, rest⟩
    · rintro ⟨x, hx, v, sent, hxs, hh'⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨x, hx, v, sent, hxs, hh'⟩
      · simp at hx
        rw [hx, hts] at hxs
        cases hxs

#print axioms texts_spec
#print axioms ringEntries_push
#print axioms sent_clear_spec
#print axioms sent_push_back_spec

end TcpEngineRefines
