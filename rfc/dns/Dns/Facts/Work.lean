import Dns.Facts.ProtoSpec
import Dns.Spec.Work

section

namespace Dns.Work
/-- Every recursive visit consumes at least one new in-line byte, even
when the name is malformed or too long. No successful-decode premise. -/
theorem nameVisits_bound (msg : Bytes) (limit pos : Nat) :
    nameVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction nameVisits msg limit pos <;> omega

/-- Arbitrarily deep chains of prior pointers still require at most one
probe for this name field. This includes unknown and truncated pointers. -/
theorem pointerProbes_bound (msg : Bytes) (limit pos : Nat) :
    pointerProbes msg limit pos ≤ 1 := by
  fun_induction pointerProbes msg limit pos <;> omega

theorem name_length_le_wireLength (name : Name) : name.length ≤ name.wireLength := by
  induction name with
  | nil => simp [Name.wireLength]
  | cons label rest ih =>
    simp only [List.length_cons, Name.wireLength, List.foldr_cons] at *
    omega

/-- The coefficient comes from RFC 1035's existing expanded-name limit,
not a new limit on accepted pointer depth or configuration. -/
theorem suffixWork_bound (ls : List (Nat × Label)) (tail : Name)
    (h : Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255) :
    suffixWork ls tail ≤ 256 * ls.length := by
  have hl := name_length_le_wireLength (ls.map Prod.snd ++ tail)
  have lengths : ls.length + tail.length ≤ 255 := by
    simp only [List.length_append, List.length_map] at hl
    omega
  suffices ∀ ls : List (Nat × Label), ls.length + tail.length ≤ 255 →
      suffixWork ls tail ≤ 256 * ls.length from this ls lengths
  intro ls
  induction ls with
  | nil => intro _; simp [suffixWork]
  | cons entry rest ih =>
    intro h
    have restBound := ih (by simp only [List.length_cons] at h; omega)
    simp only [suffixWork, List.length_cons, Nat.mul_add, Nat.mul_one]
    have width : rest.length + tail.length + 1 ≤ 256 := by
      simp only [List.length_cons] at h
      omega
    omega

/-- Each stored literal occurrence paid for a distinct input tag. -/
theorem readLabels_entries {msg : Bytes} {tbl : Table} {limit pos : Nat}
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) :
    ls.length + 1 ≤ e - pos := by
  fun_induction readLabels msg tbl limit pos generalizing ls tpos tail e
  all_goals first | (cases h; done) | skip
  · cases h; simp
  · rename_i p hp b hb0 hb64 hfit rest tpos' tail' e' hr ih
    cases h
    have hh := ih hr
    have hh' : rest.length + 1 ≤ e' - (p + 1 + octet msg p) := hh
    simp only [List.length_cons]
    omega
  · cases h; simp

/-- Materializing every suffix of one successfully decoded name is bounded
by its consumed bytes. Cached pointer depth is absent from the bound. -/
theorem decoded_suffix_work {msg : Bytes} {tbl : Table} {limit pos : Nat}
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e))
    (hn : Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255) :
    suffixWork ls tail ≤ 256 * (e - pos) :=
  Nat.le_trans (suffixWork_bound ls tail hn)
    (Nat.mul_le_mul_left 256 (by have := readLabels_entries h; omega))

/-- Successful reads consume new wire bytes monotonically. -/
theorem readLabels_progress {msg : Bytes} {tbl : Table} {limit pos : Nat}
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) :
    pos < e ∧ e ≤ limit ∧ nameVisits msg limit pos ≤ e - pos := by
  fun_induction readLabels msg tbl limit pos generalizing ls tpos tail e
  all_goals first | (cases h; done) | skip
  · rename_i p hp b hb
    cases h
    rw [nameVisits, dite_eq_left hp, ite_eq_left hb]
    omega
  · rename_i p hp b hb0 hb64 hfit ls' tpos' tail' e' hr ih
    cases h
    obtain ⟨hstart, he, hc⟩ := ih hr
    have hstart' : p + 1 + octet msg p < e' := hstart
    have hc' : nameVisits msg limit (p + 1 + octet msg p) ≤
        e' - (p + 1 + octet msg p) := hc
    rw [nameVisits, dite_eq_left hp, ite_eq_right hb0, ite_eq_left hb64, ite_eq_left hfit]
    omega
  · rename_i p hp b hb0 hb64 hb192 hfit name hlook
    cases h
    rw [nameVisits, dite_eq_left hp, ite_eq_right hb0, ite_eq_right hb64]
    omega

theorem readLabels_tail {msg : Bytes} {tbl : Table} (ht : CacheBounded tbl) {limit pos : Nat}
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) : tail.length ≤ 255 := by
  fun_induction readLabels msg tbl limit pos generalizing ls tpos tail e
  all_goals first | (cases h; done) | skip
  · cases h; simp
  · rename_i p hp b hb0 hb64 hfit rest tpos' tail' e' hr ih
    cases h
    exact ih hr
  · rename_i p hp b hb0 hb64 hb192 hfit name hlook
    cases h
    exact ht _ _ hlook

/-- Linear in the available wire region, for malformed names as well as
valid ones. The constant uses only the RFC expanded-name limit. -/
theorem nameWork_bound (msg : Bytes) (tbl : Table) (ht : CacheBounded tbl) (limit pos : Nat) :
    nameWork msg tbl limit pos ≤ 260 * (limit - pos + 1) := by
  have visits := nameVisits_bound msg limit pos
  have probes := pointerProbes_bound msg limit pos
  unfold nameWork
  split
  · omega
  · rename_i ls tpos tail e hr
    have progress := readLabels_progress hr
    have entries := readLabels_entries hr
    have cached := readLabels_tail ht hr
    split
    · have construction : ls.length + tail.length + 1 + 0 ≤ limit - pos + 256 := by omega
      change nameVisits msg limit pos + pointerProbes msg limit pos +
        (ls.length + tail.length + 1 + 0) ≤ 260 * (limit - pos + 1)
      omega
    · rename_i valid
      have hvalid : Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255 := by omega
      have suffix := decoded_suffix_work hr hvalid
      have suffix' : suffixWork ls tail ≤ 256 * (limit - pos) :=
        Nat.le_trans suffix (Nat.mul_le_mul_left 256 (by omega))
      have construction : ls.length + tail.length + 1 + suffixWork ls tail ≤
          257 * (limit - pos) + 256 := by omega
      change nameVisits msg limit pos + pointerProbes msg limit pos +
        (ls.length + tail.length + 1 + suffixWork ls tail) ≤ 260 * (limit - pos + 1)
      omega

/-- A terminated in-line scan pays only for its own consumed region,
including cached suffix construction. This is the amortization needed
when many adjacent names share a message. -/
theorem nameWork_consumed {msg : Bytes} {tbl : Table} (ht : CacheBounded tbl)
    {limit pos : Nat} {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (hr : readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) :
    nameWork msg tbl limit pos ≤ 520 * (e - pos) := by
  have progress := readLabels_progress hr
  have probes := pointerProbes_bound msg limit pos
  have entries := readLabels_entries hr
  have cached := readLabels_tail ht hr
  rw [nameWork, hr]
  simp only
  split
  · change nameVisits msg limit pos + pointerProbes msg limit pos +
      (ls.length + tail.length + 1 + 0) ≤ 520 * (e - pos)
    omega
  · rename_i valid
    have hvalid : Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255 := by omega
    have suffix := decoded_suffix_work hr hvalid
    change nameVisits msg limit pos + pointerProbes msg limit pos +
      (ls.length + tail.length + 1 + suffixWork ls tail) ≤ 520 * (e - pos)
    omega

theorem decodeName_progress {msg : Bytes} {tbl : Table} {limit pos : Nat}
    {n : Name} {e : Nat} {out : Table}
    (h : decodeName msg tbl limit pos = .ok (n, e, out)) : pos < e ∧ e ≤ limit := by
  simp only [decodeName, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hr
    obtain ⟨ls, tpos, tail, endPos⟩ := result
    split at h
    · cases h
    · cases h
      exact (readLabels_progress hr).imp_right And.left

theorem decodeQuestion_progress {msg : Bytes} {tbl : Table} {pos : Nat}
    {q : Question} {e : Nat} {out : Table}
    (h : decodeQuestion msg tbl pos = .ok (q, e, out)) : pos < e ∧ e ≤ msg.length := by
  simp only [decodeQuestion, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hr
    obtain ⟨name, endPos, table⟩ := result
    have hp := decodeName_progress hr
    simp only at h
    split at h
    · cases h
    · cases h
      omega

theorem decodeRecord_progress {msg : Bytes} {opq : Bool} {tbl : Table} {pos : Nat}
    {r : AdditionalRecord} {e : Nat} {out : Table}
    (h : decodeRecord msg opq tbl pos = .ok (r, e, out)) : pos < e ∧ e ≤ msg.length := by
  simp only [decodeRecord, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hr
    obtain ⟨name, endPos, table⟩ := result
    have hp := decodeName_progress hr
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; omega
        · split at h
          · cases h
          · cases h; omega

/-- The bound is on bytes available, not the untrusted section count.
The generic premise is instantiated below with the real field decoders. -/
theorem sectionTurns_bound {α : Type}
    (step : Table → Nat → Except DecodeError (α × Nat × Table)) (limit : Nat)
    (progress : ∀ tbl pos a e out, step tbl pos = .ok (a, e, out) → pos < e ∧ e ≤ limit) :
    ∀ k tbl pos, sectionTurns step k tbl pos ≤ limit - pos + 1
  | 0, _, _ => Nat.zero_le _
  | k + 1, tbl, pos => by
    rw [sectionTurns]
    split
    · omega
    · rename_i a e out hr
      have hp := progress tbl pos a e out hr
      have ih := sectionTurns_bound step limit progress k out e
      omega

theorem questionTurns_bound (msg : Bytes) (k : Nat) (tbl : Table) (pos : Nat) :
    sectionTurns (decodeQuestion msg) k tbl pos ≤ msg.length - pos + 1 :=
  sectionTurns_bound _ _ (fun _ _ _ _ _ => decodeQuestion_progress) _ _ _

theorem recordTurns_bound (msg : Bytes) (opq : Bool) (k : Nat) (tbl : Table) (pos : Nat) :
    sectionTurns (fun t p => decodeRecord msg opq t p) k tbl pos ≤ msg.length - pos + 1 :=
  sectionTurns_bound _ _ (fun _ _ _ _ _ => decodeRecord_progress) _ _ _

theorem stringVisits_bound (msg : Bytes) (limit pos : Nat) :
    stringVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction stringVisits msg limit pos <;> omega

theorem optionVisits_bound (msg : Bytes) (limit pos : Nat) :
    optionVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction optionVisits msg limit pos <;> omega

theorem bitmapVisits_bound (msg : Bytes) (limit pos : Nat) :
    bitmapVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction bitmapVisits msg limit pos <;> omega

theorem paramVisits_bound (msg : Bytes) (limit pos : Nat) :
    paramVisits msg limit pos ≤ limit - pos + 1 := by
  fun_induction paramVisits msg limit pos <;> omega

/-- Any octets, any declared section counts, either decompression profile.
No valid-input or successful-parse hypothesis hides malformed traffic. -/
theorem messageTurns_bound (opq : Bool) (msg : Bytes) :
    messageTurns opq msg ≤ 4 * (msg.length + 1) + 1 := by
  have hq : sectionTurns (decodeQuestion msg) (be16 msg 4) [] 12 ≤ msg.length + 1 :=
    Nat.le_trans (questionTurns_bound msg (be16 msg 4) [] 12)
      (Nat.add_le_add_right (Nat.sub_le _ _) _)
  have hr : ∀ k tbl pos, sectionTurns (fun t p => decodeRecord msg opq t p) k tbl pos ≤
      msg.length + 1 := fun k tbl pos => Nat.le_trans (recordTurns_bound msg opq k tbl pos)
        (Nat.add_le_add_right (Nat.sub_le _ _) _)
  have combine : ∀ {a b c : Nat}, a ≤ msg.length + 1 → b ≤ msg.length + 1 →
      c ≤ msg.length + 1 →
      1 + sectionTurns (decodeQuestion msg) (be16 msg 4) [] 12 + (a + (b + c)) ≤
        4 * (msg.length + 1) + 1 := by intros; omega
  unfold messageTurns
  split
  · omega
  · split
    · simpa only [Nat.add_zero] using combine (a := 0) (b := 0) (c := 0)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    · rename_i qs p tbl hqs
      have ha := hr (be16 msg 6) tbl p
      split
      · simpa only [Nat.add_zero] using combine ha (b := 0) (c := 0)
          (Nat.zero_le _) (Nat.zero_le _)
      · rename_i an p' tbl' han
        split
        · simpa only [Nat.add_zero] using combine ha (b := 0) (c := 0)
            (Nat.zero_le _) (Nat.zero_le _)
        · split
          · have hn := hr (be16 msg 8) tbl' p'
            simpa only [Nat.add_zero] using combine ha hn (c := 0) (Nat.zero_le _)
          · rename_i ns p'' tbl'' hns
            have hn := hr (be16 msg 8) tbl' p'
            split
            · simpa only [Nat.add_zero] using combine ha hn (c := 0) (Nat.zero_le _)
            · exact combine ha hn (hr (be16 msg 10) tbl'' p'')

end Dns.Work

end
