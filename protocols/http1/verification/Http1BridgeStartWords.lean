import Http1BridgeStartLineRef
import Http1Reference.Server

import Http1Reference.Server.Theorems
/-! # Bridge: the request-line's words and the length of its target

`start::request_line` says whether the line reads as three words
(`words`) and where the target word runs, for the length check of RFC 9112
3 (`targetLongB`). The words are read exactly when `parseRequestWords` reads
three words, and the target then runs from `target_start` to `target_end`
(`requestLineM_long`, `request_line_long`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specBytes)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

set_option autoImplicit false

/-! ## Runs of octets other than SP -/

theorem notSp_run (t r : Http1Spec.Bytes) (ht : t.all (· != bSP) = true) :
    (t ++ bSP :: r).takeWhile (· != bSP) = t := by
  rw [List.takeWhile_append_of_pos (fun a ha => List.all_eq_true.mp ht a ha)]
  simp

/-- A run of octets other than SP that starts with `n` of them. -/
theorem scan_resume (p : Http1Spec.Byte → Bool) (s : Http1Spec.Bytes) (n : Nat)
    (hn : n ≤ s.length) (hp : (s.take n).all p = true) :
    (s.takeWhile p).length = n + ((s.drop n).takeWhile p).length := by
  conv_lhs => rw [← List.take_append_drop n s]
  rw [List.takeWhile_append_of_pos (fun a ha => List.all_eq_true.mp hp a ha)]
  simp only [List.length_append, List.length_take]
  omega

/-- The target reader reads no SP: it stops at SP (`requestTargetM_stop`). -/
theorem requestTargetM_no_sp {s : Http1Spec.Bytes} {c o : Bool} {T : TgtM}
    (h : requestTargetM s c o = some T) : (s.take T.stop).all (· != bSP) = true := by
  rw [List.all_eq_true]
  intro x hx
  rw [bne_iff_ne]
  intro e
  subst e
  obtain ⟨a, v, he⟩ := List.mem_iff_append.mp hx
  have hs : s = a ++ bSP :: (v ++ s.drop T.stop) := by
    calc s = s.take T.stop ++ s.drop T.stop := (List.take_append_drop _ _).symm
      _ = a ++ bSP :: (v ++ s.drop T.stop) := by
        rw [he]
        simp only [List.append_assoc, List.cons_append]
  rw [hs, requestTargetM_stop a (v ++ s.drop T.stop) bSP stop_sp c o] at h
  have hl := requestTargetM_le a c o T h
  have ht := congrArg List.length he
  have hle := requestTargetM_le s c o T (by rw [hs, requestTargetM_stop _ _ _ stop_sp]; exact h)
  simp only [List.length_take, List.length_append, List.length_cons] at ht
  omega

theorem wordsFrom_resume (s : Http1Spec.Bytes) (noCr : Bool) (me n : Nat)
    (hn : n ≤ (s.drop (me + 1)).length)
    (hp : ((s.drop (me + 1)).take n).all (· != bSP) = true) :
    wordsFrom s noCr me (me + 1 + n) = wordsFrom s noCr me (me + 1) := by
  have he := scan_resume (· != bSP) (s.drop (me + 1)) n hn hp
  rw [List.drop_drop] at he
  unfold wordsFrom
  have hend : me + 1 + n + ((s.drop (me + 1 + n)).takeWhile (· != bSP)).length =
      me + 1 + ((s.drop (me + 1)).takeWhile (· != bSP)).length := by omega
  simp only [hend]

theorem tailVersion_some {s : Http1Spec.Bytes} {v : Http1Spec.Version}
    (h : tailVersion s = some v) : v.Valid ∧ s = bSP :: v.render := by
  cases s with
  | nil => cases h
  | cons x r =>
    by_cases hx : x = bSP
    · subst hx
      have hp : parseVersion r = some v := by simpa [tailVersion] using h
      obtain ⟨hv, hr⟩ := (parseVersion_iff _ _).mp hp
      exact ⟨hv, by rw [hr]⟩
    · have hx' : (x == bSP) = false := by simpa using hx
      simp [tailVersion, hx'] at h

/-! ## The words of a line -/

/-- When no valid line is read and the method ends at SP, the words are read
from the target's start to the next SP. -/
theorem requestLineM_wordsBranch {s : Http1Spec.Bytes} {noCr : Bool}
    (hv : (requestLineM s noCr).valid = false) (hw : (requestLineM s noCr).words = true) :
    (s.takeWhile isTchar).length ≠ 0 ∧ s[(s.takeWhile isTchar).length]? = some bSP ∧
      requestLineM s noCr = wordsFrom s noCr (s.takeWhile isTchar).length
        ((s.takeWhile isTchar).length + 1) := by
  revert hv hw
  unfold requestLineM
  simp only
  by_cases hc : (s.takeWhile isTchar).length = 0 ∨
      s[(s.takeWhile isTchar).length]? ≠ some bSP
  · rw [ite_eq_left hc]
    intro _ hw
    cases hw
  rw [ite_eq_right hc]
  have hc' := hc
  simp only [not_or, ne_eq, Decidable.not_not] at hc'
  cases hT : requestTargetM (s.drop ((s.takeWhile isTchar).length + 1))
      (s.take (s.takeWhile isTchar).length == str "CONNECT")
      (s.take (s.takeWhile isTchar).length == str "OPTIONS") with
  | none =>
    intro _ _
    exact ⟨hc'.1, hc'.2, rfl⟩
  | some T =>
    simp only
    cases htv : tailVersion (s.drop ((s.takeWhile isTchar).length + 1 + T.stop)) with
    | some v =>
      intro hv
      cases hv
    | none =>
      intro _ _
      refine ⟨hc'.1, hc'.2, ?_⟩
      have hle := requestTargetM_le _ _ _ _ hT
      exact wordsFrom_resume s noCr _ T.stop hle (requestTargetM_no_sp hT)

/-- A line whose method ends at SP: the method, SP, and what follows. -/
theorem split_method {s : Http1Spec.Bytes} {me : Nat} (hat : s[me]? = some bSP) :
    s = s.take me ++ bSP :: s.drop (me + 1) := by
  have h1 : (s.drop me)[0]? = some bSP := by simpa using hat
  have e1 : s.drop me = bSP :: s.drop (me + 1) := by
    cases hd : s.drop me with
    | nil =>
      rw [hd] at h1
      cases h1
    | cons z q =>
      rw [hd] at h1
      have hz : z = bSP := by simpa using h1
      have hq : s.drop (me + 1) = q := by
        have h2 := congrArg (List.drop 1) hd
        simpa using h2
      rw [hz, hq]
  rw [← e1, List.take_append_drop]

/-- The words read from the target's start: SP and an HTTP-version after a
non-empty run of octets other than SP, and no CR in the line. -/
theorem wordsFrom_words {s : Http1Spec.Bytes} {noCr : Bool} {me : Nat}
    (h : (wordsFrom s noCr me (me + 1)).words = true) :
    noCr = true ∧ ((s.drop (me + 1)).takeWhile (· != bSP)) ≠ [] ∧
      ∃ v, tailVersion (s.drop (me + 1 + ((s.drop (me + 1)).takeWhile (· != bSP)).length)) =
        some v := by
  unfold wordsFrom at h
  simp only at h
  by_cases he : me + 1 + ((s.drop (me + 1)).takeWhile (· != bSP)).length = me + 1
  · rw [ite_eq_left he] at h
    cases h
  rw [ite_eq_right he] at h
  cases hv : tailVersion (s.drop (me + 1 + ((s.drop (me + 1)).takeWhile (· != bSP)).length)) with
  | none =>
    rw [hv] at h
    cases h
  | some v =>
    rw [hv] at h
    refine ⟨h, ?_, v, rfl⟩
    intro e
    rw [e] at he
    exact he rfl

/-- The words are read only where `parseRequestWords` reads three words. -/
theorem words_parse {s : Http1Spec.Bytes} {noCr : Bool} (hcr : noCr = true ↔ bCR ∉ s)
    (h : (requestLineM s noCr).words = true) : ∃ q, parseRequestWords s = some q := by
  cases hval : (requestLineM s noCr).valid with
  | true =>
    obtain ⟨rl, hrl⟩ := parse_of_requestLineM hval
    obtain ⟨t, ht, -⟩ := words_of_parse hrl
    exact ⟨_, ht⟩
  | false =>
    obtain ⟨hne, hat, hw⟩ := requestLineM_wordsBranch hval h
    rw [hw] at h
    obtain ⟨hn, htne, v, hv⟩ := wordsFrom_words h
    obtain ⟨hvv, hvr⟩ := tailVersion_some hv
    have hcs := hcr.mp hn
    generalize hme : (s.takeWhile isTchar).length = me at hne hat hv hvr htne
    have hm : s.take me = s.takeWhile isTchar := by
      rw [← hme, take_takeWhile]
    have hlt : me < s.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hat
      cases hat
    refine ⟨(s.take me, (s.drop (me + 1)).takeWhile (· != bSP), v), ?_⟩
    rw [parseRequestWords_iff]
    refine ⟨(token_iff _).mpr ⟨?_, ?_⟩, htne, hvv, List.all_takeWhile, ?_, ?_⟩
    · intro e
      have := congrArg List.length e
      simp only [List.length_take, List.length_nil] at this
      omega
    · rw [hm]
      exact List.all_takeWhile
    · intro hm'
      exact hcs (List.mem_of_mem_drop ((List.takeWhile_sublist _).subset hm'))
    · have hW := List.takeWhile_append_dropWhile (p := (· != bSP)) (l := s.drop (me + 1))
      have hd : (s.drop (me + 1)).dropWhile (· != bSP) = bSP :: v.render := by
        rw [Http1Bridge.dropWhile_eq_drop, List.drop_drop]
        exact hvr
      conv_lhs => rw [split_method hat, ← hW, hd]
      simp

/-- On a line `parseRequestWords` reads, the words are read and the target
runs over the target word. -/
theorem parse_words {s : Http1Spec.Bytes} {noCr : Bool} (hcr : noCr = true ↔ bCR ∉ s)
    {m t : Http1Spec.Bytes} {v : Http1Spec.Version} (hw : parseRequestWords s = some (m, t, v)) :
    (requestLineM s noCr).words = true ∧
      (requestLineM s noCr).targetEnd - (requestLineM s noCr).targetStart = t.length := by
  obtain ⟨hm, htne, hvv, htsp, htcr, hs⟩ := (parseRequestWords_iff _ _ _ _).mp hw
  obtain ⟨hmne, hmall⟩ := (token_iff _).mp hm
  have hs' : s = m ++ bSP :: (t ++ bSP :: v.render) := by
    rw [hs]
    simp
  have hnc : noCr = true := by
    apply hcr.mpr
    rw [hs']
    simp only [List.mem_append, List.mem_cons, not_or]
    refine ⟨fun hc => ?_, by decide, htcr, by decide, version_no_cr hvv⟩
    have := List.all_eq_true.mp hmall _ hc
    revert this
    decide
  have hme : (s.takeWhile isTchar).length = m.length := by
    rw [hs', takeWhile_tchar hmall]
  have hat : s[m.length]? = some bSP := by
    rw [hs']
    simp
  have hne : m.length ≠ 0 := by
    intro e
    exact hmne (List.eq_nil_of_length_eq_zero e)
  have hdrop : s.drop (m.length + 1) = t ++ bSP :: v.render := by
    rw [hs']
    simp
  -- the words from the target's start
  have hrun : (s.drop (m.length + 1)).takeWhile (· != bSP) = t := by
    rw [hdrop, notSp_run t _ htsp]
  have hwf : wordsFrom s noCr m.length (m.length + 1) =
      badLine m.length (m.length + 1) (m.length + 1 + t.length) noCr v := by
    unfold wordsFrom
    simp only [hrun]
    have hne' : ¬ (m.length + 1 + t.length = m.length + 1) := by
      intro e
      exact htne (List.eq_nil_of_length_eq_zero (by omega))
    rw [ite_eq_right hne']
    have hd : s.drop (m.length + 1 + t.length) = bSP :: v.render := by
      rw [← List.drop_drop, hdrop, List.drop_left]
    rw [hd]
    have hp : tailVersion (bSP :: v.render) = some v := (parseVersion_iff _ _).mpr ⟨hvv, rfl⟩
    rw [hp]
  unfold requestLineM
  simp only [hme]
  rw [ite_eq_right (by simp [hne, hat])]
  cases hT : requestTargetM (s.drop (m.length + 1)) (s.take m.length == str "CONNECT")
      (s.take m.length == str "OPTIONS") with
  | none =>
    simp only
    rw [hwf]
    simp only [badLine, hnc, true_and]
    omega
  | some T =>
    simp only
    have hle := requestTargetM_le _ _ _ _ hT
    have hsp := requestTargetM_no_sp hT
    rw [hdrop] at hle hsp
    -- the target the reader reads is within the target word
    have hTt : T.stop ≤ t.length := by
      by_contra hc
      have hget : ((t ++ bSP :: v.render).take T.stop)[t.length]? = some bSP := by
        rw [List.getElem?_take_of_lt (by omega)]
        simp
      have hmem := List.mem_of_getElem? hget
      have := List.all_eq_true.mp hsp _ hmem
      simp at this
    cases htv : tailVersion (s.drop (m.length + 1 + T.stop)) with
    | none =>
      simp only
      have hres := wordsFrom_resume s noCr m.length T.stop (by rw [hdrop]; exact hle)
        (by rw [hdrop]; exact hsp)
      rw [hres, hwf]
      simp only [badLine, hnc, true_and]
      omega
    | some v' =>
      simp only [true_and]
      -- SP follows the target the reader reads, so it reads the whole word
      by_contra hc
      have hlt : T.stop < t.length := by omega
      have hd : s.drop (m.length + 1 + T.stop) = t.drop T.stop ++ bSP :: v.render := by
        rw [← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega)]
      obtain ⟨-, hsv⟩ := tailVersion_some htv
      rw [hd] at hsv
      cases htd : t.drop T.stop with
      | nil =>
        have := congrArg List.length htd
        simp only [List.length_drop, List.length_nil] at this
        omega
      | cons z q =>
        rw [htd] at hsv
        have hz : z = bSP := (List.cons.inj hsv).1
        have hzm : z ∈ t := List.mem_of_mem_drop (by rw [htd]; exact List.mem_cons_self)
        have := List.all_eq_true.mp htsp z hzm
        rw [hz] at this
        simp at this

/-- The words are read exactly when `parseRequestWords` reads three words,
and the target then runs over the target word: the length check of RFC 9112
3 on the reader's positions is `targetLongB`. -/
theorem requestLineM_long (s : Http1Spec.Bytes) (noCr : Bool) (hcr : noCr = true ↔ bCR ∉ s)
    (max : Nat) :
    ((requestLineM s noCr).words &&
      decide ((requestLineM s noCr).targetEnd - (requestLineM s noCr).targetStart > max)) =
        targetLongB max s := by
  unfold targetLongB
  cases hw : parseRequestWords s with
  | none =>
    cases hwd : (requestLineM s noCr).words with
    | false => rfl
    | true =>
      obtain ⟨q, hq⟩ := words_parse hcr hwd
      rw [hw] at hq
      cases hq
  | some q =>
    obtain ⟨m, t, v⟩ := q
    obtain ⟨h1, h2⟩ := parse_words hcr hw
    rw [h1, h2]
    rfl

/-- `usize::wrapping_sub` of two positions in order. -/
theorem usize_wsub_val (a b : Usize) (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have : a.val < UScalar.size .Usize := UScalar.hSize a
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by
    omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- On the translation: `start::request_line`'s words and target positions
give `targetLongB`, the length check of RFC 9112 3, when `no_cr` says
whether the line holds no CR. -/
theorem request_line_long (line : Slice U8) (no_cr : Bool)
    (hcr : no_cr = true ↔ bCR ∉ specBytes line.val) (max : Nat)
    (r : http1.start.RequestLine) (hr : http1.start.request_line line no_cr = ok r) :
    (r.words && decide ((core.num.Usize.wrapping_sub r.target_end r.target_start).val > max)) =
      targetLongB max (specBytes line.val) := by
  obtain ⟨r', hr', he⟩ := request_line_spec line no_cr
  rw [hr] at hr'
  simp only [Result.ok.injEq] at hr'
  subst hr'
  have hwords : r.words = (requestLineM (specBytes line.val) no_cr).words := by
    rw [← he]
    rfl
  have hte : r.target_end.val = (requestLineM (specBytes line.val) no_cr).targetEnd := by
    rw [← he]
    rfl
  have hts : r.target_start.val = (requestLineM (specBytes line.val) no_cr).targetStart := by
    rw [← he]
    rfl
  rw [← requestLineM_long _ no_cr hcr max, ← hwords]
  cases hw : r.words with
  | false => rfl
  | true =>
    rw [hwords] at hw
    obtain ⟨⟨m, t, v⟩, hq⟩ := words_parse hcr hw
    obtain ⟨-, hlen⟩ := parse_words hcr hq
    obtain ⟨-, htne, -⟩ := (parseRequestWords_iff _ _ _ _).mp hq
    have hpos : 0 < t.length := List.length_pos_iff.mpr htne
    rw [usize_wsub_val _ _ (by omega), hte, hts]

#print axioms requestTargetM_no_sp
#print axioms requestLineM_wordsBranch
#print axioms words_parse
#print axioms parse_words
#print axioms requestLineM_long
#print axioms request_line_long

end Http1Bridge
