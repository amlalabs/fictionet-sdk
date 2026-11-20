import Http1Reference.SpEq
import Http1Reference.FieldSection

/-!
# All decodings of a field section agree up to runs of SP

RFC 9112 5.2: a user agent replaces each obs-fold with one or more SP. The spec
(`Unfold`, `joinFold`) lets each obs-fold become any number `k ≥ 1` of SP, so one
section can decode in several ways. The lines group the same way in every
decoding, the names are the same, and the values differ only in the length of
the runs of SP that replace an obs-fold. An obs-fold next to the start or the
end of the value leaves nothing: the field line's value is trimmed.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-! ## Runs of SP -/

theorem not_sp_of_not_wsp {y : Byte} (h : isWsp y = false) : (y == bSP) = false := by
  unfold isWsp at h
  rw [Bool.or_eq_false_iff] at h
  exact h.1

theorem squashGo_eq_nil {v : Bytes} (h : squashGo false v = []) : v = [] := by
  cases v with
  | nil => rfl
  | cons x r => by_cases hx : (x == bSP) = true <;> simp [squashGo, hx] at h

/-- After an SP, a run of SP adds nothing. -/
theorem squashGo_true_sp (r : Bytes) :
    ∀ k : Nat, squashGo true (List.replicate k bSP ++ r) = squashGo true r
  | 0 => by simp
  | k + 1 => by simp [List.replicate_succ, squashGo, squashGo_true_sp r k]

/-- A run of SP not after an SP is one SP. -/
theorem squashGo_false_sp (r : Bytes) (k : Nat) :
    squashGo false (List.replicate (k + 1) bSP ++ r) = bSP :: squashGo true r := by
  simp [List.replicate_succ, squashGo, squashGo_true_sp r k]

/-- Octets that are not empty and do not end with whitespace end with an octet
that is not whitespace. -/
theorem snoc_of_ends {T : Bytes} (hne : T ≠ []) (he : startsWs T.reverse = false) :
    ∃ A y, T = A ++ [y] ∧ isWsp y = false := by
  cases hrev : T.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
  | cons z t =>
    rw [hrev] at he
    refine ⟨t.reverse, z, ?_, he⟩
    have := congrArg List.reverse hrev
    simpa using this

/-- After octets that do not end with whitespace the squashing starts afresh. -/
theorem squashGo_append_ends {T : Bytes} (hne : T ≠ []) (he : startsWs T.reverse = false)
    (R : Bytes) : squashGo false (T ++ R) = squashGo false T ++ squashGo false R := by
  obtain ⟨A, y, rfl, hy⟩ := snoc_of_ends hne he
  have hy' := not_sp_of_not_wsp hy
  rw [List.append_assoc, List.singleton_append, squashGo_append_other y hy' R A false,
    squashGo_append_other y hy' [] A false]
  simp [squashGo]

/-- Runs of SP of any two lengths between the same octets agree. -/
theorem spEq_fold {T T' : Bytes} (hne : T ≠ []) (hne' : T' ≠ [])
    (he : startsWs T.reverse = false) (he' : startsWs T'.reverse = false) (h : SpEq T T')
    (k k' : Nat) (C : Bytes) :
    SpEq (T ++ (List.replicate (k + 1) bSP ++ C)) (T' ++ (List.replicate (k' + 1) bSP ++ C)) := by
  unfold SpEq at *
  rw [squashGo_append_ends hne he, squashGo_append_ends hne' he', squashGo_false_sp,
    squashGo_false_sp, h]

/-! ## Trimming -/

theorem replicate_sp_wsp (k : Nat) : (List.replicate k bSP).all isWsp = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.all_cons, ih]
    decide

theorem startsWs_append {u : Bytes} (hu : u ≠ []) (v : Bytes) :
    startsWs (u ++ v) = startsWs u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons _ _ => rfl

/-- What right trimming leaves does not end with whitespace. -/
theorem dropWsRight_ends (l : Bytes) : startsWs (dropWsRight l).reverse = false := by
  unfold dropWsRight
  rw [List.reverse_reverse]
  exact startsWs_dropWhile _

/-- Whitespace after octets that do not end with whitespace is exactly what
right trimming removes. -/
theorem dropWsRight_of (m w : Bytes) (hw : w.all isWsp = true)
    (he : startsWs m.reverse = false) : dropWsRight (m ++ w) = m := by
  unfold dropWsRight
  rw [List.reverse_append,
    dropWhile_append_all isWsp _ w.reverse (by rw [List.all_reverse]; exact hw),
    dropWhile_of_head isWsp _ (startsWs_head he), List.reverse_reverse]

/-- Right trimming stops at an octet that is not whitespace. -/
theorem dropWsRight_after (p : Bytes) (x : Byte) (t : Bytes) (hx : isWsp x = false) :
    dropWsRight (p ++ x :: t) = p ++ x :: dropWsRight t := by
  obtain ⟨W, hW, hWall⟩ := dropWsRight_split t
  have he := dropWsRight_ends t
  generalize dropWsRight t = D at hW he ⊢
  subst hW
  have e : p ++ x :: (D ++ W) = (p ++ x :: D) ++ W := by simp
  rw [e]
  refine dropWsRight_of _ W hWall ?_
  rw [List.reverse_append, List.reverse_cons]
  cases hD : D.reverse with
  | nil => simpa [startsWs] using hx
  | cons d ds =>
    rw [hD] at he
    exact he

/-- Whitespace before octets that do not start with whitespace is trimmed away. -/
theorem trim_ws_left (w c : Bytes) (hw : w.all isWsp = true) (hc : startsWs c = false) :
    dropWsRight (dropWsLeft (w ++ c)) = dropWsRight c := by
  obtain ⟨W, hW, hWall⟩ := dropWsRight_split c
  have := trim_of w (dropWsRight c) W hw hWall
    (Or.inr ⟨startsWs_dropWsRight hc, dropWsRight_ends c⟩)
  rw [List.append_assoc, ← hW] at this
  exact this

/-- The trimmed value after one more obs-fold. `t` follows the colon, `c` is the
continuation line without its leading whitespace. With nothing yet in the value
the run of SP is trimmed away; with nothing on the continuation line it is
trimmed away too; otherwise it stands between the two. -/
theorem trim_join (t c : Bytes) (k : Nat) (hc : startsWs c = false) :
    (dropWsRight (dropWsLeft t) = [] →
      dropWsRight (dropWsLeft (dropWsRight t ++ (List.replicate (k + 1) bSP ++ c))) =
        dropWsRight c) ∧
    (dropWsRight (dropWsLeft t) ≠ [] → c = [] →
      dropWsRight (dropWsLeft (dropWsRight t ++ (List.replicate (k + 1) bSP ++ c))) =
        dropWsRight (dropWsLeft t)) ∧
    (dropWsRight (dropWsLeft t) ≠ [] → c ≠ [] →
      dropWsRight (dropWsLeft (dropWsRight t ++ (List.replicate (k + 1) bSP ++ c))) =
        dropWsRight (dropWsLeft t) ++ (List.replicate (k + 1) bSP ++ dropWsRight c)) := by
  obtain ⟨w1, w2, ht, h1, h2⟩ := trim_split t
  have hs : startsWs (dropWsRight (dropWsLeft t)) = false :=
    startsWs_dropWsRight (startsWs_dropWhile t)
  have he := dropWsRight_ends (dropWsLeft t)
  generalize dropWsRight (dropWsLeft t) = T at ht hs he ⊢
  subst ht
  have hrep := replicate_sp_wsp (k + 1)
  have hD : T ≠ [] → dropWsRight (w1 ++ T ++ w2) = w1 ++ T := fun hT =>
    dropWsRight_of (w1 ++ T) w2 h2 (by
      rw [List.reverse_append, startsWs_append (by simpa using hT)]
      exact he)
  refine ⟨?_, ?_, ?_⟩
  · intro hT
    subst hT
    have hD0 : dropWsRight (w1 ++ [] ++ w2) = [] := by
      have := dropWsRight_of [] (w1 ++ [] ++ w2) (by simp [h1, h2]) rfl
      simpa using this
    rw [hD0, List.nil_append]
    exact trim_ws_left _ c hrep hc
  · intro hT hcn
    subst hcn
    rw [hD hT, List.append_nil]
    exact trim_of w1 T _ h1 hrep (Or.inr ⟨hs, he⟩)
  · intro hT hcn
    rw [hD hT]
    obtain ⟨W, hW, hWall⟩ := dropWsRight_split c
    have hcs := startsWs_dropWsRight hc
    have hce := dropWsRight_ends c
    generalize dropWsRight c = C at hW hcs hce ⊢
    subst hW
    have hC : C ≠ [] := by
      rintro rfl
      cases W with
      | nil => exact hcn rfl
      | cons x r =>
        have hx : isWsp x = true := List.all_eq_true.mp hWall x (List.mem_cons_self ..)
        have hx' : isWsp x = false := hc
        rw [hx'] at hx
        cases hx
    have := trim_of w1 (T ++ (List.replicate (k + 1) bSP ++ C)) W h1 hWall (Or.inr ⟨by
      rw [startsWs_append hT]
      exact hs, by
      rw [List.reverse_append, List.reverse_append, List.append_assoc,
        startsWs_append (by simpa using hC)]
      exact hce⟩)
    simp only [List.append_assoc] at this ⊢
    exact this

/-- One more obs-fold keeps the agreement of the trimmed values, whatever the
two numbers of SP. -/
theorem trim_join_spEq (t t' c : Bytes) (k k' : Nat) (hc : startsWs c = false)
    (h : SpEq (dropWsRight (dropWsLeft t)) (dropWsRight (dropWsLeft t'))) :
    SpEq (dropWsRight (dropWsLeft (dropWsRight t ++ (List.replicate (k + 1) bSP ++ c))))
      (dropWsRight (dropWsLeft (dropWsRight t' ++ (List.replicate (k' + 1) bSP ++ c)))) := by
  obtain ⟨a1, a2, a3⟩ := trim_join t c k hc
  obtain ⟨b1, b2, b3⟩ := trim_join t' c k' hc
  by_cases hT : dropWsRight (dropWsLeft t) = []
  · have hT' : dropWsRight (dropWsLeft t') = [] := by
      unfold SpEq at h
      rw [hT] at h
      exact squashGo_eq_nil h.symm
    rw [a1 hT, b1 hT']
    exact SpEq.refl _
  · have hT' : dropWsRight (dropWsLeft t') ≠ [] := by
      intro e
      unfold SpEq at h
      rw [e] at h
      exact hT (squashGo_eq_nil h)
    by_cases hcn : c = []
    · rw [a2 hT hcn, b2 hT' hcn]
      exact h
    · rw [a3 hT hcn, b3 hT' hcn]
      exact spEq_fold hT hT' (dropWsRight_ends _) (dropWsRight_ends _) h k k' _

/-! ## Runs of SP of different lengths -/

/-- Octets that differ only in the length of runs of SP squash the same. -/
theorem _root_.Http1Spec.Ref.SpRun.squash {a b : Bytes} (h : SpRun a b) :
    ∀ s, squashGo s a = squashGo s b := by
  induction h with
  | nil => intro _; rfl
  | cons x _ ih => intro s; simp only [squashGo, ih]
  | run k k' _ ih =>
    intro s
    simp only [List.replicate_succ, List.cons_append, squashGo, beq_self_eq_true, ite_true,
      squashGo_true_sp, ih]

theorem _root_.Http1Spec.Ref.SpRun.spEq {a b : Bytes} (h : SpRun a b) : SpEq a b :=
  h.squash false

theorem _root_.Http1Spec.Ref.SpRun.dropWsLeft {a b : Bytes} (h : SpRun a b) :
    SpRun (Http1Spec.dropWsLeft a) (Http1Spec.dropWsLeft b) := by
  unfold Http1Spec.dropWsLeft
  induction h with
  | nil => exact .nil
  | @cons x a b h ih =>
    by_cases hx : isWsp x = true
    · simp only [List.dropWhile_cons, hx, ite_true]
      exact ih
    · simp only [List.dropWhile_cons, hx, Bool.false_eq_true, ite_false]
      exact .cons x h
  | run k k' _ ih =>
    rw [dropWhile_append_all isWsp _ _ (replicate_sp_wsp _),
      dropWhile_append_all isWsp _ _ (replicate_sp_wsp _)]
    exact ih

theorem _root_.Http1Spec.Ref.SpRun.reverse {a b : Bytes} (h : SpRun a b) :
    SpRun a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact ih.append (.cons x .nil)
  | run k k' _ ih =>
    rw [List.reverse_append, List.reverse_append, List.reverse_replicate, List.reverse_replicate]
    exact ih.append (by simpa using SpRun.run k k' SpRun.nil)

theorem _root_.Http1Spec.Ref.SpRun.dropWsRight {a b : Bytes} (h : SpRun a b) :
    SpRun (Http1Spec.dropWsRight a) (Http1Spec.dropWsRight b) := by
  unfold Http1Spec.dropWsRight
  exact (SpRun.dropWsLeft h.reverse).reverse

/-- The value after one more obs-fold, when the value so far is only
whitespace: what follows the fold, trimmed. -/
theorem trim_join_empty (t R : Bytes) (hT : dropWsRight (dropWsLeft t) = []) :
    dropWsRight (dropWsLeft (dropWsRight t ++ R)) = dropWsRight (dropWsLeft R) := by
  obtain ⟨w1, w2, ht, h1, h2⟩ := trim_split t
  rw [hT] at ht
  have h0 : dropWsRight t = [] := by
    rw [ht]
    have := dropWsRight_of [] (w1 ++ [] ++ w2) (by simp [h1, h2]) rfl
    simpa using this
  rw [h0, List.nil_append]

/-- The value after one more obs-fold, when the value so far is not only
whitespace: the value so far, then what follows the fold with its closing
whitespace trimmed. -/
theorem trim_join_kept (t R : Bytes) (hT : dropWsRight (dropWsLeft t) ≠ []) :
    dropWsRight (dropWsLeft (dropWsRight t ++ R)) =
      dropWsRight (dropWsLeft t) ++ dropWsRight R := by
  obtain ⟨w1, w2, ht, h1, h2⟩ := trim_split t
  have hs : startsWs (dropWsRight (dropWsLeft t)) = false :=
    startsWs_dropWsRight (startsWs_dropWhile t)
  have he := dropWsRight_ends (dropWsLeft t)
  generalize dropWsRight (dropWsLeft t) = T at ht hs he hT ⊢
  subst ht
  have hD : dropWsRight (w1 ++ T ++ w2) = w1 ++ T :=
    dropWsRight_of (w1 ++ T) w2 h2 (by
      rw [List.reverse_append, startsWs_append (by simpa using hT)]
      exact he)
  rw [hD, List.append_assoc]
  unfold dropWsLeft
  rw [dropWhile_append_all isWsp _ w1 h1,
    dropWhile_of_head isWsp _ (startsWs_head (by rw [startsWs_append hT]; exact hs))]
  obtain ⟨A, y, rfl, hy⟩ := snoc_of_ends hT he
  rw [List.append_assoc, List.singleton_append, dropWsRight_after A y R hy]
  simp

/-- One more obs-fold keeps the agreement of the trimmed values, whatever the
two numbers of SP, when what follows the two folds differs only in the length
of runs of SP. -/
theorem trim_join_spRun (t t' : Bytes) (k k' : Nat) {J J' : Bytes} (hJ : SpRun J J')
    (h : SpEq (dropWsRight (dropWsLeft t)) (dropWsRight (dropWsLeft t'))) :
    SpEq (dropWsRight (dropWsLeft (dropWsRight t ++ (List.replicate (k + 1) bSP ++ J))))
      (dropWsRight (dropWsLeft (dropWsRight t' ++ (List.replicate (k' + 1) bSP ++ J')))) := by
  have hR : SpRun (List.replicate (k + 1) bSP ++ J) (List.replicate (k' + 1) bSP ++ J') :=
    SpRun.run k k' hJ
  by_cases hT : dropWsRight (dropWsLeft t) = []
  · have hT' : dropWsRight (dropWsLeft t') = [] := by
      unfold SpEq at h
      rw [hT] at h
      exact squashGo_eq_nil h.symm
    rw [trim_join_empty t _ hT, trim_join_empty t' _ hT']
    exact hR.dropWsLeft.dropWsRight.spEq
  · have hT' : dropWsRight (dropWsLeft t') ≠ [] := by
      intro e
      unfold SpEq at h
      rw [e] at h
      exact hT (squashGo_eq_nil h)
    rw [trim_join_kept t _ hT, trim_join_kept t' _ hT']
    unfold SpEq at h ⊢
    rw [squashGo_append_ends hT (dropWsRight_ends _), squashGo_append_ends hT' (dropWsRight_ends _),
      h, hR.dropWsRight.squash false]

/-! ## Lines -/

/-- A line that starts with a name and a colon is the name, the colon and what
follows. -/
theorem hasName_split {a : Bytes} (h : hasName a = true) :
    a = a.takeWhile isTchar ++ bColon :: afterColon a := by
  have hs := (List.takeWhile_append_dropWhile (p := isTchar) (l := a)).symm
  unfold hasName at h
  unfold afterColon
  cases hd : a.dropWhile isTchar with
  | nil =>
    rw [hd] at h
    cases h
  | cons x r =>
    rw [hd] at h
    have h' : (x == bColon && !(a.takeWhile isTchar).isEmpty) = true := h
    rw [Bool.and_eq_true] at h'
    have hx : x = bColon := eq_of_beq h'.1
    subst hx
    exact hs.trans (by rw [hd]; rfl)

/-- Right trimming a line that starts with a name and a colon trims what follows
the colon. -/
theorem afterColon_join {a : Bytes} (h : hasName a = true) (X : Bytes) :
    afterColon (dropWsRight a ++ X) = dropWsRight (afterColon a) ++ X := by
  have hs := hasName_split h
  have hn := takeWhile_all isTchar a
  generalize a.takeWhile isTchar = n at hs hn
  generalize afterColon a = t at hs ⊢
  subst hs
  rw [dropWsRight_after n bColon t (by decide)]
  have := (hasName_append n (bColon :: (dropWsRight t ++ X)) hn (by
    intro x r e
    cases e
    exact colon_not_tchar)).2.2
  simpa using this

/-- Two lines that are field lines together, with the same name and values that
agree up to the length of runs of SP. -/
def FoldRel (a b : Bytes) : Prop :=
  SameShape a b ∧
    (hasName a = true →
      SpEq (dropWsRight (dropWsLeft (afterColon a))) (dropWsRight (dropWsLeft (afterColon b))))

theorem FoldRel.refl (a : Bytes) : FoldRel a a :=
  ⟨⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => SpEq.refl _⟩

theorem foldRel_join {a b : Bytes} (h : FoldRel a b) (c : Bytes) (hc : startsWs c = false)
    (k k' : Nat) :
    FoldRel (dropWsRight a ++ List.replicate (k + 1) bSP ++ c)
      (dropWsRight b ++ List.replicate (k' + 1) bSP ++ c) := by
  refine ⟨sameShape_join h.1 c k k', fun hj => ?_⟩
  rw [(join_shape a c k).1] at hj
  have hb : hasName b = true := by
    rw [← h.1.1]
    exact hj
  rw [List.append_assoc, List.append_assoc, afterColon_join hj, afterColon_join hb]
  exact trim_join_spEq _ _ c k k' hc (h.2 hj)

/-- `foldRel_join` with different octets after the SP, that differ only in the
length of runs of SP. -/
theorem foldRel_join_spRun {a b : Bytes} (h : FoldRel a b) (k k' : Nat) {J J' : Bytes}
    (hJ : SpRun J J') :
    FoldRel (dropWsRight a ++ List.replicate (k + 1) bSP ++ J)
      (dropWsRight b ++ List.replicate (k' + 1) bSP ++ J') := by
  refine ⟨sameShape_join_values h.1 J J' k k' (hJ.all (by decide)), fun hj => ?_⟩
  rw [(join_shape a J k).1] at hj
  have hb : hasName b = true := by
    rw [← h.1.1]
    exact hj
  rw [List.append_assoc, List.append_assoc, afterColon_join hj, afterColon_join hb]
  exact trim_join_spRun _ _ k k' hJ (h.2 hj)

/-- The same continuation lines joined with different numbers of SP. -/
theorem joinFold_foldRel (conts : List Bytes) : ∀ (ks ks' : List Nat) (a b : Bytes),
    ks.length = conts.length → ks'.length = conts.length → ks.all (· ≥ 1) = true →
      ks'.all (· ≥ 1) = true → FoldRel a b →
        FoldRel (joinFold a conts ks) (joinFold b conts ks') := by
  cases conts with
  | nil =>
    intro ks ks' a b _ _ _ _ h
    rw [joinFold_nil, joinFold_nil]
    exact h
  | cons c cs =>
    intro ks ks' a b hl hl' hk hk' h
    cases ks with
    | nil => cases hl
    | cons k ks =>
      cases ks' with
      | nil => cases hl'
      | cons k' ks' =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk hk'
        obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
        obtain ⟨k0', rfl⟩ : ∃ k0', k' = k0' + 1 := ⟨k' - 1, by omega⟩
        rw [joinFold_cons, joinFold_cons]
        exact foldRel_join_spRun h k0 k0'
          (joinFold_spRun cs (dropWsLeft c) ks ks' (Nat.succ.inj hl) (Nat.succ.inj hl') hk.2
            hk'.2)

/-- Related lines that both parse give the same name and values that agree. -/
theorem parseFieldLine_foldRel {a b : Bytes} {f g : Field} (h : FoldRel a b)
    (hp : parseFieldLine a = some f) (hq : parseFieldLine b = some g) :
    g.name = f.name ∧ SpEq f.value g.value := by
  obtain ⟨hn, hv, _⟩ := parseFieldLine_shape hp
  obtain ⟨hn', hv', _⟩ := parseFieldLine_shape hq
  have ef := Option.some.inj (hp.symm.trans (parseFieldLine_of_shape hn hv))
  have eg := Option.some.inj (hq.symm.trans (parseFieldLine_of_shape hn' hv'))
  subst ef
  subst eg
  exact ⟨((h.1.2 hn).1).symm, h.2 hn⟩

/-! ## Sections -/

/-- A line's continuation lines are determined: the lines that start with
whitespace, up to the first that does not. -/
theorem conts_unique {α : Type} (p : α → Bool) : ∀ (c c' r r' : List α), c.all p = true →
    c'.all p = true → (∀ x, r.head? = some x → p x = false) →
      (∀ x, r'.head? = some x → p x = false) → c ++ r = c' ++ r' → c = c' ∧ r = r'
  | [], [], _, _, _, _, _, _, e => ⟨rfl, e⟩
  | [], y :: c', r, r', _, hc', hr, _, e => by
    simp only [List.all_cons, Bool.and_eq_true] at hc'
    have e' : r = y :: (c' ++ r') := e
    have := hr y (by rw [e']; rfl)
    rw [hc'.1] at this
    cases this
  | x :: c, [], r, r', hc, _, _, hr', e => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    have e' : r' = x :: (c ++ r) := e.symm
    have := hr' x (by rw [e']; rfl)
    rw [hc.1] at this
    cases this
  | x :: c, y :: c', r, r', hc, hc', hr, hr', e => by
    simp only [List.all_cons, Bool.and_eq_true] at hc hc'
    have e' : x :: (c ++ r) = y :: (c' ++ r') := e
    injection e' with e1 e2
    obtain ⟨h1, h2⟩ := conts_unique p c c' r r' hc.2 hc'.2 hr hr' e2
    exact ⟨by rw [e1, h1], h2⟩

/-- An unfolding taken apart, with the physical lines as a variable. -/
theorem unfold_inv {kept logical : List Bytes} (hu : Unfold true kept logical) :
    (kept = [] ∧ logical = []) ∨
      ∃ l conts rest lg ks, kept = l :: (conts ++ rest) ∧ logical = joinFold l conts ks :: lg ∧
        conts.all startsWs = true ∧ (∀ r, rest.head? = some r → startsWs r = false) ∧
        ks.length = conts.length ∧ ks.all (· ≥ 1) = true ∧ Unfold true rest lg := by
  cases hu with
  | nil => exact .inl ⟨rfl, rfl⟩
  | line _ hc hr _ hk hks hu => exact .inr ⟨_, _, _, _, _, rfl, rfl, hc, hr, hk, hks, hu⟩

/-- Field lines of any two unfoldings of the same physical lines have the same
names, and values that agree up to the length of runs of SP. -/
theorem unfold_agree {kept logical : List Bytes} (hu : Unfold true kept logical) :
    ∀ logical' fs fs', Unfold true kept logical' →
      Each2 (fun l f => parseFieldLine l = some f) logical fs →
      Each2 (fun l f => parseFieldLine l = some f) logical' fs' → FoldAgree fs fs' := by
  induction hu with
  | nil =>
    intro logical' fs fs' hu' h h'
    rcases unfold_inv hu' with ⟨_, rfl⟩ | ⟨_, _, _, _, _, e, _⟩
    · cases h
      cases h'
      exact Each2.nil
    · cases e
  | @line l conts rest logical ks hl hc hr hf hk hks hu ih =>
    intro logical' fs fs' hu' h h'
    rcases unfold_inv hu' with ⟨e, _⟩ | ⟨l', conts', rest', lg', ks', e, rfl, hc', hr', hk', hks', hu''⟩
    · cases e
    · injection e with e1 e2
      subst e1
      obtain ⟨rfl, rfl⟩ := conts_unique startsWs conts conts' rest rest' hc hc' hr hr' e2
      cases h with
      | cons hp hrest =>
        cases h' with
        | cons hp' hrest' =>
          exact Each2.cons
            (parseFieldLine_foldRel (joinFold_foldRel conts ks ks' l l hk hk' hks hks'
              (FoldRel.refl l)) hp hp')
            (ih _ _ _ hu'' hrest hrest')

/-- Two decodings of the same lines agree up to the SP that replace each
obs-fold. -/
theorem recvFieldSection_agree (ch : Choices) (h : StrictLines ch) (fls : List Bytes)
    (fs fs' : List Field) (h1 : RecvFieldSection ch true true fls fs)
    (h2 : RecvFieldSection ch true true fls fs') : FoldAgree fs fs' := by
  obtain ⟨_, logical, hu, hf⟩ := (recvFieldSection_lines ch h true true fls fs).mp h1
  obtain ⟨_, logical', hu', hf'⟩ := (recvFieldSection_lines ch h true true fls fs').mp h2
  exact unfold_agree hu logical' fs fs' hu' ((parseFieldLines_iff _ _).mp hf)
    ((parseFieldLines_iff _ _).mp hf')

end ClientFacts

end Http1Spec.Ref
