import Http1Reference

/-! # A received list is its comma-separated parts

RFC 9110 5.6.1.2: a recipient accepts `[ element ] *( OWS "," OWS [ element ] )`
(`RecipientList`). For elements that contain no comma and neither start nor end
with whitespace, and a field value that neither starts nor ends with
whitespace (RFC 9110 5.5: "A field value does not include leading or trailing
whitespace"), the list is read one way: its elements are the parts between
commas, each without its surrounding whitespace, the empty ones dropped, and
it is a list exactly when every such part is empty or an element
(`recipientList_iff_parts`). This is the reading the shared HTTP semantics
(`HttpSemantics.contentLength`) gives a Content-Length list, so the two
packages can be compared (FramingAgreement.lean).
-/

namespace Http1Spec.Properties

open Http1Spec.Ref

/-- A part between commas without the whitespace around it. -/
def trimWs (s : Bytes) : Bytes := dropWsRight (dropWsLeft s)

/-- The parts of a value between commas, each without the whitespace around it. -/
def listParts (s : Bytes) : List Bytes := (s.splitOn bComma).map trimWs

/-- What an element of the list may be for the list to be read one way. -/
def PlainElements (p : Lang) : Prop :=
  ∀ x, p x → bComma ∉ x ∧ startsWs x = false ∧ startsWs x.reverse = false

theorem splitOn_noComma {a : Bytes} (h : bComma ∉ a) : a.splitOn bComma = [a] := by
  have := List.splitOn_intercalate (ls := [a]) bComma (by simpa using h) (by simp)
  simpa using this

theorem splitOn_comma {a : Bytes} (b : Bytes) (h : bComma ∉ a) :
    (a ++ bComma :: b).splitOn bComma = a :: b.splitOn bComma := by
  unfold List.splitOn
  rw [List.splitOnP_append_cons a b (by simp)]
  have := splitOn_noComma h
  unfold List.splitOn at this
  rw [this]
  rfl

theorem wsp_noComma {w : Bytes} (h : w.all isWsp = true) : bComma ∉ w := by
  intro hm
  have := List.all_eq_true.mp h _ hm
  rw [isWsp_comma] at this
  cases this

theorem dropWhile_ws_all {w : Bytes} (h : w.all isWsp = true) : w.dropWhile isWsp = [] := by
  simpa using dropWhile_append_all isWsp [] w h

theorem dropWhile_noWs {t : Bytes} (h : startsWs t = false) : t.dropWhile isWsp = t := by
  cases t with
  | nil => rfl
  | cons x r =>
    have hx : isWsp x = false := h
    simp [hx]

/-- A segment `w2 ++ x ++ w1` with whitespace around an element (or nothing)
trims to the element. -/
theorem trimWs_seg {w2 x w1 : Bytes} (h2 : w2.all isWsp = true) (h1 : w1.all isWsp = true)
    (hx : x = [] ∨ (startsWs x = false ∧ startsWs x.reverse = false)) :
    trimWs (w2 ++ x ++ w1) = x := by
  unfold trimWs dropWsLeft
  rw [List.append_assoc, dropWhile_append_all isWsp _ w2 h2]
  rcases hx with rfl | ⟨hl, hr⟩
  · rw [List.nil_append, dropWhile_ws_all h1]
    rfl
  · cases x with
    | nil => rw [List.nil_append, dropWhile_ws_all h1]; rfl
    | cons y r =>
      rw [dropWhile_noWs (show startsWs (y :: r ++ w1) = false from hl)]
      exact ClientFacts.dropWsRight_of _ _ h1 hr

theorem optElem_shape {p : Lang} (hp : PlainElements p) {x : Bytes} {e : Option Bytes}
    (h : OptElem p x e) :
    bComma ∉ x ∧ (x = [] ∨ (startsWs x = false ∧ startsWs x.reverse = false)) ∧
      (x = [] ∨ p x) ∧ e.toList = [x].filter (fun q => !q.isEmpty) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
  · exact ⟨by simp, Or.inl rfl, Or.inl rfl, rfl⟩
  · obtain ⟨hc, hl, hr⟩ := hp x hx
    refine ⟨hc, Or.inr ⟨hl, hr⟩, Or.inr hx, ?_⟩
    cases x with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl

/-- What a list from this position reads, in terms of its parts. -/
def PartsOk (p : Lang) (t : Bytes) (es : List Bytes) : Prop :=
  (∀ q ∈ listParts t, q = [] ∨ p q) ∧ es = (listParts t).filter (fun q => !q.isEmpty)

theorem partsOk_seg {p : Lang} (hp : PlainElements p) {w2 x : Bytes} {e : Option Bytes}
    {es : List Bytes} (h2 : w2.all isWsp = true) (hx : OptElem p x e) {rest : Bytes}
    (hrest : (rest = [] ∧ es = []) ∨
      ∃ w1 t, rest = w1 ++ bComma :: t ∧ w1.all isWsp = true ∧ PartsOk p t es) :
    PartsOk p (w2 ++ x ++ rest) (e.toList ++ es) := by
  obtain ⟨hc, hshape, hpx, he⟩ := optElem_shape hp hx
  rcases hrest with ⟨rfl, rfl⟩ | ⟨w1, t, rfl, hw1, hq, rfl⟩
  · have hnc : bComma ∉ w2 ++ x := by simp [wsp_noComma h2, hc]
    have ht : trimWs (w2 ++ x) = x := by simpa using trimWs_seg h2 (w1 := []) rfl hshape
    unfold PartsOk listParts
    rw [List.append_nil, splitOn_noComma hnc, List.map_singleton, ht]
    refine ⟨fun q hq' => ?_, ?_⟩
    · rw [List.mem_singleton] at hq'
      subst hq'
      exact hpx
    · rw [List.append_nil, he]
  · have hnc : bComma ∉ w2 ++ x ++ w1 := by simp [wsp_noComma h2, hc, wsp_noComma hw1]
    have e1 : w2 ++ x ++ (w1 ++ bComma :: t) = (w2 ++ x ++ w1) ++ bComma :: t := by simp
    unfold PartsOk listParts
    rw [e1, splitOn_comma t hnc, List.map_cons, trimWs_seg h2 hw1 hshape]
    refine ⟨?_, ?_⟩
    · intro q hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hpx
      · exact hq q hq'
    · rw [he]
      cases x <;> rfl

theorem tail_parts {p : Lang} (hp : PlainElements p) {r : Bytes} {es : List Bytes}
    (h : RecipientListTail p r es) :
    (r = [] ∧ es = []) ∨ ∃ w1 t, r = w1 ++ bComma :: t ∧ w1.all isWsp = true ∧ PartsOk p t es := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons w1 w2 x rest e es hw1 hw2 hx _ ih =>
    refine Or.inr ⟨w1, w2 ++ x ++ rest, by simp, (ows_iff _).mp hw1, ?_⟩
    exact partsOk_seg hp ((ows_iff _).mp hw2) hx ih

/-- Octets split at the whitespace before and after what trimming keeps. -/
theorem trim_split (a : Bytes) :
    ∃ w2 w1, a = w2 ++ trimWs a ++ w1 ∧ w2.all isWsp = true ∧ w1.all isWsp = true ∧
      (trimWs a = [] ∨ (startsWs (trimWs a) = false ∧ startsWs (trimWs a).reverse = false)) := by
  obtain ⟨W, hW, hWall⟩ := dropWsRight_split (a.dropWhile isWsp)
  refine ⟨a.takeWhile isWsp, W, ?_, takeWhile_all isWsp a, hWall, ?_⟩
  · unfold trimWs dropWsLeft
    rw [List.append_assoc, ← hW, List.takeWhile_append_dropWhile]
  · unfold trimWs dropWsLeft
    cases hd : dropWsRight (a.dropWhile isWsp) with
    | nil => exact Or.inl rfl
    | cons y r =>
      refine Or.inr ⟨?_, ?_⟩
      · have h1 := startsWs_dropWhile a
        rw [hW, hd] at h1
        exact h1
      · rw [← hd]
        exact ClientFacts.dropWsRight_ends _

theorem optElem_of {p : Lang} {q : Bytes} (h : q = [] ∨ p q) :
    ∃ e, OptElem p q e ∧ e.toList = [q].filter (fun q => !q.isEmpty) := by
  cases q with
  | nil => exact ⟨none, Or.inl ⟨rfl, rfl⟩, rfl⟩
  | cons y r =>
    rcases h with h | h
    · cases h
    · exact ⟨some (y :: r), Or.inr ⟨by simp, h, rfl⟩, rfl⟩

/-- Whitespace at the end shows at the start of the reverse. -/
theorem ends_ws {u w : Bytes} (hw : w.all isWsp = true) (hne : w ≠ []) :
    startsWs (u ++ w).reverse = true := by
  obtain ⟨w', z, rfl⟩ := List.eq_nil_or_concat w |>.resolve_left hne
  have hz : isWsp z = true := List.all_eq_true.mp hw z (by simp)
  simpa [startsWs] using hz

theorem ends_cons {a t : Bytes} (c : Byte) (h : startsWs (a ++ c :: t).reverse = false) :
    startsWs t.reverse = false := by
  cases ht : t.reverse with
  | nil => rfl
  | cons z r =>
    have : (a ++ c :: t).reverse = z :: (r ++ [c] ++ a.reverse) := by
      simp [List.reverse_append, ht]
    rw [this] at h
    exact h

theorem not_mem_takeWhile : ∀ l : Bytes, bComma ∉ l.takeWhile (· != bComma)
  | [] => by simp
  | y :: r => by
    by_cases hy : y = bComma
    · subst hy
      simp
    · have hb : (y != bComma) = true := by simpa using hy
      rw [List.takeWhile_cons, hb]
      simp only [↓reduceIte, List.mem_cons, not_or]
      exact ⟨fun h => hy h.symm, not_mem_takeWhile r⟩

theorem dropWhile_cons_head {α : Type} (q : α → Bool) :
    ∀ (l : List α) (y : α) (r : List α), l.dropWhile q = y :: r → q y = false
  | [], y, r, h => by simp at h
  | z :: l, y, r, h => by
    by_cases hz : q z = true
    · rw [List.dropWhile_cons, hz] at h
      exact dropWhile_cons_head q l y r h
    · have hz' : q z = false := by simpa using hz
      simp only [List.dropWhile_cons, hz', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact hz'

/-- The parts read back as a list tail: whatever `PartsOk` allows, the list
syntax has. -/
theorem parts_tail {p : Lang} :
    ∀ (n : Nat) (t : Bytes) (es : List Bytes), t.length < n → startsWs t.reverse = false →
      PartsOk p t es →
      ∃ w2 x e rest es', t = w2 ++ x ++ rest ∧ w2.all isWsp = true ∧ OptElem p x e ∧
        RecipientListTail p rest es' ∧ es = e.toList ++ es' := by
  intro n
  induction n with
  | zero => intro t es hl; omega
  | succ n ih =>
    intro t es hl hend hq
    have hsplit : t = t.takeWhile (· != bComma) ++ t.dropWhile (· != bComma) :=
      List.takeWhile_append_dropWhile.symm
    have hna := not_mem_takeWhile t
    obtain ⟨w2, w1, ha, hw2, hw1, hshape⟩ := trim_split (t.takeWhile (· != bComma))
    generalize t.takeWhile (· != bComma) = a at hsplit hna ha hshape
    generalize hx0 : trimWs a = x0 at ha hshape
    cases hd : t.dropWhile (· != bComma) with
    | nil =>
      rw [hd, List.append_nil] at hsplit
      have hlp : listParts t = [x0] := by
        unfold listParts
        rw [hsplit, splitOn_noComma hna]
        simp [hx0]
      have hw1nil : w1 = [] := by
        refine Classical.byContradiction fun hne => ?_
        have := ends_ws (u := w2 ++ x0) hw1 hne
        rw [hsplit, ha] at hend
        rw [hend] at this
        cases this
      subst hw1nil
      obtain ⟨e, he, het⟩ := optElem_of (hq.1 x0 (by rw [hlp]; simp))
      refine ⟨w2, x0, e, [], [], ?_, hw2, he, .nil, ?_⟩
      · rw [hsplit, ha]
      · rw [hq.2, hlp, het, List.append_nil]
    | cons y t' =>
      have hy : y = bComma := by
        have := dropWhile_cons_head _ t y t' hd
        simpa using this
      subst hy
      rw [hd] at hsplit
      have hlp : listParts t = x0 :: listParts t' := by
        unfold listParts
        rw [hsplit, splitOn_comma t' hna]
        simp [hx0]
      have hend' : startsWs t'.reverse = false := ends_cons (a := a) bComma (by rw [← hsplit]; exact hend)
      have hlen : t'.length < n := by
        have := congrArg List.length hsplit
        simp at this
        omega
      obtain ⟨w2', x', e', rest', es'', h1, h2, h3, h4, h5⟩ :=
        ih t' _ hlen hend' ⟨fun q hq' => hq.1 q (by rw [hlp]; exact List.mem_cons_of_mem _ hq'), rfl⟩
      obtain ⟨e, he, het⟩ := optElem_of (hq.1 x0 (by rw [hlp]; simp))
      refine ⟨w2, x0, e, w1 ++ [bComma] ++ w2' ++ x' ++ rest', e'.toList ++ es'', ?_, hw2, he,
        RecipientListTail.cons ((ows_iff _).mpr hw1) ((ows_iff _).mpr h2) h3 h4, ?_⟩
      · rw [hsplit, ha, h1]
        simp
      · rw [hq.2, hlp, ← h5, het]
        cases x0 <;> rfl

/-- RFC 9110 5.6.1.2 with RFC 9110 5.5: for elements with no comma and no
whitespace at either end, a value with no whitespace at either end is a list
exactly when each part between commas, trimmed, is empty or an element; its
elements are the non-empty parts in order. -/
theorem recipientList_iff_parts {p : Lang} (hp : PlainElements p) {s : Bytes} {es : List Bytes}
    (h1 : startsWs s = false) (h2 : startsWs s.reverse = false) :
    RecipientList p s es ↔ PartsOk p s es := by
  constructor
  · rintro ⟨x, rest, e, es', rfl, hx, hrest, rfl⟩
    simpa using partsOk_seg hp (w2 := []) rfl hx (tail_parts hp hrest)
  · intro h
    obtain ⟨w2, x, e, rest, es', hs, hw2, hx, hr, hes⟩ := parts_tail (s.length + 1) s es (by omega) h2 h
    have hw : w2 = [] := by
      cases w2 with
      | nil => rfl
      | cons z w =>
        have hz : isWsp z = true := by simp at hw2; exact hw2.1
        rw [hs] at h1
        simp [startsWs, hz] at h1
    subst hw
    exact ⟨x, rest, e, es', by simpa using hs, hx, hr, hes⟩

end Http1Spec.Properties
