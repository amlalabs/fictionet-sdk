import DomainNamesProofs.Lemmas.SyntaxFacts

namespace DomainNameHostFacts

open DomainNames Wire Aeneas.Std

/-- RFC 3986 section 3.2.2: the octets of an IPvFuture tail. -/
def future (b : Wire.Byte) : Bool := unreserved b || subDelimiter b || b.val == 58

/-- RFC 3986 section 3.2.2: the 16-bit pieces one colon-separated group
stands for; a dotted quad is two pieces where allowed, zero is malformed. -/
def groupPieces (allowV4 : Bool) (g : Bytes) : Nat :=
  if h16 g then 1 else if allowV4 && ipv4 g then 2 else 0

/-- Pieces of colon-separated groups; only the last may be a dotted quad. -/
def groupsPieces (allowV4 : Bool) : List Bytes → Option Nat
  | [] => some 0
  | [g] => if groupPieces allowV4 g = 0 then none else some (groupPieces allowV4 g)
  | g :: h :: rest =>
    if groupPieces false g = 0 then none else (groupsPieces allowV4 (h :: rest)).map (· + 1)

theorem byte_beq (b d : Wire.Byte) : (b == d) = (b.val == d.val) := by
  by_cases h : b = d
  · subst h
    simp
  · have hv : b.val ≠ d.val := fun hh => h (UScalar.eq_of_val_eq hh)
    simp [h, hv]

theorem split_cons (d b : Wire.Byte) (s : Bytes) :
    split d (b :: s) = if b == d then [] :: split d s else
      match split d s with
      | [] => [[b]]
      | x :: xs => (b :: x) :: xs := by
  rfl

theorem split_nonempty (d : Wire.Byte) (s : Bytes) : split d s ≠ [] := by
  cases s with
  | nil => simp [split]
  | cons b s =>
    rw [split_cons]
    split
    · simp
    · split <;> simp

theorem split_split (d : Wire.Byte) (s : Bytes) :
    let first := s.takeWhile (fun b => b.val != d.val)
    split d s = if first.length < s.length then
      first :: split d (s.drop (first.length + 1)) else [s] := by
  induction s with
  | nil => simp [split]
  | cons b s ih =>
    dsimp only
    by_cases hb : b.val = d.val
    · have he : (b == d) = true := by rw [byte_beq]; simp [hb]
      simp [split_cons, he, hb]
    · have he : (b == d) = false := by rw [byte_beq]; simp [hb]
      have hb' : (b.val != d.val) = true := by simp [hb]
      simp only [List.takeWhile_cons, hb', ↓reduceIte]
      rw [split_cons]
      simp only [he, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.succ_lt_succ_iff,
        List.drop_succ_cons]
      dsimp only at ih
      by_cases hl : (s.takeWhile (fun b => b.val != d.val)).length < s.length
      · rw [ite_eq_left hl] at ih ⊢
        rw [ih]
      · rw [ite_eq_right hl] at ih ⊢
        rw [ih]

theorem labels_without_dots (g : Bytes) (h : ∀ b ∈ g, b.val ≠ 46) : labels g = [g] := by
  induction g with
  | nil => rfl
  | cons b s ih =>
    have hb : (b.val == 46) = false := by simp [h b (by simp)]
    have hs : labels s = [s] := ih (fun c hc => h c (by simp [hc]))
    rw [DomainNameSyntaxFacts.labels_cons, hs]
    simp [hb]

theorem ipv4_not_h16 (g : Bytes) (h : ipv4 g = true) : h16 g = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have hall : g.all hex = true := by
    simp only [DomainNames.h16, Bool.and_eq_true] at hh
    exact hh.2
  have hn : ∀ b ∈ g, b.val ≠ 46 := by
    intro b hb
    have hx := List.all_eq_true.mp hall b hb
    simp only [hex, digit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
    omega
  have hl := labels_without_dots g hn
  simp [ipv4, hl] at h

theorem groupsPieces_eq (allowV4 : Bool) (gs : List Bytes) (h : gs ≠ []) :
    groupsPieces allowV4 gs =
      if allowV4 && gs.getLast?.any ipv4 && gs.dropLast.all h16 then some (gs.length + 1)
      else if gs.all h16 then some gs.length else none := by
  induction gs with
  | nil => exact absurd rfl h
  | cons g rest ih =>
    cases rest with
    | nil =>
      by_cases hv : ipv4 g = true
      · have hh := ipv4_not_h16 g hv
        cases allowV4 <;> simp [groupsPieces, groupPieces, hv, hh]
      · have hv' : ipv4 g = false := Bool.eq_false_iff.mpr hv
        by_cases hh : h16 g = true <;> cases allowV4 <;>
          simp [groupsPieces, groupPieces, hv', hh]
    | cons h' rest =>
      have ih' := ih (by simp)
      have hlast : (g :: h' :: rest).getLast? = (h' :: rest).getLast? := by
        simp [List.getLast?_cons_cons]
      have hdrop : (g :: h' :: rest).dropLast = g :: (h' :: rest).dropLast := rfl
      simp only [groupsPieces]
      rw [ih', hlast, hdrop]
      by_cases hg : h16 g = true
      · have hp : groupPieces false g = 1 := by simp [groupPieces, hg]
        simp only [hp, Nat.one_ne_zero, ↓reduceIte, List.all_cons, hg, Bool.true_and,
          List.length_cons]
        by_cases h1 : (allowV4 && Option.any ipv4 (h' :: rest).getLast? &&
            (h' :: rest).dropLast.all h16) = true
        · simp only [h1, ↓reduceIte, Option.map_some]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (h16 h' && rest.all h16) = true
          · simp only [h2, ↓reduceIte, Option.map_some]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      · have hg' : h16 g = false := Bool.eq_false_iff.mpr hg
        have hp : groupPieces false g = 0 := by simp [groupPieces, hg']
        simp [hp, hg']

theorem ipv6Pieces_groups (allowV4 : Bool) (s : Bytes) (h : s ≠ []) :
    ipv6Pieces s allowV4 = groupsPieces allowV4 (split (byte 58) s) := by
  have he : s.isEmpty = false := by
    cases s with
    | nil => exact absurd rfl h
    | cons b t => rfl
  rw [groupsPieces_eq allowV4 _ (split_nonempty _ _)]
  unfold ipv6Pieces
  simp only [he, Bool.false_eq_true, ↓reduceIte]

theorem doubleColon_cons (b c : Wire.Byte) (t : Bytes) :
    doubleColon (b :: c :: t) = if b.val == 58 && c.val == 58 then some ([], t)
      else (doubleColon (c :: t)).map (fun lr => (b :: lr.1, lr.2)) := by
  simp only [doubleColon, Bool.and_eq_true, beq_iff_eq]

theorem doubleColon_short (s : Bytes) (h : s.length ≤ 1) : doubleColon s = none := by
  match s, h with
  | [], _ => rfl
  | [_], _ => rfl

theorem doubleColon_some (s l r : Bytes) (h : doubleColon s = some (l, r)) :
    s = l ++ byte 58 :: byte 58 :: r := by
  induction s generalizing l r with
  | nil => simp [doubleColon] at h
  | cons b rest ih =>
    cases rest with
    | nil => simp [doubleColon] at h
    | cons c t =>
      rw [doubleColon_cons] at h
      by_cases hc : (b.val == 58 && c.val == 58) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hl, hr⟩ := h
        subst hl hr
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hb : b = byte 58 := UScalar.eq_of_val_eq (by rw [hc.1]; rfl)
        have hc' : c = byte 58 := UScalar.eq_of_val_eq (by rw [hc.2]; rfl)
        simp [hb, hc']
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        cases hd : doubleColon (c :: t) with
        | none => simp [hd] at h
        | some lr =>
          simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hl, hr⟩ := h
          subst hl hr
          rw [ih lr.1 lr.2 hd]
          rfl

theorem takeWhile_stop (p : Wire.Byte → Bool) (s : Bytes)
    (h : (s.takeWhile p).length < s.length) : p s[(s.takeWhile p).length] = false := by
  induction s with
  | nil => simp at h
  | cons b t ih =>
    by_cases hb : p b = true
    · simp only [List.takeWhile_cons, hb, ↓reduceIte, List.length_cons,
        Nat.succ_lt_succ_iff] at h ⊢
      simpa using ih h
    · have hf : p b = false := Bool.eq_false_iff.mpr hb
      simp [hf]

/-- RFC 9110 section 7.2: a bracketed host ends at its first closing bracket. -/
theorem takeWhile_close (s : Bytes) (k : Nat) (d : Wire.Byte)
    (hk : k = (s.takeWhile (fun b => b.val != d.val)).length) (hlt : k < s.length) :
    s.takeWhile (fun b => b.val != d.val) ++ [d] = s.take (k + 1) := by
  have hpre : s.takeWhile (fun b => b.val != d.val) = s.take k := by
    rw [hk]
    exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _))
  have hat : s[k] = d := by
    have hne := takeWhile_stop (fun b => b.val != d.val) s (by rw [← hk]; exact hlt)
    simp only [← hk, bne_eq_false_iff_eq] at hne
    exact UScalar.eq_of_val_eq hne
  rw [hpre, List.take_add_one, List.getElem?_eq_getElem hlt, hat]
  rfl

theorem groupPieces_le_length (allowV4 : Bool) (g : Bytes) :
    groupPieces allowV4 g ≤ g.length := by
  unfold groupPieces
  by_cases hh : h16 g = true
  · simp only [DomainNames.h16, Bool.and_eq_true, decide_eq_true_eq] at hh
    simp only [DomainNames.h16, hh, decide_true, Bool.and_self, ↓reduceIte]
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    by_cases hv : (allowV4 && ipv4 g) = true
    · simp only [hv, ↓reduceIte]
      simp only [Bool.and_eq_true, ipv4, beq_iff_eq] at hv
      have hw := DomainNameSyntaxFacts.labels_wire_length g
      have hl := hv.2.1
      generalize labels g = ls at hw hl
      match ls, hl with
      | [a, b, c, d], _ =>
        simp only [wireLength, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
        omega
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      omega

/-- RFC 9110 section 7.2: where the uri-host of a Host value ends; an
unclosed bracketed literal has no end inside the value. -/
def hostEnd (s : Bytes) : Option Nat :=
  if s.head? == some (byte 91) then
    if (s.takeWhile (fun b => b.val != 93)).length < s.length then
      some ((s.takeWhile (fun b => b.val != 93)).length + 1)
    else none
  else some (s.takeWhile (fun b => b.val != 58)).length

theorem httpHost_end (s : Bytes) :
    httpHost s = match hostEnd s with
      | none => false
      | some e => uriHost (s.take e) && ((s.drop e).isEmpty ||
          ((s.drop e).head? == some (byte 58) && ((s.drop e).drop 1).all digit)) := by
  unfold httpHost hostEnd
  by_cases hb : (s.head? == some (byte 91)) = true
  · simp only [hb, ↓reduceIte]
    by_cases hk : (s.takeWhile (fun b => b.val != 93)).length < s.length
    · have hc := takeWhile_close s _ (byte 93) rfl hk
      have hc' : s.takeWhile (fun b => b.val != 93) ++ [byte 93] =
          s.take ((s.takeWhile (fun b => b.val != 93)).length + 1) := hc
      simp only [hk, ↓reduceIte, hc', List.length_take]
      have hle : min ((s.takeWhile (fun b => b.val != 93)).length + 1) s.length ≤ s.length :=
        Nat.min_le_right _ _
      have hm : min ((s.takeWhile (fun b => b.val != 93)).length + 1) s.length =
          (s.takeWhile (fun b => b.val != 93)).length + 1 := by omega
      simp only [hm, Nat.le_of_lt_succ (Nat.succ_lt_succ hk), decide_true, Bool.and_true]
    · have hall : s.takeWhile (fun b => b.val != 93) = s :=
        (List.takeWhile_prefix _).eq_of_length (by
          have := (List.takeWhile_prefix (fun b : Wire.Byte => b.val != 93) (l := s)).length_le
          omega)
      simp only [hall, List.length_append, List.length_singleton]
      simp
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hp : s.takeWhile (fun b => b.val != 58) =
        s.take (s.takeWhile (fun b => b.val != 58)).length :=
      List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)
    have hle := (List.takeWhile_prefix (fun b : Wire.Byte => b.val != 58) (l := s)).length_le
    rw [← hp]
    simp [hle]

end DomainNameHostFacts
