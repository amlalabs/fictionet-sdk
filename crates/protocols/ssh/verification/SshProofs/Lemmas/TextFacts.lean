import SshProofs.Lemmas.NameFacts

/-! # Language tags and UTF-8: facts about the spec

Spec-only facts used by the proofs of `check_tags` and `check_utf8` of
`crates/protocols/ssh/src/ssh.rs` (`SshCodec.lean`). This file imports no
translation.

`tagsLoop` decides what the loop of `check_tags` decides; `tagsLoop_one`
and `tagsLoop_list` say it is `validLangTag` (RFC 3066 section 2.1) on one
tag, and on every tag of a comma-separated list. `urun` reads UTF-8 the way
`utf8_octet` does; `utf8Ok_eq` says it accepts exactly `validUtf8`
(RFC 3629 section 4). -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SshTextFacts

open Ssh Ssh.WireProps SshNameFacts

/-! ## Language tags -/

/-- What the loop of `check_tags` decides on the octets from `at`: `list`
for a list of tags, `empty` whether the whole field is empty, `n` the
octets of the subtag being read, `sub` whether it is a subtag after the
first. -/
def tagsLoop (list empty : Bool) : Nat → Bool → Bytes → Bool
  | n, _, [] => empty || decide (n ≠ 0)
  | n, sub, c :: r =>
    if c = 44 then list && decide (n ≠ 0) && tagsLoop list empty 0 false r
    else if c = 45 then decide (n ≠ 0) && tagsLoop list empty 0 true r
    else if isAlpha c || (sub && isDigit c) then decide (n + 1 ≤ 8) && tagsLoop list empty (n + 1) sub r
    else false

/-- The rules of one subtag: one to eight letters, or letters and digits
after the first. -/
def sOk (sub : Bool) (q : Bytes) : Bool :=
  q.all (fun c => isAlpha c || (sub && isDigit c)) && decide (q.length ≤ 8) && decide (q.length ≠ 0)

/-- The rules of a tag, subtag by subtag. -/
def gval (sub : Bool) (t : Bytes) : Bool :=
  match splitOnByte 45 t with
  | q :: qs => sOk sub q && qs.all (sOk true)
  | [] => false

/-- What follows a tag: the end of the field, or a comma and the rest. -/
def kont (list : Bool) : Bytes → Bool
  | [] => true
  | _ :: y => list && tagsLoop list false 0 false y

theorem tagsLoop_sub (list : Bool) (n : Nat) (sub : Bool) (s Y : Bytes) (h44 : (44 : UInt8) ∉ s)
    (h45 : (45 : UInt8) ∉ s) (hn : n ≤ 8) :
    tagsLoop list false n sub (s ++ Y) =
      (s.all (fun c => isAlpha c || (sub && isDigit c)) && decide (n + s.length ≤ 8) &&
        tagsLoop list false (n + s.length) sub Y) := by
  induction s generalizing n with
  | nil => simp [hn]
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at h44 h45
    simp only [List.cons_append, tagsLoop, ite_neg' (Ne.symm h44.1), ite_neg' (Ne.symm h45.1),
      List.all_cons, List.length_cons]
    by_cases hc : (isAlpha c || (sub && isDigit c)) = true
    · rw [ite_pos' hc, hc, Bool.true_and]
      have e : n + 1 + r.length = n + (r.length + 1) := by omega
      by_cases h1 : n + 1 ≤ 8
      · rw [ih (n + 1) h44.2 h45.2 h1, e, decide_eq_true h1, Bool.true_and]
      · have h2 : ¬ n + (r.length + 1) ≤ 8 := by omega
        rw [decide_eq_false h1, decide_eq_false h2]
        simp
    · rw [ite_neg' hc]
      simp only [Bool.not_eq_true] at hc
      simp [hc]

/-- What follows a tag, after a subtag of `n` octets. -/
theorem tagsLoop_end (list : Bool) (n : Nat) (sub : Bool) (Y : Bytes)
    (hY : Y = [] ∨ Y.head? = some 44) :
    tagsLoop list false n sub Y = (decide (n ≠ 0) && kont list Y) := by
  rcases hY with rfl | hY
  · simp [tagsLoop, kont]
  · cases Y with
    | nil => simp at hY
    | cons c y =>
      simp only [List.head?_cons, Option.some.injEq] at hY
      subst hY
      simp only [tagsLoop, ite_pos' rfl, kont]
      cases list <;> simp [Bool.and_comm]

/-- A tag followed by the end of the field or by a comma. -/
theorem tagsLoop_tag (list : Bool) (sub : Bool) (t Y : Bytes) (h44 : (44 : UInt8) ∉ t)
    (hY : Y = [] ∨ Y.head? = some 44) :
    tagsLoop list false 0 sub (t ++ Y) = (gval sub t && kont list Y) := by
  generalize hk : t.length = k
  induction k using Nat.strong_induction_on generalizing sub t with
  | _ k ih =>
  by_cases h45 : (45 : UInt8) ∈ t
  · obtain ⟨p, r, rfl, hp⟩ := exists_first 45 t h45
    have hp44 : (44 : UInt8) ∉ p := fun h => h44 (by simp [h])
    have hr44 : (44 : UInt8) ∉ r := fun h => h44 (by simp [h])
    have hrk : r.length < k := by simp only [List.length_append, List.length_cons] at hk; omega
    rw [List.append_assoc, tagsLoop_sub list 0 sub p _ hp44 hp (by omega), List.cons_append]
    simp only [tagsLoop, ite_neg' (by decide : (45 : UInt8) ≠ 44), ↓reduceIte, Nat.zero_add]
    have hrec := ih r.length hrk true r hr44 rfl
    rw [hrec]
    have hg : gval sub (p ++ 45 :: r) = (sOk sub p && gval true r) := by
      unfold gval
      rw [splitOnByte_sep 45 p r hp]
      cases hs : splitOnByte 45 r with
      | nil => exact absurd hs (splitOnByte_ne_nil 45 r)
      | cons q qs => simp only [List.all_cons, Bool.and_assoc]
    rw [hg]
    simp only [sOk, Bool.and_assoc]
  · rw [tagsLoop_sub list 0 sub t Y h44 h45 (by omega), Nat.zero_add,
      tagsLoop_end list t.length sub Y hY]
    have hg : gval sub t = sOk sub t := by
      unfold gval
      rw [splitOnByte_noSep 45 t h45]
      simp
    rw [hg]
    simp only [sOk, Bool.and_assoc]

theorem gval_false (t : Bytes) (ht : t ≠ []) : gval false t = validLangTag t := by
  unfold gval validLangTag
  have he : t.isEmpty = false := by simp [ht]
  rw [he, Bool.false_or]
  have e : ∀ l : Bytes, decide (l.length ≠ 0) = decide (1 ≤ l.length) := by
    intro l; cases l.length <;> simp
  have e1 : ∀ q : Bytes, sOk false q =
      (decide (1 ≤ q.length) && decide (q.length ≤ 8) && q.all isAlpha) := by
    intro q
    unfold sOk
    rw [e q]
    have : (q.all fun c => isAlpha c || (false && isDigit c)) = q.all isAlpha := by simp
    rw [this]
    cases q.all isAlpha <;> cases decide (q.length ≤ 8) <;> cases decide (1 ≤ q.length) <;> rfl
  have e2 : sOk true = fun s => decide (1 ≤ s.length) && decide (s.length ≤ 8) &&
      s.all (fun b => isAlpha b || isDigit b) := by
    funext q
    unfold sOk
    rw [e q]
    have : (q.all fun c => isAlpha c || (true && isDigit c)) =
        q.all (fun b => isAlpha b || isDigit b) := by simp
    rw [this]
    cases q.all (fun b => isAlpha b || isDigit b) <;> cases decide (q.length ≤ 8) <;>
      cases decide (1 ≤ q.length) <;> rfl
  cases splitOnByte 45 t with
  | nil => rfl
  | cons q qs => simp only [e1, e2]

theorem gval_nil (sub : Bool) : gval sub [] = false := by
  simp [gval, splitOnByte, sOk]

/-- A tag with a comma is no tag. -/
theorem validLangTag_comma (t : Bytes) (h : (44 : UInt8) ∈ t) : validLangTag t = false := by
  have ht : t ≠ [] := by intro e; subst e; simp at h
  unfold validLangTag
  have he : t.isEmpty = false := by simp [ht]
  rw [he, Bool.false_or]
  rcases mem_splitOnByte 45 t 44 h with e | ⟨p, hp, h44⟩
  · exact absurd e (by decide)
  · have hbad : (isAlpha 44 || isDigit 44) = false := by decide
    cases hs : splitOnByte 45 t with
    | nil => rfl
    | cons q subs =>
      rw [hs] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · have : p.all isAlpha = false := by
          cases e : p.all isAlpha
          · rfl
          · have := List.all_eq_true.mp e 44 h44
            exact absurd this (by decide)
        simp [this]
      · have : subs.all (fun s => decide (1 ≤ s.length) && decide (s.length ≤ 8) &&
            s.all (fun b => isAlpha b || isDigit b)) = false := by
          cases e : subs.all (fun s => decide (1 ≤ s.length) && decide (s.length ≤ 8) &&
              s.all (fun b => isAlpha b || isDigit b))
          · rfl
          · have := List.all_eq_true.mp e p hp
            simp only [Bool.and_eq_true, List.all_eq_true] at this
            have := this.2 44 h44
            rw [hbad] at this
            exact absurd this (by decide)
        simp [this]

/-- One tag, or none: `validLangTag`. -/
theorem tagsLoop_one (d : Bytes) : tagsLoop false d.isEmpty 0 false d = validLangTag d := by
  cases d with
  | nil => rfl
  | cons c r =>
    simp only [List.isEmpty_cons]
    by_cases h44 : (44 : UInt8) ∈ c :: r
    · obtain ⟨t, y, ht, htc⟩ := exists_first 44 (c :: r) h44
      rw [ht, tagsLoop_tag false false t (44 :: y) htc (Or.inr rfl), validLangTag_comma _ (by simp)]
      simp [kont]
    · have := tagsLoop_tag false false (c :: r) [] h44 (Or.inl rfl)
      rw [List.append_nil] at this
      rw [this, gval_false _ (List.cons_ne_nil _ _)]
      simp [kont]

/-- A list of tags, when the whole field is not empty: every tag valid and
not empty. -/
theorem tagsLoop_list_ne (d : Bytes) :
    tagsLoop true false 0 false d =
      (splitOnByte 44 d).all (fun t => validLangTag t && !t.isEmpty) := by
  generalize hk : d.length = k
  induction k using Nat.strong_induction_on generalizing d with
  | _ k ih =>
  have hT : ∀ t, gval false t = (validLangTag t && !t.isEmpty) := by
    intro t
    cases t with
    | nil => rw [gval_nil]; rfl
    | cons c r => rw [gval_false _ (List.cons_ne_nil _ _)]; simp
  by_cases h44 : (44 : UInt8) ∈ d
  · obtain ⟨t, y, rfl, ht⟩ := exists_first 44 d h44
    rw [tagsLoop_tag true false t (44 :: y) ht (Or.inr rfl), splitOnByte_sep 44 t y ht,
      List.all_cons, hT]
    have hy : y.length < k := by simp only [List.length_append, List.length_cons] at hk; omega
    simp only [kont, Bool.true_and]
    rw [ih y.length hy y rfl]
  · have := tagsLoop_tag true false d [] h44 (Or.inl rfl)
    rw [List.append_nil] at this
    rw [this, splitOnByte_noSep 44 d h44, hT]
    simp [kont]

/-- A list of tags: empty, or every tag valid and not empty. -/
theorem tagsLoop_list (d : Bytes) :
    tagsLoop true d.isEmpty 0 false d =
      (d.isEmpty || (splitOnByte 44 d).all (fun t => validLangTag t && !t.isEmpty)) := by
  cases d with
  | nil => rfl
  | cons c r =>
    simp only [List.isEmpty_cons, Bool.false_or]
    exact tagsLoop_list_ne (c :: r)

/-! ## UTF-8 -/

/-- What UTF-8 text read so far still needs: `left` continuation octets,
the next in `low..=high`. -/
structure USt where
  left : Nat
  low : UInt8
  high : UInt8

def uwhole : USt := ⟨0, 0x80, 0xbf⟩

def ulead (c : UInt8) : Option USt :=
  if c < 0xc2 then none
  else if c ≤ 0xdf then some ⟨1, 0x80, 0xbf⟩
  else if c = 0xe0 then some ⟨2, 0xa0, 0xbf⟩
  else if c = 0xed then some ⟨2, 0x80, 0x9f⟩
  else if c ≤ 0xef then some ⟨2, 0x80, 0xbf⟩
  else if c = 0xf0 then some ⟨3, 0x90, 0xbf⟩
  else if c ≤ 0xf3 then some ⟨3, 0x80, 0xbf⟩
  else if c = 0xf4 then some ⟨3, 0x80, 0x8f⟩
  else none

def ustep (s : USt) (c : UInt8) : Option USt :=
  if 0 < s.left then
    if c < s.low ∨ s.high < c then none else some ⟨s.left - 1, 0x80, 0xbf⟩
  else if c < 0x80 then some s
  else ulead c

def urun : USt → Bytes → Option USt
  | s, [] => some s
  | s, c :: r => (ustep s c).bind (fun s' => urun s' r)

def uok (s : USt) (d : Bytes) : Bool := ((urun s d).map (fun t => decide (t.left = 0))).getD false

theorem urun_append (s : USt) (x y : Bytes) :
    urun s (x ++ y) = (urun s x).bind (fun t => urun t y) := by
  induction x generalizing s with
  | nil => rfl
  | cons c r ih =>
    simp only [List.cons_append, urun]
    cases ustep s c with
    | none => rfl
    | some s' => exact ih s'

/-- ASCII octets leave a whole character whole. -/
theorem urun_ascii (s : USt) (x : Bytes) (hs : s.left = 0) (hx : ∀ c ∈ x, c < 0x80) :
    urun s x = some s := by
  induction x with
  | nil => rfl
  | cons c r ih =>
    simp only [urun, ustep, hs, Nat.lt_irrefl, ite_false]
    rw [ite_pos' (hx c (by simp)), Option.bind_some]
    exact ih (fun b hb => hx b (by simp [hb]))

/-- UInt8 comparisons and equalities as natural numbers, for `omega`. -/
macro "u8omega" : tactic =>
  `(tactic| (simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj,
    UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod, not_or, not_and, not_lt, not_le] at *; omega))

theorem range_iff (c lo hi : UInt8) :
    (!(decide (c < lo ∨ hi < c))) = (decide (lo ≤ c) && decide (c ≤ hi)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_or, UInt8.not_lt]

theorem uok_cons (s : USt) (c : UInt8) (r : Bytes) :
    uok s (c :: r) = match ustep s c with
      | some s' => uok s' r
      | none => false := by
  unfold uok
  simp only [urun]
  cases ustep s c <;> rfl

theorem uok_cont (lo hi c : UInt8) (k : Nat) (r : Bytes) :
    uok ⟨k + 1, lo, hi⟩ (c :: r) = ((decide (lo ≤ c) && decide (c ≤ hi)) && uok ⟨k, 0x80, 0xbf⟩ r) := by
  rw [uok_cons, ← range_iff]
  simp only [ustep, Nat.succ_pos, ite_true, Nat.add_sub_cancel]
  by_cases h : c < lo ∨ hi < c
  · simp [h]
  · simp [h]

theorem uok_left_nil (k : Nat) (lo hi : UInt8) : uok ⟨k + 1, lo, hi⟩ [] = false := by
  simp [uok, urun]

theorem uok_ascii (lo hi : UInt8) (b : UInt8) (r : Bytes) :
    uok ⟨0, lo, hi⟩ (b :: r) = if b < 0x80 then uok ⟨0, lo, hi⟩ r else
      match ulead b with
      | some s => uok s r
      | none => false := by
  rw [uok_cons]
  simp only [ustep, Nat.lt_irrefl, ite_false]
  by_cases h : b < 0x80
  · simp [h]
  · simp [h]

/-- What `validUtf8` asks of the octets after a lead octet that needs one,
two or three continuation octets. -/
def cont1 (r : Bytes) : Bool :=
  match r with
  | c :: r' => utf8Tail c && validUtf8 r'
  | _ => false

def cont2 (lo hi : UInt8) (r : Bytes) : Bool :=
  match r with
  | c :: d :: r' => (decide (lo ≤ c) && decide (c ≤ hi)) && utf8Tail d && validUtf8 r'
  | _ => false

def cont3 (lo hi : UInt8) (r : Bytes) : Bool :=
  match r with
  | c :: d :: e :: r' =>
    (decide (lo ≤ c) && decide (c ≤ hi)) && utf8Tail d && utf8Tail e && validUtf8 r'
  | _ => false

/-- After a lead octet that needs one continuation octet. -/
theorem uok_two (r : Bytes) (hv : ∀ x : Bytes, x.length < r.length → uok uwhole x = validUtf8 x) :
    uok ⟨1, 0x80, 0xbf⟩ r = cont1 r := by
  cases r with
  | nil => exact uok_left_nil 0 _ _
  | cons c r' =>
    rw [uok_cont]
    have := hv r' (by simp only [List.length_cons]; omega)
    unfold uwhole at this
    rw [this]
    try simp [cont1, utf8Tail]

/-- After a lead octet that needs two continuation octets. -/
theorem uok_three (lo hi : UInt8) (r : Bytes)
    (hv : ∀ x : Bytes, x.length < r.length → uok uwhole x = validUtf8 x) :
    uok ⟨2, lo, hi⟩ r = cont2 lo hi r := by
  match r with
  | [] => exact uok_left_nil 1 _ _
  | [c] => rw [uok_cont, uok_left_nil]; simp [cont2, cont3]
  | c :: d :: r' =>
    rw [uok_cont, uok_cont]
    have := hv r' (by simp only [List.length_cons]; omega)
    unfold uwhole at this
    rw [this]
    try simp [cont1, cont2, cont3, utf8Tail, Bool.and_assoc]

/-- After a lead octet that needs three continuation octets. -/
theorem uok_four (lo hi : UInt8) (r : Bytes)
    (hv : ∀ x : Bytes, x.length < r.length → uok uwhole x = validUtf8 x) :
    uok ⟨3, lo, hi⟩ r = cont3 lo hi r := by
  match r with
  | [] => exact uok_left_nil 2 _ _
  | [c] => rw [uok_cont, uok_left_nil]; simp [cont2, cont3]
  | [c, d] => rw [uok_cont, uok_cont, uok_left_nil]; simp [cont3]
  | c :: d :: e :: r' =>
    rw [uok_cont, uok_cont, uok_cont]
    have := hv r' (by simp only [List.length_cons]; omega)
    unfold uwhole at this
    rw [this]
    try simp [cont1, cont2, cont3, utf8Tail, Bool.and_assoc]

/-- UInt8 comparisons and equalities as natural numbers, for `omega`. -/
macro "u8omega" : tactic =>
  `(tactic| (simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod, not_or, not_and, Nat.not_lt, Nat.not_le] at *; omega))

/-- From a character boundary, UTF-8 is read whole exactly when it is valid. -/
theorem uok_eq (lo hi : UInt8) (d : Bytes) : uok ⟨0, lo, hi⟩ d = validUtf8 d := by
  generalize hk : d.length = k
  induction k using Nat.strong_induction_on generalizing lo hi d with
  | _ k ih =>
  cases d with
  | nil => rfl
  | cons b r =>
    have hr : r.length < k := by simp at hk; omega
    have hv : ∀ x : Bytes, x.length < r.length → uok uwhole x = validUtf8 x :=
      fun x hx => ih x.length (by omega) _ _ x rfl
    have h0 := ih r.length hr lo hi r rfl
    have h2 := uok_two r hv
    have h3 := fun lo hi => uok_three lo hi r hv
    have h4 := fun lo hi => uok_four lo hi r hv
    clear ih hv hk
    rw [uok_ascii, validUtf8.eq_def]
    dsimp only
    unfold ulead
    have hb := b.toNat_lt
    by_cases cA : b.toNat < 0x80
    · have f1 : b < 0x80 := by u8omega
      have f2 : b ≤ 0x7F := by u8omega
      simp only [f1, f2, ↓reduceIte]
      exact h0
    have f1 : ¬ b < 0x80 := by u8omega
    have f2 : ¬ b ≤ 0x7F := by u8omega
    simp only [f1, f2, ↓reduceIte]
    by_cases cB : b.toNat < 0xc2
    · have g1 : b < 0xc2 := by u8omega
      have g2 : ¬ 0xC2 ≤ b := by u8omega
      have g3 : b ≠ 0xE0 := by u8omega
      have g4 : ¬ 0xE1 ≤ b := by u8omega
      have g5 : ¬ 0xEE ≤ b := by u8omega
      have g6 : b ≠ 0xED := by u8omega
      have g7 : b ≠ 0xF0 := by u8omega
      have g8 : ¬ 0xF1 ≤ b := by u8omega
      have g9 : b ≠ 0xF4 := by u8omega
      simp only [g1, g2, g3, g4, g5, g6, g7, g8, g9, decide_false, Bool.false_and,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have g1 : ¬ b < 0xc2 := by u8omega
    have g2 : 0xC2 ≤ b := by u8omega
    simp only [g1, g2, decide_true, Bool.true_and, ↓reduceIte]
    by_cases cC : b.toNat ≤ 0xdf
    · have k1 : b ≤ 0xdf := by u8omega
      simp only [k1, decide_true, ↓reduceIte]
      exact h2
    have k1 : ¬ b ≤ 0xdf := by u8omega
    simp only [k1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases cD : b.toNat = 0xe0
    · have : b = 0xe0 := by u8omega
      subst this
      simp only [↓reduceIte]
      exact h3 _ _
    have k2 : b ≠ 0xe0 := by u8omega
    simp only [k2, ↓reduceIte]
    by_cases cE : b.toNat = 0xed
    · have : b = 0xed := by u8omega
      subst this
      simp only [↓reduceIte, decide_true, decide_false, Bool.true_and, Bool.and_false,
        Bool.or_false, Bool.false_eq_true]
      exact h3 _ _
    have k3 : b ≠ 0xed := by u8omega
    simp only [k3, ↓reduceIte]
    by_cases cF : b.toNat ≤ 0xef
    · have k4 : b ≤ 0xef := by u8omega
      have k5 : 0xE1 ≤ b := by u8omega
      simp only [k4, k5, decide_true, Bool.true_and, ↓reduceIte]
      by_cases cF1 : b.toNat ≤ 0xec
      · have k6 : b ≤ 0xEC := by u8omega
        simp only [k6, decide_true, Bool.true_or, ↓reduceIte]
        exact h3 _ _
      · have k6 : ¬ b ≤ 0xEC := by u8omega
        have k7 : 0xEE ≤ b := by u8omega
        have k8 : b ≤ 0xEF := by u8omega
        simp only [k6, k7, k8, decide_true, decide_false, Bool.false_or, Bool.and_true,
          ↓reduceIte]
        exact h3 _ _
    have k4 : ¬ b ≤ 0xef := by u8omega
    have k5 : ¬ b ≤ 0xEC := by u8omega
    simp only [k4, k5, decide_false, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte]
    by_cases cG : b.toNat = 0xf0
    · have : b = 0xf0 := by u8omega
      subst this
      simp only [↓reduceIte]
      exact h4 _ _
    have k6 : b ≠ 0xf0 := by u8omega
    simp only [k6, ↓reduceIte]
    have k7 : 0xF1 ≤ b := by u8omega
    simp only [k7, decide_true, Bool.true_and]
    by_cases cH : b.toNat ≤ 0xf3
    · have k8 : b ≤ 0xf3 := by u8omega
      simp only [k8, decide_true, ↓reduceIte]
      exact h4 _ _
    have k8 : ¬ b ≤ 0xf3 := by u8omega
    simp only [k8, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases cI : b.toNat = 0xf4
    · have : b = 0xf4 := by u8omega
      subst this
      simp only [↓reduceIte]
      exact h4 _ _
    have k9 : b ≠ 0xf4 := by u8omega
    simp only [k9, ↓reduceIte]

/-- UTF-8 text is read whole exactly when it is valid. -/
theorem utf8Ok_eq (d : Bytes) : uok uwhole d = validUtf8 d := uok_eq _ _ d

end SshTextFacts
