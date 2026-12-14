import Http1Reference.Ip

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## Runs of one class -/

/-- A run of the class followed by the end or by an octet outside it is what
`takeWhile` and `dropWhile` split off. -/
theorem span_exact {p : Byte → Bool} {rest : Bytes} (hrest : ∀ x r, rest = x :: r → p x = false)
    (a : Bytes) (h : a.all p = true) :
    (a ++ rest).takeWhile p = a ∧ (a ++ rest).dropWhile p = rest :=
  takeWhile_dropWhile_append p rest hrest a h

/-- An octet outside the class ends the run that `takeWhile` and `dropWhile` read. -/
theorem span_append_stop {p : Byte → Bool} (a : Bytes) {x : Byte} {t : Bytes} (hx : p x = false) :
    (a ++ x :: t).takeWhile p = a.takeWhile p ∧
      (a ++ x :: t).dropWhile p = a.dropWhile p ++ x :: t := by
  have e : a ++ x :: t = a.takeWhile p ++ (a.dropWhile p ++ x :: t) := by
    rw [← List.append_assoc, List.takeWhile_append_dropWhile]
  have hstop : ∀ y r, a.dropWhile p ++ x :: t = y :: r → p y = false := by
    intro y r hr
    cases hd : a.dropWhile p with
    | nil =>
      rw [hd] at hr
      cases hr
      exact hx
    | cons z zs =>
      rw [hd] at hr
      cases hr
      exact dropWhile_head p a _ _ hd
  have h := span_exact hstop (a.takeWhile p) (takeWhile_all p a)
  rw [← e] at h
  exact h

theorem decSt_snoc (g : Bytes) (x : Byte) : decSt (g ++ [x]) = (decSt g).push x := by
  simp [decSt, List.foldl_append]

theorem foldl_push_bad : ∀ l : Bytes, l.foldl DecSt.push .bad = .bad
  | [] => rfl
  | _ :: l => foldl_push_bad l

theorem decSt_append_bad {a : Bytes} (h : decSt a = .bad) (b : Bytes) : decSt (a ++ b) = .bad := by
  unfold decSt at h ⊢
  rw [List.foldl_append, h]
  exact foldl_push_bad b

theorem decOctetB_iff (g : Bytes) : decOctetB g = true ↔ decOctet g := by
  constructor
  · intro h
    match g, h with
    | [a], h => exact Or.inl ⟨a, rfl, h⟩
    | [a, b], h =>
      simp only [decOctetB] at h
      rw [Bool.and_eq_true] at h
      exact Or.inr (Or.inl ⟨[a], [b], rfl, ⟨a, rfl, h.1⟩, ⟨b, rfl, h.2⟩⟩)
    | [a, b, c], h =>
      simp only [decOctetB, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, hb⟩, hc⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨[0x31], [b, c], rfl, rfl, [b], [c], rfl, ⟨b, rfl, hb⟩,
          [c], [], rfl, ⟨c, rfl, hc⟩, rfl⟩))
      · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, hb⟩, hc⟩ := h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨[0x32], [b, c], rfl, rfl, [b], [c], rfl,
          ⟨b, rfl, hb⟩, [c], [], rfl, ⟨c, rfl, hc⟩, rfl⟩)))
      · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hc⟩ := h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨[0x32, 0x35], [c], rfl, rfl,
          ⟨c, rfl, hc⟩⟩))))
  · rintro (⟨a, rfl, ha⟩ | ⟨_, _, rfl, ⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩⟩ |
      ⟨_, _, rfl, h1, _, _, rfl, ⟨b, rfl, hb⟩, _, _, rfl, ⟨c, rfl, hc⟩, hn⟩ |
      ⟨_, _, rfl, h2, _, _, rfl, ⟨b, rfl, hb⟩, _, _, rfl, ⟨c, rfl, hc⟩, hn⟩ |
      ⟨_, _, rfl, h25, ⟨c, rfl, hc⟩⟩ | h)
    · exact ha
    · show ((0x31 ≤ a && a ≤ 0x39) && isDigit b) = true
      rw [Bool.and_eq_true]
      exact ⟨ha, hb⟩
    · cases h1
      cases hn
      show decOctetB [0x31, b, c] = true
      simp [decOctetB, hb, hc]
    · cases h2
      cases hn
      show decOctetB [0x32, b, c] = true
      have hb' : (0x30 ≤ b && b ≤ 0x34) = true := hb
      simp only [decOctetB, Bool.or_eq_true]
      exact Or.inl (Or.inr (by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨rfl, hb'⟩, hc⟩))
    · cases h25
      show decOctetB [0x32, 0x35, c] = true
      have hc' : (0x30 ≤ c && c ≤ 0x35) = true := hc
      simp only [decOctetB, Bool.or_eq_true]
      exact Or.inr (by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨rfl, rfl⟩, hc'⟩)
    · exact h.elim

theorem push_empty (x : Byte) :
    DecSt.empty.push x = if isDigit x then .ok (digitVal x) else .bad := rfl

theorem push_ok (v : Nat) (x : Byte) :
    (DecSt.ok v).push x =
      if isDigit x = true ∧ v ≠ 0 ∧ v * 10 + digitVal x ≤ 255 then .ok (v * 10 + digitVal x)
      else .bad := by
  simp [DecSt.push, and_assoc]

theorem push_bad (x : Byte) : DecSt.bad.push x = .bad := rfl

theorem push_not_digit (d : DecSt) {x : Byte} (hx : isDigit x = false) : d.push x = .bad := by
  cases d <;> simp [DecSt.push, hx]

theorem decSt_isOk1 (a : Byte) : (decSt [a]).isOk = true ↔ decOctetB [a] = true := by
  show (DecSt.empty.push a).isOk = true ↔ isDigit a = true
  rw [push_empty]
  split <;> simp_all [DecSt.isOk]

theorem decSt_isOk2 (a b : Byte) : (decSt [a, b]).isOk = true ↔ decOctetB [a, b] = true := by
  show ((DecSt.empty.push a).push b).isOk = true ↔ _
  rw [push_empty]
  split
  · rw [push_ok]
    split <;>
      simp_all [DecSt.isOk, decOctetB, isDigit, digitVal, UInt8.le_iff_toNat_le] <;> omega
  · simp_all [push_bad, DecSt.isOk, decOctetB, isDigit, UInt8.le_iff_toNat_le]
    omega

theorem decSt_isOk3 (a b c : Byte) :
    (decSt [a, b, c]).isOk = true ↔ decOctetB [a, b, c] = true := by
  show (((DecSt.empty.push a).push b).push c).isOk = true ↔ _
  rw [push_empty]
  split
  · rw [push_ok]
    split
    · rw [push_ok]
      split <;>
        simp_all [DecSt.isOk, decOctetB, isDigit, digitVal, UInt8.le_iff_toNat_le,
          ← UInt8.toNat_inj] <;> omega
    · simp_all [push_bad, DecSt.isOk, decOctetB, isDigit, digitVal, UInt8.le_iff_toNat_le,
        ← UInt8.toNat_inj]
      omega
  · simp_all [push_bad, DecSt.isOk, decOctetB, isDigit, UInt8.le_iff_toNat_le,
      ← UInt8.toNat_inj]
    omega

theorem decSt_bad4 (a b c d : Byte) :
    (((DecSt.empty.push a).push b).push c).push d = .bad := by
  rw [push_empty]
  split
  · rw [push_ok]
    split
    · rw [push_ok]
      split
      · rw [push_ok]
        split
        · simp_all [isDigit, digitVal, UInt8.le_iff_toNat_le]
          omega
        · rfl
      · rfl
    · rfl
  · rfl

/-- The reading of a string is a dec-octet exactly when the string is one. -/
theorem decSt_isOk_iff (g : Bytes) : (decSt g).isOk = true ↔ decOctet g := by
  rw [← decOctetB_iff]
  match g with
  | [] => simp [decSt, DecSt.isOk, decOctetB]
  | [a] => exact decSt_isOk1 a
  | [a, b] => exact decSt_isOk2 a b
  | [a, b, c] => exact decSt_isOk3 a b c
  | a :: b :: c :: d :: r =>
    have h : decSt (a :: b :: c :: d :: r) = .bad := by
      show List.foldl DecSt.push ((((DecSt.empty.push a).push b).push c).push d) r = .bad
      rw [decSt_bad4]
      exact foldl_push_bad r
    rw [h]
    simp [DecSt.isOk, decOctetB]

/-- A dec-octet holds only digits. -/
theorem decOctet_digits {o : Bytes} (h : decOctet o) : ∀ x ∈ o, isDigit x = true := by
  intro x hx
  cases hd : isDigit x with
  | true => rfl
  | false =>
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
    have hbad : decSt (a ++ x :: b) = .bad := by
      have e : a ++ x :: b = (a ++ [x]) ++ b := by simp
      rw [e]
      exact decSt_append_bad (by rw [decSt_snoc]; exact push_not_digit _ hd) b
    have hok := (decSt_isOk_iff _).mpr h
    rw [hbad] at hok
    cases hok

theorem v4_step_dot_ok (k v : Nat) : v4.step ⟨k + 1, .ok v⟩ bDot = some ⟨k, .empty⟩ := by
  simp [v4]

theorem v4_step_dot_none (k : Nat) (d : DecSt) (h : ∀ v k', ¬(d = .ok v ∧ k = k' + 1)) :
    v4.step ⟨k, d⟩ bDot = none := by
  cases d with
  | ok v =>
    cases k with
    | zero => simp [v4]
    | succ k => exact absurd ⟨rfl, rfl⟩ (h v k)
  | empty => simp [v4]
  | bad => simp [v4]

theorem v4_step_other (k : Nat) (d : DecSt) {x : Byte} (hx : x ≠ bDot) (hp : d.push x ≠ .bad) :
    v4.step ⟨k, d⟩ x = some ⟨k, d.push x⟩ := by
  have hx' : (x == bDot) = false := by simpa using hx
  show (if (x == bDot) = true then _ else
    (match d.push x with
     | .bad => none
     | d' => some (⟨k, d'⟩ : V4St))) = _
  rw [hx']
  cases h : d.push x with
  | bad => exact absurd h hp
  | empty => rfl
  | ok v => rfl

theorem v4_step_other_bad (k : Nat) (d : DecSt) {x : Byte} (hx : x ≠ bDot) (hp : d.push x = .bad) :
    v4.step ⟨k, d⟩ x = none := by
  simp [v4, hx, hp]

theorem dotOctets_head {k : Nat} {x : Byte} {r : Bytes} (h : DotOctets k (x :: r)) : x = bDot := by
  cases k with
  | zero => cases h
  | succ k =>
    obtain ⟨o, t', he, _⟩ := h
    exact (List.cons.inj he).1

theorem decOctet_no_dot {g : Bytes} (h : decOctet g) : bDot ∉ g := by
  intro hm
  have := decOctet_digits h bDot hm
  revert this
  decide

/-- From a state that has read the digits `g` of a dec-octet, the machine accepts
the rest of that dec-octet followed by the remaining "." dec-octet. -/
theorem v4_accepts : ∀ (s : Bytes) (k : Nat) (g : Bytes),
    v4.accepts ⟨k, decSt g⟩ s = true ↔
      ∃ g' tail, s = g' ++ tail ∧ decOctet (g ++ g') ∧ DotOctets k tail := by
  intro s
  induction s with
  | nil =>
    intro k g
    rw [Machine.accepts_nil]
    constructor
    · intro h
      have h' : (k == 0 && (decSt g).isOk) = true := h
      rw [Bool.and_eq_true, beq_iff_eq] at h'
      obtain ⟨rfl, hok⟩ := h'
      exact ⟨[], [], rfl, by simpa using (decSt_isOk_iff g).mp hok, rfl⟩
    · rintro ⟨g', tail, he, hd, ht⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
      have hk : k = 0 := by
        cases k with
        | zero => rfl
        | succ k =>
          obtain ⟨o, t', h, _⟩ := ht
          cases h
      subst hk
      simp only [List.append_nil] at hd
      show ((0 : Nat) == 0 && (decSt g).isOk) = true
      rw [(decSt_isOk_iff g).mpr hd]
      rfl
  | cons x r ih =>
    intro k g
    by_cases hx : x = bDot
    · subst hx
      constructor
      · intro h
        cases hd : decSt g with
        | ok v =>
          cases k with
          | succ k =>
            have hst : v4.step ⟨k + 1, decSt g⟩ bDot = some ⟨k, decSt []⟩ := by
              rw [hd]
              exact v4_step_dot_ok k v
            rw [v4.accepts_cons_some hst] at h
            obtain ⟨g', tail, rfl, hg', ht⟩ := (ih k []).mp h
            refine ⟨[], bDot :: (g' ++ tail), rfl, ?_, g', tail, rfl, by simpa using hg', ht⟩
            have hok : (decSt g).isOk = true := by rw [hd]; rfl
            simpa using (decSt_isOk_iff g).mp hok
          | zero =>
            have hst : v4.step ⟨0, decSt g⟩ bDot = none :=
              v4_step_dot_none 0 _ (fun v k' hh => by cases hh.2)
            rw [v4.accepts_cons_none hst] at h
            cases h
        | empty =>
          have hst : v4.step ⟨k, decSt g⟩ bDot = none :=
            v4_step_dot_none k _ (fun v k' hh => by rw [hd] at hh; cases hh.1)
          rw [v4.accepts_cons_none hst] at h
          cases h
        | bad =>
          have hst : v4.step ⟨k, decSt g⟩ bDot = none :=
            v4_step_dot_none k _ (fun v k' hh => by rw [hd] at hh; cases hh.1)
          rw [v4.accepts_cons_none hst] at h
          cases h
      · rintro ⟨g', tail, he, hg, ht⟩
        cases g' with
        | cons y g3 =>
          have hy : bDot = y := (List.cons.inj he).1
          subst hy
          exact absurd (List.mem_append_right g (List.mem_cons_self ..)) (decOctet_no_dot hg)
        | nil =>
          have he' : tail = bDot :: r := he.symm
          subst he'
          simp only [List.append_nil] at hg
          cases k with
          | zero => cases ht
          | succ k =>
            obtain ⟨o, t', he2, ho, ht'⟩ := ht
            have hr : r = o ++ t' := (List.cons.inj he2).2
            have hok := (decSt_isOk_iff g).mpr hg
            cases hd : decSt g with
            | ok v =>
              rw [v4.accepts_cons_some (v4_step_dot_ok k v)]
              exact (ih k []).mpr ⟨o, t', hr, by simpa using ho, ht'⟩
            | empty => rw [hd] at hok; cases hok
            | bad => rw [hd] at hok; cases hok
    · have hnodot : ∀ (g' tail : Bytes), x :: r = g' ++ tail → DotOctets k tail →
          ∃ g3, g' = x :: g3 ∧ r = g3 ++ tail := by
        intro g' tail he ht
        cases g' with
        | nil =>
          have he' : tail = x :: r := he.symm
          subst he'
          exact absurd (dotOctets_head ht) hx
        | cons y g3 =>
          obtain ⟨h1, h2⟩ := List.cons.inj he
          exact ⟨g3, by rw [h1], h2⟩
      by_cases hp : (decSt g).push x = .bad
      · rw [v4.accepts_cons_none (v4_step_other_bad k _ hx hp)]
        constructor
        · intro h
          cases h
        · rintro ⟨g', tail, he, hg, ht⟩
          obtain ⟨g3, rfl, _⟩ := hnodot g' tail he ht
          have hbad : decSt (g ++ x :: g3) = .bad := by
            have e : g ++ x :: g3 = (g ++ [x]) ++ g3 := by simp
            rw [e]
            exact decSt_append_bad (by rw [decSt_snoc]; exact hp) g3
          have hok := (decSt_isOk_iff _).mpr hg
          rw [hbad] at hok
          cases hok
      · have hst : v4.step ⟨k, decSt g⟩ x = some ⟨k, decSt (g ++ [x])⟩ := by
          rw [decSt_snoc]
          exact v4_step_other k _ hx hp
        rw [v4.accepts_cons_some hst, ih k (g ++ [x])]
        constructor
        · rintro ⟨g', tail, rfl, hg, ht⟩
          exact ⟨x :: g', tail, rfl, by simpa using hg, ht⟩
        · rintro ⟨g', tail, he, hg, ht⟩
          obtain ⟨g3, rfl, hr⟩ := hnodot g' tail he ht
          exact ⟨g3, tail, hr, by simpa using hg, ht⟩

theorem ipv4address_iff (s : Bytes) :
    ipv4address s ↔ ∃ o tail, s = o ++ tail ∧ decOctet o ∧ DotOctets 3 tail := by
  constructor
  · rintro ⟨o1, _, rfl, h1, _, _, rfl, d1, o2, _, rfl, h2, _, _, rfl, d2, o3, _, rfl, h3, _, _,
      rfl, d3, o4, _, rfl, h4, hn⟩
    cases d1
    cases d2
    cases d3
    cases hn
    exact ⟨o1, _, rfl, h1, o2, _, rfl, h2, o3, _, rfl, h3, o4, [], rfl, h4, rfl⟩
  · rintro ⟨o1, _, rfl, h1, o2, _, rfl, h2, o3, _, rfl, h3, o4, _, rfl, h4, hn⟩
    cases hn
    exact ⟨o1, _, rfl, h1, [bDot], _, rfl, rfl, o2, _, rfl, h2, [bDot], _, rfl, rfl, o3, _, rfl,
      h3, [bDot], _, rfl, rfl, o4, [], rfl, h4, rfl⟩

theorem ipv4B_iff (s : Bytes) : ipv4B s = true ↔ ipv4address s := by
  rw [ipv4address_iff]
  have h := v4_accepts s 3 []
  simp only [List.nil_append] at h
  exact h

theorem dotOctets_chars : ∀ (k : Nat) (t : Bytes), DotOctets k t →
    t.all (fun x => isDigit x || x == bDot) = true
  | 0, _, h => by cases h; rfl
  | k + 1, _, ⟨o, t', he, ho, ht⟩ => by
    subst he
    have h1 : o.all (fun x => isDigit x || x == bDot) = true := by
      rw [List.all_eq_true]
      intro x hx
      simp [decOctet_digits ho x hx]
    simp [h1, dotOctets_chars k t' ht]

/-- An IPv4address is also a reg-name: its octets are digits and ".". -/
theorem ipv4_regName {s : Bytes} (h : ipv4address s) : regName s := by
  obtain ⟨o, tail, rfl, ho, ht⟩ := (ipv4address_iff s).mp h
  have h1 : o.all (fun x => isDigit x || x == bDot) = true := by
    rw [List.all_eq_true]
    intro x hx
    simp [decOctet_digits ho x hx]
  have hall : (o ++ tail).all (fun x => isDigit x || x == bDot) = true := by
    simp [h1, dotOctets_chars 3 tail ht]
  refine (regNameB_iff _).mp (pctAll_of_all ?_ _ hall)
  intro x hx
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with hx | rfl
  · simp [isRegChar, isUnreserved, hx]
  · decide

theorem lowerByte_v (x : Byte) : lowerByte x = 0x76 ↔ (x = 0x76 ∨ x = 0x56) := by
  unfold lowerByte
  simp only [← UInt8.toNat_inj, UInt8.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq]
  split <;> simp [UInt8.toNat_add] at * <;> omega

/-- The case-insensitive literal "v" is the octet "v" or "V". -/
theorem litCI_v (x : Bytes) :
    litCI (str "v") x ↔ ∃ v, x = [v] ∧ (v == 0x76 || v == 0x56) = true := by
  have hv : lowerBytes (str "v") = [0x76] := by decide
  show (lowerBytes x == lowerBytes (str "v")) = true ↔ _
  rw [hv, beq_iff_eq]
  constructor
  · intro h
    cases x with
    | nil => cases h
    | cons v t =>
      cases t with
      | cons _ _ => cases (List.cons.inj h).2
      | nil => exact ⟨v, rfl, by simpa using (lowerByte_v v).mp (List.cons.inj h).1⟩
  · rintro ⟨v, rfl, hv'⟩
    show [lowerByte v] = [0x76]
    rw [(lowerByte_v v).mpr (by simpa using hv')]

theorem isEmpty_false {l : Bytes} (h : l.isEmpty = false) : l ≠ [] := by
  rintro rfl
  cases h

theorem ipvFuture_iff (s : Bytes) :
    ipvFuture s ↔ ∃ v hx t, s = v :: (hx ++ bDot :: t) ∧ (v == 0x76 || v == 0x56) = true ∧
      hx ≠ [] ∧ hx.all isHexdig = true ∧ t ≠ [] ∧ t.all isIpvFutureChar = true := by
  constructor
  · rintro ⟨x, _, rfl, hx, hxs, _, rfl, hh, _, _, rfl, hd, t, _, rfl, ht, hn⟩
    obtain ⟨v, rfl, hv⟩ := (litCI_v x).mp hx
    cases hd
    cases hn
    obtain ⟨hl1, ha1⟩ := (repMin_oneOf_iff _ 1 hxs).mp hh
    obtain ⟨hl2, ha2⟩ := (repMin_oneOf_iff _ 1 t).mp ht
    refine ⟨v, hxs, t, by simp, hv, ?_, ha1, ?_, ha2⟩
    · rintro rfl
      simp at hl1
    · rintro rfl
      simp at hl2
  · rintro ⟨v, hxs, t, rfl, hv, hne1, ha1, hne2, ha2⟩
    have hl1 : 1 ≤ hxs.length := by
      cases hxs with
      | nil => exact absurd rfl hne1
      | cons _ _ => simp
    have hl2 : 1 ≤ t.length := by
      cases t with
      | nil => exact absurd rfl hne2
      | cons _ _ => simp
    exact ⟨[v], _, rfl, (litCI_v _).mpr ⟨v, rfl, hv⟩, hxs, _, rfl,
      (repMin_oneOf_iff _ 1 hxs).mpr ⟨hl1, ha1⟩, [bDot], _, rfl, rfl, t, [], by simp,
      (repMin_oneOf_iff _ 1 t).mpr ⟨hl2, ha2⟩, rfl⟩

theorem scanIpvFuture_sound {s a rest : Bytes} (h : scanIpvFuture s = some (a, rest)) :
    s = a ++ rest ∧ ipvFuture a := by
  cases s with
  | nil => simp [scanIpvFuture] at h
  | cons v r =>
    by_cases hv : (v == 0x76 || v == 0x56) = true
    · cases hdw : r.dropWhile isHexdig with
      | nil => simp [scanIpvFuture, hv, hdw] at h
      | cons d r2 =>
        by_cases hc : (d == bDot && !(r.takeWhile isHexdig).isEmpty &&
            !(r2.takeWhile isIpvFutureChar).isEmpty) = true
        · simp only [scanIpvFuture, hv, hdw, hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨rfl, hA⟩, hB⟩ := hc
          have e1 := List.takeWhile_append_dropWhile (p := isHexdig) (l := r)
          rw [hdw] at e1
          have e2 := List.takeWhile_append_dropWhile (p := isIpvFutureChar) (l := r2)
          have e : r = r.takeWhile isHexdig ++
              bDot :: (r2.takeWhile isIpvFutureChar ++ r2.dropWhile isIpvFutureChar) := by
            rw [e2]
            exact e1.symm
          refine ⟨?_, (ipvFuture_iff _).mpr ⟨v, _, _, rfl, hv, isEmpty_false hA,
            takeWhile_all _ _, isEmpty_false hB, takeWhile_all _ _⟩⟩
          simp only [List.cons_append, List.append_assoc]
          exact congrArg (v :: ·) e
        · simp [scanIpvFuture, hv, hdw, hc] at h
    · simp [scanIpvFuture, hv] at h

theorem scanIpvFuture_complete {a rest : Bytes} (ha : ipvFuture a)
    (hrest : ∀ x r, rest = x :: r → isIpvFutureChar x = false) :
    scanIpvFuture (a ++ rest) = some (a, rest) := by
  obtain ⟨v, hx, t, rfl, hv, hne1, ha1, hne2, ha2⟩ := (ipvFuture_iff a).mp ha
  have s1 := span_exact (p := isHexdig) (rest := bDot :: (t ++ rest))
    (by intro x r h; cases h; decide) hx ha1
  have s2 := span_exact hrest t ha2
  have e : (v :: (hx ++ bDot :: t)) ++ rest = v :: (hx ++ bDot :: (t ++ rest)) := by simp
  rw [e]
  cases hx with
  | nil => exact absurd rfl hne1
  | cons h0 hx' =>
    cases t with
    | nil => exact absurd rfl hne2
    | cons t0 t' =>
      simp only [scanIpvFuture, hv, ite_true, s1.1, s1.2, s2.1, s2.2]
      simp

theorem ipvFutureB_iff (s : Bytes) : ipvFutureB s = true ↔ ipvFuture s := by
  constructor
  · intro h
    unfold ipvFutureB at h
    cases hs : scanIpvFuture s with
    | none => simp [hs] at h
    | some q =>
      obtain ⟨a, rest⟩ := q
      cases rest with
      | cons _ _ => simp [hs] at h
      | nil =>
        obtain ⟨e, ha⟩ := scanIpvFuture_sound hs
        rw [e]
        simpa using ha
  · intro h
    have := scanIpvFuture_complete (rest := []) h (fun x r hr => by cases hr)
    simp only [List.append_nil] at this
    simp [ipvFutureB, this]

/-- No state reads an octet outside hex digits, ":" and ".". -/
theorem v6_step_none {x : Byte} (hx : isV6Char x = false) (st : V6) : v6.step st x = none := by
  simp only [isV6Char, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have hdig : isDigit x = false := by
    cases hd : isDigit x with
    | false => rfl
    | true => simp [isHexdig, hd] at h1
  cases st with
  | v4 c dc st =>
    obtain ⟨k, d⟩ := st
    show (v4.step ⟨k, d⟩ x).map (V6.v4 c dc) = none
    rw [v4_step_other_bad k d h3 (push_not_digit d hdig)]
    rfl
  | start => simp [v6, h1, h2]
  | colon => simp [v6, h2]
  | sep c dc => simp [v6, h1, h2]
  | dcolon c => simp [v6, h1]
  | group c dc n d => simp [v6, h1, h2, h3]

theorem str_colons : str "::" = [bColon, bColon] := by decide

theorem h16_iff (g : Bytes) :
    h16 g ↔ 1 ≤ g.length ∧ g.length ≤ 4 ∧ g.all isHexdig = true :=
  repRange_oneOf_iff isHexdig 1 4 g

theorem h16c_of {g : Bytes} (hg : h16 g) : h16c (g ++ [bColon]) := ⟨g, [bColon], rfl, hg, rfl⟩

theorem rep_snoc {p : Lang} {b : Bytes} (hb : p b) :
    ∀ (n : Nat) (a : Bytes), rep n p a → rep (n + 1) p (a ++ b)
  | 0, a, h => by
    cases h
    exact ⟨b, [], by simp, hb, rfl⟩
  | n + 1, _, ⟨a1, a2, he, h1, h2⟩ => by
    subst he
    exact ⟨a1, a2 ++ b, by simp, h1, rep_snoc hb n a2 h2⟩

theorem rep_unsnoc {p : Lang} :
    ∀ (n : Nat) (x : Bytes), rep (n + 1) p x → ∃ a b, x = a ++ b ∧ rep n p a ∧ p b
  | 0, _, ⟨b, _, he, hb, hn⟩ => by
    cases hn
    subst he
    exact ⟨[], b, by simp, rfl, hb⟩
  | n + 1, _, ⟨a1, r, he, h1, hr⟩ => by
    subst he
    obtain ⟨a, b, rfl, ha, hb⟩ := rep_unsnoc n r hr
    exact ⟨a1 ++ a, b, by simp, ⟨a1, a, rfl, h1, ha⟩, hb⟩

theorem cats2 {a b : Lang} {p q : Bytes} (ha : a p) (hb : b q) : cats [a, b] (p ++ (q ++ [])) :=
  ⟨p, _, rfl, ha, q, [], rfl, hb, rfl⟩

theorem cats3 {a b c : Lang} {p q z : Bytes} (ha : a p) (hb : b q) (hc : c z) :
    cats [a, b, c] (p ++ (q ++ z)) :=
  ⟨p, _, rfl, ha, q, _, rfl, hb, z, [], (List.append_nil z).symm, hc, rfl⟩

theorem cats4 {a b c d : Lang} {p q z w : Bytes} (ha : a p) (hb : b q) (hc : c z) (hd : d w) :
    cats [a, b, c, d] (p ++ (q ++ (z ++ w))) :=
  ⟨p, _, rfl, ha, q, _, rfl, hb, z, _, rfl, hc, w, [], (List.append_nil w).symm, hd, rfl⟩

theorem cats2_inv {a b : Lang} {s : Bytes} (h : cats [a, b] s) :
    ∃ p q, s = p ++ q ∧ a p ∧ b q := by
  obtain ⟨p, _, rfl, ha, q, _, rfl, hb, hn⟩ := h
  cases hn
  exact ⟨p, q, by simp, ha, hb⟩

theorem cats3_inv {a b c : Lang} {s : Bytes} (h : cats [a, b, c] s) :
    ∃ p q z, s = p ++ (q ++ z) ∧ a p ∧ b q ∧ c z := by
  obtain ⟨p, _, rfl, ha, q, _, rfl, hb, z, _, rfl, hc, hn⟩ := h
  cases hn
  exact ⟨p, q, z, by simp, ha, hb, hc⟩

theorem cats4_inv {a b c d : Lang} {s : Bytes} (h : cats [a, b, c, d] s) :
    ∃ p q z w, s = p ++ (q ++ (z ++ w)) ∧ a p ∧ b q ∧ c z ∧ d w := by
  obtain ⟨p, _, rfl, ha, q, _, rfl, hb, z, _, rfl, hc, w, _, rfl, hd, hn⟩ := h
  cases hn
  exact ⟨p, q, z, w, by simp, ha, hb, hc, hd⟩

/-- ls32 is two groups. -/
theorem tail_ls32 {y : Bytes} (h : ls32 y) : V6Tail 2 y := by
  rcases h with h | hv
  · obtain ⟨g1, q, g2, rfl, h1, hq, h2⟩ := cats3_inv h
    cases hq
    exact V6Tail.cons h1 (V6Tail.last h2)
  · exact V6Tail.v4 hv

theorem ls32_of {g1 g2 : Bytes} (h1 : h16 g1) (h2 : h16 g2) : ls32 (g1 ++ bColon :: g2) :=
  Or.inl (cats3 (q := [bColon]) h1 rfl h2)

/-- `n` times `h16 ":"` before groups adds `n` groups. -/
theorem tail_rep {k : Nat} {y : Bytes} (hy : V6Tail k y) :
    ∀ (n : Nat) (x : Bytes), rep n h16c x → V6Tail (k + n) (x ++ y)
  | 0, _, h => by
    cases h
    exact hy
  | n + 1, _, ⟨a, b, he, ⟨g, c, hga, hg, hc⟩, hb⟩ => by
    subst he
    subst hga
    cases hc
    have e : (g ++ [bColon] ++ b) ++ y = g ++ bColon :: (b ++ y) := by simp
    rw [e]
    exact V6Tail.cons hg (tail_rep hy n b hb)

/-- Groups are one `h16`, or some `h16 ":"` and an ls32. -/
theorem tail_inv {k : Nat} {s : Bytes} (h : V6Tail k s) :
    (k = 1 ∧ h16 s) ∨ ∃ m x y, k = m + 2 ∧ s = x ++ y ∧ rep m h16c x ∧ ls32 y := by
  induction h with
  | last hg => exact Or.inl ⟨rfl, hg⟩
  | v4 hv => exact Or.inr ⟨0, [], _, rfl, rfl, rfl, Or.inr hv⟩
  | @cons g r n hg _ ih =>
    rcases ih with ⟨rfl, hr⟩ | ⟨m, x, y, rfl, rfl, hx, hy⟩
    · exact Or.inr ⟨0, [], _, rfl, rfl, rfl, ls32_of hg hr⟩
    · exact Or.inr ⟨m + 1, g ++ [bColon] ++ x, y, rfl, by simp, ⟨g ++ [bColon], x, rfl, h16c_of hg, hx⟩,
        hy⟩

/-- `x` then the second ":" then `post` is `p`, "::" and `post`. -/
theorem glue {x p : Bytes} (he : x ++ [bColon] = p ++ str "::") (post : Bytes) :
    x ++ bColon :: post = p ++ (str "::" ++ post) := by
  rw [← List.append_assoc, ← he]
  simp

theorem nf_of_parts {j k : Nat} {x p post : Bytes} (hj : V6Pre j x)
    (he : x ++ [bColon] = p ++ str "::") (hp : V6Post k post) (hb : j + k ≤ 7) :
    V6NF (p ++ (str "::" ++ post)) :=
  Or.inr ⟨j, x, post, k, (glue he post).symm, hj, hp, hb⟩

theorem pre_of_h16pre {i : Nat} {p : Bytes} (h : h16pre i p) :
    ∃ j x, j ≤ i + 1 ∧ V6Pre j x ∧ x ++ [bColon] = p ++ str "::" := by
  rcases h with h | ⟨y, g, rfl, ⟨n, _, hn, hy⟩, hg⟩
  · cases h
    exact ⟨0, [bColon], by omega, Or.inl ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨n + 1, y ++ (g ++ [bColon]), by omega, Or.inr ⟨by omega, rep_snoc (h16c_of hg) n y hy⟩,
      by simp [str_colons]⟩

theorem pre_of_opt {p : Bytes} (h : opt h16 p) :
    ∃ j x, j ≤ 1 ∧ V6Pre j x ∧ x ++ [bColon] = p ++ str "::" := by
  rcases h with h | hg
  · cases h
    exact ⟨0, [bColon], by omega, Or.inl ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨1, p ++ [bColon], Nat.le_refl 1,
      Or.inr ⟨Nat.le_refl 1, p ++ [bColon], [], by simp, h16c_of hg, rfl⟩, by simp [str_colons]⟩

theorem h16pre_of (i : Nat) {j : Nat} {x : Bytes} (h : V6Pre j x) (hj : j ≤ i + 1) :
    ∃ p, h16pre i p ∧ x ++ [bColon] = p ++ str "::" := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, hx⟩
  · exact ⟨[], Or.inl rfl, by decide⟩
  · cases j with
    | zero => omega
    | succ j =>
      obtain ⟨y, b, rfl, hy, ⟨g, c, rfl, hg, hc⟩⟩ := rep_unsnoc j x hx
      cases hc
      exact ⟨y ++ g, Or.inr ⟨y, g, rfl, ⟨j, Nat.zero_le _, by omega, hy⟩, hg⟩, by simp [str_colons]⟩

theorem opt_of {j : Nat} {x : Bytes} (h : V6Pre j x) (hj : j ≤ 1) :
    ∃ p, opt h16 p ∧ x ++ [bColon] = p ++ str "::" := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, hx⟩
  · exact ⟨[], Or.inl rfl, by decide⟩
  · have hj1 : j = 1 := by omega
    subst hj1
    obtain ⟨a, b, rfl, ⟨g, c, rfl, hg, hc⟩, hn⟩ := hx
    cases hc
    cases hn
    exact ⟨g, Or.inr hg, by simp [str_colons]⟩

/-- The nine alternatives have the one shape. -/
theorem ipv6_nf {s : Bytes} (h : ipv6address s) : V6NF s := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨x, y, rfl, hx, hy⟩ := h
    exact Or.inl (tail_rep (tail_ls32 hy) 6 x hx)
  · obtain ⟨q, z, w, rfl, hq, hz, hw⟩ := cats3_inv h
    cases hq
    exact nf_of_parts (p := []) (j := 0) (x := [bColon]) (Or.inl ⟨rfl, rfl⟩) (by decide)
      (Or.inr (tail_rep (tail_ls32 hw) 5 z hz)) (by omega)
  · obtain ⟨p, q, z, w, rfl, hp, hq, hz, hw⟩ := cats4_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_opt hp
    exact nf_of_parts hpre he (Or.inr (tail_rep (tail_ls32 hw) 4 z hz)) (by omega)
  · obtain ⟨p, q, z, w, rfl, hp, hq, hz, hw⟩ := cats4_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he (Or.inr (tail_rep (tail_ls32 hw) 3 z hz)) (by omega)
  · obtain ⟨p, q, z, w, rfl, hp, hq, hz, hw⟩ := cats4_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he (Or.inr (tail_rep (tail_ls32 hw) 2 z hz)) (by omega)
  · obtain ⟨p, q, z, w, rfl, hp, hq, hz, hw⟩ := cats4_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he
      (Or.inr (tail_rep (tail_ls32 hw) 1 z ⟨z, [], (List.append_nil z).symm, hz, rfl⟩)) (by omega)
  · obtain ⟨p, q, w, rfl, hp, hq, hw⟩ := cats3_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he (Or.inr (tail_ls32 hw)) (by omega)
  · obtain ⟨p, q, w, rfl, hp, hq, hw⟩ := cats3_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he (Or.inr (V6Tail.last hw)) (by omega)
  · obtain ⟨p, q, rfl, hp, hq⟩ := cats2_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    have h9 := nf_of_parts (post := []) (k := 0) hpre he (Or.inl ⟨rfl, rfl⟩) (by omega)
    rw [List.append_nil] at h9
    exact h9
  · exact h.elim

/-- The one shape is one of the nine alternatives. -/
theorem nf_ipv6 {s : Bytes} (h : V6NF s) : ipv6address s := by
  rcases h with h | ⟨j, x, post, k, rfl, hj, hp, hb⟩
  · rcases tail_inv h with ⟨h8, _⟩ | ⟨m, x, y, hm, rfl, hx, hy⟩
    · omega
    · have hm6 : m = 6 := by omega
      subst hm6
      exact Or.inl ⟨x, y, rfl, hx, hy⟩
  · rcases hp with ⟨rfl, rfl⟩ | ht
    · obtain ⟨p, hp, he⟩ := h16pre_of 6 hj (by omega)
      rw [glue he]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (cats2 hp rfl)))))))))
    · rcases tail_inv ht with ⟨rfl, hg⟩ | ⟨m, z, w, rfl, rfl, hz, hw⟩
      · obtain ⟨p, hp, he⟩ := h16pre_of 5 hj (by omega)
        rw [glue he]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (cats3 hp rfl hg))))))))
      · rcases m with _ | _ | _ | _ | _ | _ | m
        · cases hz
          obtain ⟨p, hp, he⟩ := h16pre_of 4 hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cats3 hp rfl hw)))))))
        · obtain ⟨a, b, rfl, ha, hn⟩ := hz
          cases hn
          rw [List.append_nil]
          obtain ⟨p, hp, he⟩ := h16pre_of 3 hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cats4 hp rfl ha hw))))))
        · obtain ⟨p, hp, he⟩ := h16pre_of 2 hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cats4 hp rfl hz hw)))))
        · obtain ⟨p, hp, he⟩ := h16pre_of 1 hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inr (Or.inl (cats4 hp rfl hz hw))))
        · obtain ⟨p, hp, he⟩ := opt_of hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inl (cats4 hp rfl hz hw)))
        · rcases hj with ⟨rfl, rfl⟩ | ⟨h1, _⟩
          · have he : [bColon] ++ [bColon] = ([] : Bytes) ++ str "::" := by decide
            rw [glue he]
            show ipv6address (str "::" ++ (z ++ w))
            exact Or.inr (Or.inl (cats3 rfl hz hw))
          · omega
        · omega

/-! ### The machine reads exactly that shape -/

theorem Machine.reach_cons_some {σ : Type} (m : Machine σ) {st st' : σ} {x : Byte}
    (h : m.step st x = some st') (r : Bytes) : m.reach st (x :: r) = m.reach st' r := by
  simp [Machine.reach, h]

theorem hex_ne {x : Byte} (h : isHexdig x = true) : x ≠ bColon ∧ x ≠ bDot := by
  constructor <;>
    (rintro rfl
     exact absurd h (by decide))

theorem entry_start : V6Entry .start 0 false := by
  intro x hx
  show _ = some (V6.group 0 false 1 (DecSt.empty.push x))
  simp [v6, (hex_ne hx).1, hx]

theorem entry_sep (c : Nat) (dc : Bool) : V6Entry (.sep c dc) c dc := by
  intro x hx
  show _ = some (V6.group c dc 1 (DecSt.empty.push x))
  simp [v6, hx]

end Http1Spec.Ref
