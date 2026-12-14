import Http1Reference.Ip.Theorems1

namespace Http1Spec.Ref

set_option autoImplicit false

theorem entry_dcolon (c : Nat) : V6Entry (.dcolon c) c true := by
  intro x hx
  show _ = some (V6.group c true 1 (DecSt.empty.push x))
  simp [v6, hx]

theorem step_start_colon : v6.step .start bColon = some .colon := by simp [v6]

theorem step_start_none {x : Byte} (h1 : isHexdig x = false) (h2 : x ≠ bColon) :
    v6.step .start x = none := by
  simp [v6, h1, h2]

theorem step_colon_colon : v6.step .colon bColon = some (.dcolon 0) := by simp [v6]

theorem step_colon_none {x : Byte} (h : x ≠ bColon) : v6.step .colon x = none := by
  simp [v6, h]

theorem step_sep_colon (c : Nat) : v6.step (.sep c false) bColon = some (.dcolon c) := by
  simp [v6, show isHexdig bColon = false from by decide]

theorem step_sep_none (c : Nat) (dc : Bool) {x : Byte} (h1 : isHexdig x = false)
    (h2 : ¬(x = bColon ∧ dc = false)) : v6.step (.sep c dc) x = none := by
  by_cases hc : x = bColon
  · subst hc
    cases dc with
    | false => exact absurd ⟨rfl, rfl⟩ h2
    | true => simp [v6, h1]
  · simp [v6, h1, hc]

theorem step_dcolon_none (c : Nat) {x : Byte} (h : isHexdig x = false) :
    v6.step (.dcolon c) x = none := by
  simp [v6, h]

theorem step_group_colon (c : Nat) (dc : Bool) (n : Nat) (d : DecSt) :
    v6.step (.group c dc n d) bColon = some (.sep (c + 1) dc) := by
  simp [v6]

theorem step_group_dot_ok (c : Nat) (dc : Bool) (n : Nat) {d : DecSt} (h : d.isOk = true) :
    v6.step (.group c dc n d) bDot = some (.v4 c dc ⟨2, .empty⟩) := by
  simp [v6, h, show bDot ≠ bColon from by decide]

theorem step_group_dot_bad (c : Nat) (dc : Bool) (n : Nat) {d : DecSt} (h : d.isOk = false) :
    v6.step (.group c dc n d) bDot = none := by
  simp [v6, h, show bDot ≠ bColon from by decide]

theorem step_group_hex (c : Nat) (dc : Bool) (g : Bytes) {x : Byte} (hx : isHexdig x = true)
    (hn : g.length < 4) :
    v6.step (.group c dc g.length (decSt g)) x =
      some (.group c dc (g ++ [x]).length (decSt (g ++ [x]))) := by
  obtain ⟨h1, h2⟩ := hex_ne hx
  rw [decSt_snoc, List.length_append]
  simp [v6, h1, h2, hx, hn]

theorem step_group_full (c : Nat) (dc : Bool) (n : Nat) (d : DecSt) {x : Byte}
    (h1 : x ≠ bColon) (h2 : x ≠ bDot) (hn : ¬ n < 4) : v6.step (.group c dc n d) x = none := by
  simp [v6, h1, h2, hn]

theorem step_group_other (c : Nat) (dc : Bool) (n : Nat) (d : DecSt) {x : Byte}
    (h1 : x ≠ bColon) (h2 : x ≠ bDot) (hx : isHexdig x = false) :
    v6.step (.group c dc n d) x = none := by
  simp [v6, h1, h2, hx]

/-- Inside the trailing IPv4address the IPv6 machine is the IPv4 machine. -/
theorem v6_accepts_v4 (c : Nat) (dc : Bool) : ∀ (s : Bytes) (st : V4St),
    v6.accepts (.v4 c dc st) s = (v4.accepts st s && v6Fits dc (c + 2)) := by
  intro s
  induction s with
  | nil => intro st; rfl
  | cons x r ih =>
    intro st
    cases h : v4.step st x with
    | none =>
      have h6 : v6.step (.v4 c dc st) x = none := by
        show (v4.step st x).map (V6.v4 c dc) = none
        rw [h]
        rfl
      rw [v6.accepts_cons_none h6, v4.accepts_cons_none h]
      rfl
    | some st' =>
      have h6 : v6.step (.v4 c dc st) x = some (.v4 c dc st') := by
        show (v4.step st x).map (V6.v4 c dc) = _
        rw [h]
        rfl
      rw [v6.accepts_cons_some h6, v4.accepts_cons_some h]
      exact ih st'

theorem decOctet_h16 {o : Bytes} (ho : decOctet o) : h16 o := by
  have hall : o.all isHexdig = true := by
    rw [List.all_eq_true]
    intro x hx
    simp [isHexdig, decOctet_digits ho x hx]
  have hb := (decOctetB_iff o).mpr ho
  refine (h16_iff o).mpr ?_
  match o, hb, hall with
  | [], hb, _ => exact absurd hb (by decide)
  | [_], _, hall => exact ⟨by simp, by simp, hall⟩
  | [_, _], _, hall => exact ⟨by simp, by simp, hall⟩
  | [_, _, _], _, hall => exact ⟨by simp, by simp, hall⟩
  | _ :: _ :: _ :: _ :: _, hb, _ => simp [decOctetB] at hb

/-- More hex digits of a group. -/
theorem reach_group_more (c : Nat) (dc : Bool) : ∀ (g' g : Bytes), g.length + g'.length ≤ 4 →
    g'.all isHexdig = true →
    v6.reach (.group c dc g.length (decSt g)) g' =
      some (.group c dc (g ++ g').length (decSt (g ++ g'))) := by
  intro g'
  induction g' with
  | nil =>
    intro g _ _
    rw [List.append_nil]
    rfl
  | cons x g' ih =>
    intro g hlen hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.length_cons] at hlen
    rw [v6.reach_cons_some (step_group_hex c dc g hall.1 (by omega))]
    have h := ih (g ++ [x]) (by simp only [List.length_append, List.length_singleton]; omega) hall.2
    have e : (g ++ [x]) ++ g' = g ++ x :: g' := by simp
    rw [e] at h
    exact h

/-- A whole group. -/
theorem reach_h16 {st : V6} {c : Nat} {dc : Bool} (he : V6Entry st c dc) {g : Bytes} (hg : h16 g) :
    v6.reach st g = some (.group c dc g.length (decSt g)) := by
  obtain ⟨h1, h2, h3⟩ := (h16_iff g).mp hg
  cases g with
  | nil => simp at h1
  | cons x g' =>
    simp only [List.all_cons, Bool.and_eq_true] at h3
    simp only [List.length_cons] at h2
    rw [v6.reach_cons_some (he x h3.1)]
    exact reach_group_more c dc g' [x] (by simp only [List.length_singleton]; omega) h3.2

/-- A group and its ":". -/
theorem reach_h16c {st : V6} {c : Nat} {dc : Bool} (he : V6Entry st c dc) {y : Bytes}
    (hy : h16c y) : v6.reach st y = some (.sep (c + 1) dc) := by
  obtain ⟨g, k, rfl, hg, hk⟩ := hy
  cases hk
  rw [v6.reach_append, reach_h16 he hg]
  show v6.reach (.group c dc g.length (decSt g)) [bColon] = _
  rw [v6.reach_cons_some (step_group_colon c dc _ _)]
  rfl

theorem reach_rep (dc : Bool) : ∀ (j : Nat) (x : Bytes) (c : Nat), rep j h16c x →
    v6.reach (.sep c dc) x = some (.sep (c + j) dc)
  | 0, _, c, h => by
    cases h
    rfl
  | j + 1, _, c, ⟨a, b, he, ha, hb⟩ => by
    subst he
    rw [v6.reach_append, reach_h16c (entry_sep c dc) ha]
    show v6.reach (.sep (c + 1) dc) b = _
    rw [reach_rep dc j b (c + 1) hb]
    have e : c + 1 + j = c + (j + 1) := by omega
    rw [e]

/-- Groups that fit the count are accepted from a group position. -/
theorem accepts_tail {k : Nat} {s : Bytes} (h : V6Tail k s) :
    ∀ (st : V6) (c : Nat) (dc : Bool), V6Entry st c dc → v6Fits dc (c + k) = true →
      v6.accepts st s = true := by
  induction h with
  | @last g hg =>
    intro st c dc he hf
    have h := v6.accepts_append (reach_h16 he hg) []
    rw [List.append_nil] at h
    rw [h]
    exact hf
  | @v4 s hv =>
    intro st c dc he hf
    obtain ⟨o, tail, rfl, ho, o2, t', rfl, ho2, ht'⟩ := (ipv4address_iff s).mp hv
    rw [v6.accepts_append (reach_h16 he (decOctet_h16 ho)),
      v6.accepts_cons_some (step_group_dot_ok c dc _ ((decSt_isOk_iff o).mpr ho)),
      v6_accepts_v4, hf, Bool.and_true]
    exact (v4_accepts (o2 ++ t') 2 []).mpr ⟨o2, t', rfl, ho2, ht'⟩
  | @cons g r n hg _ ih =>
    intro st c dc he hf
    have e : g ++ bColon :: r = (g ++ [bColon]) ++ r := by simp
    rw [e, v6.accepts_append (reach_h16c he (h16c_of hg))]
    refine ih _ (c + 1) dc (entry_sep _ _) ?_
    have e2 : c + 1 + n = c + (n + 1) := by omega
    rw [e2]
    exact hf

/-- The machine accepts every string of the shape. -/
theorem v6_complete {s : Bytes} (h : V6NF s) : v6.accepts .start s = true := by
  rcases h with h | ⟨j, x, post, k, rfl, hj, hp, hb⟩
  · exact accepts_tail h _ 0 false entry_start (by decide)
  · have hpost : ∀ c, c + k ≤ 7 → v6.accepts (.dcolon c) post = true := by
      intro c hc
      rcases hp with ⟨rfl, rfl⟩ | ht
      · show decide (c ≤ 7) = true
        simpa using hc
      · exact accepts_tail ht _ c true (entry_dcolon c) (by simpa [v6Fits] using hc)
    rcases hj with ⟨rfl, rfl⟩ | ⟨hj1, hx⟩
    · show v6.accepts .start (bColon :: bColon :: post) = true
      rw [v6.accepts_cons_some step_start_colon, v6.accepts_cons_some step_colon_colon]
      exact hpost 0 (by omega)
    · cases j with
      | zero => omega
      | succ j =>
        obtain ⟨a, b, rfl, ha, hb'⟩ := hx
        have hr : v6.reach .start (a ++ b) = some (.sep (j + 1) false) := by
          rw [v6.reach_append, reach_h16c entry_start ha]
          show v6.reach (.sep 1 false) b = _
          rw [reach_rep false j b 1 hb', Nat.add_comm]
        rw [v6.accepts_append hr, v6.accepts_cons_some (step_sep_colon (j + 1))]
        exact hpost (j + 1) (by omega)

theorem sep_cons {c : Nat} {dc : Bool} {g r : Bytes} (hg : h16 g) (h : V6Sep (c + 1) dc r) :
    V6Sep c dc (g ++ bColon :: r) := by
  rcases h with ⟨k, ht, hf⟩ | ⟨hdc, j, x, post, k, rfl, hx, hp, hb⟩
  · refine Or.inl ⟨k + 1, V6Tail.cons hg ht, ?_⟩
    have e : c + (k + 1) = c + 1 + k := by omega
    rw [e]
    exact hf
  · exact Or.inr ⟨hdc, j + 1, g ++ [bColon] ++ x, post, k, by simp,
      ⟨g ++ [bColon], x, rfl, h16c_of hg, hx⟩, hp, by omega⟩

/-- What the machine accepts has the shape, from inside a group (having read `g`),
from a group position, and from just after "::". -/
theorem v6_sound : ∀ s : Bytes,
    (∀ (c : Nat) (dc : Bool) (g : Bytes), g ≠ [] → g.length ≤ 4 → g.all isHexdig = true →
      v6.accepts (.group c dc g.length (decSt g)) s = true → V6Sep c dc (g ++ s)) ∧
    (∀ (c : Nat) (dc : Bool), v6.accepts (.sep c dc) s = true → V6Sep c dc s) ∧
    (∀ c : Nat, v6.accepts (.dcolon c) s = true → ∃ k, V6Post k s ∧ c + k ≤ 7) := by
  intro s
  induction s with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro c dc g hne hlen hall h
      have hf : v6Fits dc (c + 1) = true := h
      have h1 : 1 ≤ g.length := by
        cases g with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      rw [List.append_nil]
      exact Or.inl ⟨1, V6Tail.last ((h16_iff g).mpr ⟨h1, hlen, hall⟩), hf⟩
    · intro c dc h
      have h' : false = true := h
      cases h'
    · intro c h
      have h' : decide (c ≤ 7) = true := h
      exact ⟨0, Or.inl ⟨rfl, rfl⟩, by simpa using h'⟩
  | cons x r ih =>
    obtain ⟨ihG, ihS, ihD⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro c dc g hne hlen hall h
      have h1 : 1 ≤ g.length := by
        cases g with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      have hg : h16 g := (h16_iff g).mpr ⟨h1, hlen, hall⟩
      by_cases hc : x = bColon
      · subst hc
        rw [v6.accepts_cons_some (step_group_colon c dc _ _)] at h
        exact sep_cons hg (ihS (c + 1) dc h)
      · by_cases hd : x = bDot
        · subst hd
          cases hok : (decSt g).isOk with
          | false =>
            rw [v6.accepts_cons_none (step_group_dot_bad c dc _ hok)] at h
            cases h
          | true =>
            rw [v6.accepts_cons_some (step_group_dot_ok c dc _ hok), v6_accepts_v4,
              Bool.and_eq_true] at h
            obtain ⟨g', tail, hr, hg', ht⟩ := (v4_accepts r 2 []).mp h.1
            have hv : ipv4address (g ++ bDot :: r) :=
              (ipv4address_iff _).mpr ⟨g, bDot :: r, rfl, (decSt_isOk_iff g).mp hok, g', tail,
                by rw [hr], hg', ht⟩
            exact Or.inl ⟨2, V6Tail.v4 hv, h.2⟩
        · by_cases hh : isHexdig x = true
          · by_cases hn : g.length < 4
            · rw [v6.accepts_cons_some (step_group_hex c dc g hh hn)] at h
              have h2 := ihG c dc (g ++ [x]) (by simp)
                (by simp only [List.length_append, List.length_singleton]; omega)
                (by simp [hall, hh]) h
              have e : (g ++ [x]) ++ r = g ++ x :: r := by simp
              rw [e] at h2
              exact h2
            · rw [v6.accepts_cons_none (step_group_full c dc _ _ hc hd hn)] at h
              cases h
          · rw [v6.accepts_cons_none
              (step_group_other c dc _ _ hc hd (Bool.eq_false_iff.mpr hh))] at h
            cases h
    · intro c dc h
      by_cases hh : isHexdig x = true
      · rw [v6.accepts_cons_some (entry_sep c dc x hh)] at h
        exact ihG c dc [x] (by simp) (by simp) (by simp [hh]) h
      · by_cases hcd : x = bColon ∧ dc = false
        · obtain ⟨rfl, rfl⟩ := hcd
          rw [v6.accepts_cons_some (step_sep_colon c)] at h
          obtain ⟨k, hp, hb⟩ := ihD c h
          exact Or.inr ⟨rfl, 0, [], r, k, rfl, rfl, hp, by omega⟩
        · rw [v6.accepts_cons_none (step_sep_none c dc (Bool.eq_false_iff.mpr hh) hcd)] at h
          cases h
    · intro c h
      by_cases hh : isHexdig x = true
      · rw [v6.accepts_cons_some (entry_dcolon c x hh)] at h
        rcases ihG c true [x] (by simp) (by simp) (by simp [hh]) h with ⟨k, ht, hf⟩ | ⟨hdc, _⟩
        · exact ⟨k, Or.inr ht, by simpa [v6Fits] using hf⟩
        · cases hdc
      · rw [v6.accepts_cons_none (step_dcolon_none c (Bool.eq_false_iff.mpr hh))] at h
        cases h

/-- What the machine accepts has the shape. -/
theorem v6_start_sound {s : Bytes} (h : v6.accepts .start s = true) : V6NF s := by
  cases s with
  | nil =>
    have h' : false = true := h
    cases h'
  | cons x r =>
    by_cases hh : isHexdig x = true
    · rw [v6.accepts_cons_some (entry_start x hh)] at h
      rcases (v6_sound r).1 0 false [x] (by simp) (by simp) (by simp [hh]) h with
        ⟨k, ht, hf⟩ | ⟨_, j, y, post, k, he, hy, hp, hb⟩
      · have hk : k = 8 := by simpa [v6Fits] using hf
        subst hk
        exact Or.inl ht
      · cases j with
        | zero =>
          cases hy
          have he' : x :: r = bColon :: post := he
          rw [(List.cons.inj he').1] at hh
          exact absurd hh (by decide)
        | succ j => exact Or.inr ⟨j + 1, y, post, k, he, Or.inr ⟨by omega, hy⟩, hp, by omega⟩
    · have hh' : isHexdig x = false := Bool.eq_false_iff.mpr hh
      by_cases hc : x = bColon
      · subst hc
        rw [v6.accepts_cons_some step_start_colon] at h
        cases r with
        | nil =>
          have h' : false = true := h
          cases h'
        | cons y r' =>
          by_cases hy : y = bColon
          · subst hy
            rw [v6.accepts_cons_some step_colon_colon] at h
            obtain ⟨k, hp, hb⟩ := (v6_sound r').2.2 0 h
            exact Or.inr ⟨0, [bColon], r', k, rfl, Or.inl ⟨rfl, rfl⟩, hp, by omega⟩
          · rw [v6.accepts_cons_none (step_colon_none hy)] at h
            cases h
      · rw [v6.accepts_cons_none (step_start_none hh' hc)] at h
        cases h

theorem ipv6B_iff (s : Bytes) : ipv6B s = true ↔ ipv6address s :=
  ⟨fun h => nf_ipv6 (v6_start_sound h), fun h => v6_complete (ipv6_nf h)⟩

theorem ipLiteral_iff (h : Bytes) :
    ipLiteral h ↔ ∃ a, h = bLBracket :: (a ++ [bRBracket]) ∧ (ipv6address a ∨ ipvFuture a) := by
  constructor
  · rintro ⟨_, _, rfl, h1, a, _, rfl, ha, _, _, rfl, h2, hn⟩
    cases h1
    cases h2
    cases hn
    exact ⟨a, rfl, ha⟩
  · rintro ⟨a, rfl, ha⟩
    exact ⟨[bLBracket], _, rfl, rfl, a, _, rfl, ha, [bRBracket], [], rfl, rfl, rfl⟩

theorem ipLiteral_starts {h : Bytes} (hl : ipLiteral h) : ∃ t, h = bLBracket :: t := by
  obtain ⟨a, rfl, _⟩ := (ipLiteral_iff h).mp hl
  exact ⟨_, rfl⟩

theorem ipv6_not_v {a : Bytes} (ha : ipv6address a) : startsV a = false := by
  have h := (ipv6B_iff a).mpr ha
  cases a with
  | nil => rfl
  | cons x r =>
    cases hv : startsV (x :: r) with
    | false => rfl
    | true =>
      have hx : (x == 0x76 || x == 0x56) = true := hv
      have hst : v6.step .start x = none := by
        apply v6_step_none
        simp only [Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | rfl <;> decide
      have h' : v6.accepts .start (x :: r) = true := h
      rw [v6.accepts_cons_none hst] at h'
      cases h'

theorem scanIpLiteral_sound {s h rest : Bytes} (hs : scanIpLiteral s = some (h, rest)) :
    s = h ++ rest ∧ ipLiteral h := by
  cases s with
  | nil => simp [scanIpLiteral] at hs
  | cons b r =>
    by_cases hb : b = bLBracket
    · subst hb
      have key : ∀ a c rest', r = a ++ c :: rest' → (ipv6address a ∨ ipvFuture a) →
          (if (c == bRBracket) = true then some (bLBracket :: (a ++ [c]), rest') else none) =
            some (h, rest) → bLBracket :: r = h ++ rest ∧ ipLiteral h := by
        intro a c rest' er ha hc
        by_cases hcb : c = bRBracket
        · subst hcb
          simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact ⟨by rw [er]; simp, (ipLiteral_iff _).mpr ⟨a, rfl, ha⟩⟩
        · simp [hcb] at hc
      by_cases hv : startsV r = true
      · cases hsc : scanIpvFuture r with
        | none => simp [scanIpLiteral, hv, hsc] at hs
        | some q =>
          obtain ⟨a, r1⟩ := q
          obtain ⟨er, ha⟩ := scanIpvFuture_sound hsc
          cases r1 with
          | nil => simp [scanIpLiteral, hv, hsc] at hs
          | cons c rest' =>
            apply key a c rest' er (Or.inr ha)
            simpa [scanIpLiteral, hv, hsc] using hs
      · cases hsc : v6.scan .start r with
        | none => simp [scanIpLiteral, hv, hsc] at hs
        | some q =>
          obtain ⟨a, r1⟩ := q
          obtain ⟨er, ha⟩ := v6.scan_sound _ _ _ _ hsc
          cases r1 with
          | nil => simp [scanIpLiteral, hv, hsc] at hs
          | cons c rest' =>
            apply key a c rest' er (Or.inl ((ipv6B_iff a).mp ha))
            simpa [scanIpLiteral, hv, hsc] using hs
    · simp [scanIpLiteral, hb] at hs

theorem scanIpLiteral_complete {h : Bytes} (hl : ipLiteral h) (rest : Bytes) :
    scanIpLiteral (h ++ rest) = some (h, rest) := by
  obtain ⟨a, rfl, ha⟩ := (ipLiteral_iff h).mp hl
  have e : (bLBracket :: (a ++ [bRBracket])) ++ rest = bLBracket :: (a ++ bRBracket :: rest) := by
    simp
  rw [e]
  rcases ha with ha | ha
  · have hv : startsV (a ++ bRBracket :: rest) = false := by
      have h0 := ipv6_not_v ha
      cases a with
      | nil => rfl
      | cons x r => exact h0
    have hsc : v6.scan .start (a ++ bRBracket :: rest) = some (a, bRBracket :: rest) :=
      v6.scan_complete (fun x r hr st => by cases hr; exact v6_step_none (by decide) st) a _
        ((ipv6B_iff a).mpr ha)
    simp [scanIpLiteral, hv, hsc]
  · have hv : startsV (a ++ bRBracket :: rest) = true := by
      obtain ⟨v, hx, t, rfl, hv, _⟩ := (ipvFuture_iff a).mp ha
      exact hv
    have hsc : scanIpvFuture (a ++ bRBracket :: rest) = some (a, bRBracket :: rest) :=
      scanIpvFuture_complete ha (fun x r hr => by cases hr; decide)
    simp [scanIpLiteral, hv, hsc]

theorem ipLiteralB_iff (s : Bytes) : ipLiteralB s = true ↔ ipLiteral s := by
  constructor
  · intro h
    unfold ipLiteralB at h
    cases hs : scanIpLiteral s with
    | none => simp [hs] at h
    | some q =>
      obtain ⟨a, rest⟩ := q
      cases rest with
      | cons _ _ => simp [hs] at h
      | nil =>
        obtain ⟨e, ha⟩ := scanIpLiteral_sound hs
        rw [e]
        simpa using ha
  · intro h
    have := scanIpLiteral_complete h []
    simp only [List.append_nil] at this
    simp [ipLiteralB, this]

/-- A host is an IP-literal or a reg-name. -/
theorem host_iff (s : Bytes) : host s ↔ ipLiteral s ∨ regName s := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (ipv4_regName h)
    · exact Or.inr h
    · exact h.elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

/-- A run of a class without "[" does not begin with "[". -/
theorem run_not_bracket {p : Byte → Bool} (hp : p bLBracket = false) {h r : Bytes}
    (hh : pctAll p h = true) (hr : startsBracket r = false) : startsBracket (h ++ r) = false := by
  cases h with
  | nil => exact hr
  | cons x t =>
    show (x == bLBracket) = false
    rcases pctAll_head hh with hx | hx
    · cases hb : x == bLBracket with
      | false => rfl
      | true =>
        rw [beq_iff_eq.mp hb, hp] at hx
        cases hx
    · rw [hx]
      rfl

theorem hostB_iff (s : Bytes) : hostB s = true ↔ host s := by
  rw [host_iff]
  unfold hostB
  cases hb : startsBracket s with
  | true =>
    simp only [ite_true, ipLiteralB_iff]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · have := run_not_bracket (r := []) (by decide) ((regNameB_iff s).mpr h) rfl
        rw [List.append_nil, hb] at this
        cases this
  | false =>
    simp only [Bool.false_eq_true, ite_false, regNameB_iff]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · obtain ⟨t, rfl⟩ := ipLiteral_starts h
        cases hb
      · exact h

/-! ## Checks -/

example : ipv4B (str "192.0.2.1") = true := by decide
example : ipv4B (str "256.1.1.1") = false := by decide
example : ipv4B (str "1.2.3") = false := by decide
example : ipv4B (str "01.2.3.4") = false := by decide
example : hostB (str "256.1.1.1") = true := by decide
example : ipv6B (str "::1") = true := by decide
example : ipv6B (str "::") = true := by decide
example : ipv6B (str "2001:db8::7") = true := by decide
example : ipv6B (str "::ffff:192.0.2.1") = true := by decide
example : ipv6B (str "1:2:3:4:5:6:7:8") = true := by decide
example : ipv6B (str "1:2:3:4:5:6:192.0.2.1") = true := by decide
example : ipv6B (str "1:2:3:4:5:6:7::") = true := by decide
example : ipv6B (str "1:2:3:4:5:6:7:8:9") = false := by decide
example : ipv6B (str "1:2:3:4:5:6:7:8::") = false := by decide
example : ipv6B (str "::1::2") = false := by decide
example : ipv6B (str "12345::") = false := by decide
example : ipv6B (str "1:2:3:4:5:6:7") = false := by decide
example : ipv6B (str "1:2:3:4:5:6:7:1.2.3.4") = false := by decide
example : ipv6B (str ":1") = false := by decide
example : ipv6B (str "1:") = false := by decide
example : ipvFutureB (str "v1.x") = true := by decide
example : ipvFutureB (str "v.x") = false := by decide
example : ipLiteralB (str "[::1]") = true := by decide
example : ipLiteralB (str "[2001:db8::7]") = true := by decide
example : ipLiteralB (str "[::ffff:192.0.2.1]") = true := by decide
example : ipLiteralB (str "[1:2:3:4:5:6:7:8]") = true := by decide
example : ipLiteralB (str "[v1.x]") = true := by decide
example : ipLiteralB (str "[1:2:3:4:5:6:7:8:9]") = false := by decide
example : ipLiteralB (str "[::1::2]") = false := by decide
example : ipLiteralB (str "[12345::]") = false := by decide
example : ipLiteralB (str "[::1") = false := by decide

end Http1Spec.Ref
