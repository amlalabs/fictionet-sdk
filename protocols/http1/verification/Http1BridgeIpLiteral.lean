import Http1BridgeTargetFacts

/-! # Bridge: `uri::ip_literal` reads the IP-literal the reference reads

`uri::ipv6_address` reads an IPv6 address one piece at a time (`pieceM`: a
run of hex digits and the ":" or "::" after it, or the closing IPv4
address). The reference runs the octet machine `v6`. Both stop at an octet
that is not a hex digit, ":" or ".": there the reader's end is the end of
the octets the machine accepts (`ipv6Len_iff`). "]" is such an octet, so the
reader of an IP-literal ends where `scanIpLiteral` ends it (`ipLitAgrees`),
which discharges `IpLitAgrees`. -/

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

set_option autoImplicit false

/-! ## The IPv4 address that closes an IPv6 address -/

theorem dot_not_digit : isDigit bDot = false := by decide

theorem takeWhile_digits {o : Http1Spec.Bytes} (ho : decOctet o) {x : Http1Spec.Byte}
    (hx : isDigit x = false) (t : Http1Spec.Bytes) :
    (o ++ x :: t).takeWhile isDigit = o := by
  rw [List.takeWhile_append_of_pos (fun a ha => decOctet_digits ho a ha)]
  simp [hx]

theorem dotRun_of {o : Http1Spec.Bytes} (ho : decOctet o) (t : Http1Spec.Bytes) :
    decOctetDotRunLen (o ++ bDot :: t) = some (o.length + 1) := by
  unfold decOctetDotRunLen
  rw [takeWhile_digits ho dot_not_digit]
  simp [(decOctetB_iff o).mpr ho]

theorem lastRun_of {o : Http1Spec.Bytes} (ho : decOctet o) {x : Http1Spec.Byte}
    (hx : isDigit x = false) (t : Http1Spec.Bytes) :
    decOctetRunLen (o ++ x :: t) = some o.length := by
  unfold decOctetRunLen
  rw [takeWhile_digits ho hx]
  simp [(decOctetB_iff o).mpr ho]

theorem drop_dot (o t : Http1Spec.Bytes) : (o ++ bDot :: t).drop (o.length + 1) = t := by
  simp [List.drop_append]

theorem drop_dot_add (o t : Http1Spec.Bytes) (k : Nat) :
    (o ++ bDot :: t).drop (o.length + 1 + k) = t.drop k := by
  rw [← List.drop_drop, drop_dot]

/-- The reader of the closing IPv4 address reads exactly an IPv4address when
an octet that is not a DIGIT follows it. -/
theorem ipv4RunLen_iff (w : Http1Spec.Bytes) {x : Http1Spec.Byte} (hx : isDigit x = false)
    (rest : Http1Spec.Bytes) :
    ipv4RunLen (w ++ x :: rest) = some w.length ↔ ipv4address w := by
  constructor
  · intro h
    obtain ⟨ip, rest', he, hip, hn, -⟩ := ipv4RunLen_split h
    have := (List.append_inj he hn).1
    rw [this]
    exact hip
  · intro h
    obtain ⟨o1, tl, rfl, h1, ht⟩ := (ipv4address_iff w).mp h
    obtain ⟨o2, t2, rfl, h2, ht⟩ :=
      (show ∃ o t', tl = bDot :: (o ++ t') ∧ decOctet o ∧ DotOctets 2 t' from ht)
    obtain ⟨o3, t3, rfl, h3, ht⟩ :=
      (show ∃ o t', t2 = bDot :: (o ++ t') ∧ decOctet o ∧ DotOctets 1 t' from ht)
    obtain ⟨o4, t4, rfl, h4, ht⟩ :=
      (show ∃ o t', t3 = bDot :: (o ++ t') ∧ decOctet o ∧ DotOctets 0 t' from ht)
    have ht4 : t4 = [] := ht
    subst ht4
    simp only [List.append_nil, List.append_assoc, List.cons_append]
    have hA := dotRun_of h1 (o2 ++ bDot :: (o3 ++ bDot :: (o4 ++ x :: rest)))
    have dA := drop_dot o1 (o2 ++ bDot :: (o3 ++ bDot :: (o4 ++ x :: rest)))
    have hB := dotRun_of h2 (o3 ++ bDot :: (o4 ++ x :: rest))
    have dB := drop_dot_add o1 (o2 ++ bDot :: (o3 ++ bDot :: (o4 ++ x :: rest))) (o2.length + 1)
    rw [drop_dot] at dB
    have hC := dotRun_of h3 (o4 ++ x :: rest)
    have dC : (o1 ++ bDot :: (o2 ++ bDot :: (o3 ++ bDot :: (o4 ++ x :: rest)))).drop
        (o1.length + 1 + (o2.length + 1) + (o3.length + 1)) = o4 ++ x :: rest := by
      rw [Nat.add_assoc, drop_dot_add, drop_dot_add, drop_dot]
    have hD := lastRun_of h4 hx rest
    simp only [ipv4RunLen, Option.bind_eq_bind, hA, dA, hB, dB, hC, dC, hD, Option.bind_some,
      List.length_append, List.length_cons, Option.some.injEq]
    omega

/-! ## The machine on a hex run -/

theorem hex_not_dot {x : Http1Spec.Byte} (h : isHexdig x = true) : x ≠ bDot := (hex_ne h).2

theorem no_dot_of_hex {h : Http1Spec.Bytes} (hh : h.all isHexdig = true) : bDot ∉ h := by
  intro hm
  rw [List.all_eq_true] at hh
  exact hex_not_dot (hh _ hm) rfl

/-- The first "." splits a string one way. -/
theorem first_dot : ∀ {a c b d : Http1Spec.Bytes}, bDot ∉ a → bDot ∉ c →
    a ++ bDot :: b = c ++ bDot :: d → a = c ∧ b = d
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: c, _, _, _, hc, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hc
  | y :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha
  | y :: a, z :: c, _, _, ha, hc, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := first_dot (fun hm => ha (List.mem_cons_of_mem _ hm))
      (fun hm => hc (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [this.1], this.2⟩

/-- Five hex digits in a row: the machine stops at the fifth. -/
theorem long_hex {m : V6} {c : Nat} {dc : Bool} (he : V6Entry m c dc) {h : Http1Spec.Bytes}
    (hl : 4 < h.length) (hh : h.all isHexdig = true) (v : Http1Spec.Bytes) :
    v6.accepts m (h ++ v) = false := by
  have e : h = h.take 4 ++ h.drop 4 := (List.take_append_drop 4 h).symm
  have h4 : h16 (h.take 4) := by
    refine (h16_iff _).mpr ⟨by simp; omega, by simp, ?_⟩
    rw [List.all_eq_true] at hh ⊢
    exact fun a ha => hh a (List.mem_of_mem_take ha)
  cases hd : h.drop 4 with
  | nil =>
    have := congrArg List.length hd
    simp at this
    omega
  | cons z r =>
    have hz : isHexdig z = true := by
      rw [List.all_eq_true] at hh
      exact hh z (by rw [← List.take_append_drop 4 h, hd]; simp)
    rw [e, hd, List.append_assoc, v6.accepts_append (reach_h16 he h4)]
    have hlen : (h.take 4).length = 4 := by simp; omega
    rw [hlen, List.cons_append]
    exact v6.accepts_cons_none
      (step_group_full c dc 4 _ (hex_ne hz).1 (hex_ne hz).2 (by omega)) _

/-- A hex run and a ".": the machine reads an IPv4address there. -/
theorem accepts_v4 {m : V6} {c : Nat} {dc : Bool} (he : V6Entry m c dc) {h : Http1Spec.Bytes}
    (hne : h ≠ []) (hh : h.all isHexdig = true) (t : Http1Spec.Bytes) :
    v6.accepts m (h ++ bDot :: t) = true ↔
      ipv4address (h ++ bDot :: t) ∧ v6Fits dc (c + 2) = true := by
  have hnd := no_dot_of_hex hh
  -- An IPv4address that starts with the hex run is its first octet, a "." and three more.
  have split4 : ipv4address (h ++ bDot :: t) ↔
      decOctet h ∧ ∃ g' tl, t = g' ++ tl ∧ decOctet g' ∧ DotOctets 2 tl := by
    rw [ipv4address_iff]
    constructor
    · rintro ⟨o, tail, he4, ho, hd⟩
      obtain ⟨o', t', rfl, ho', hd'⟩ :=
        (show ∃ o t', tail = bDot :: (o ++ t') ∧ decOctet o ∧ DotOctets 2 t' from hd)
      have := first_dot hnd (decOctet_no_dot ho) he4
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨ho, o', t', rfl, ho', hd'⟩
    · rintro ⟨ho, g', tl, rfl, hg, hd⟩
      exact ⟨h, bDot :: (g' ++ tl), rfl, ho,
        (show ∃ o t', bDot :: (g' ++ tl) = bDot :: (o ++ t') ∧ decOctet o ∧ DotOctets 2 t' from
          ⟨g', tl, rfl, hg, hd⟩)⟩
  by_cases hl : h.length ≤ 4
  · have h16h : h16 h := (h16_iff h).mpr ⟨by cases h <;> simp_all, hl, hh⟩
    rw [v6.accepts_append (reach_h16 he h16h), split4]
    cases hok : (decSt h).isOk with
    | true =>
      rw [v6.accepts_cons_some (step_group_dot_ok c dc _ hok), v6_accepts_v4]
      have hv := v4_accepts t 2 []
      simp only [List.nil_append] at hv
      have e0 : decSt [] = DecSt.empty := rfl
      rw [e0] at hv
      rw [Bool.and_eq_true, hv]
      have hoct : decOctet h := (decSt_isOk_iff h).mp hok
      simp only [hoct, true_and]
    | false =>
      rw [v6.accepts_cons_none (step_group_dot_bad c dc _ hok)]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro ho
      rw [(decSt_isOk_iff h).mpr ho.1] at hok
      cases hok
  · rw [long_hex he (by omega) hh]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hip
    have ho := ((split4.mp hip).1)
    have := (h16_iff h).mp (decOctet_h16 ho)
    omega

/-! ## A machine state that reads no more -/

/-- Eight groups or more are read: no state from here accepts. -/
def V6Big : V6 → Prop
  | .sep c _ => 8 ≤ c
  | .dcolon c => 8 ≤ c
  | .group c _ _ _ => 8 ≤ c
  | .v4 c _ _ => 8 ≤ c
  | _ => False

theorem big_step {m m' : V6} {y : Http1Spec.Byte} (hb : V6Big m)
    (h : v6.step m y = some m') : V6Big m' := by
  cases m with
  | start => exact hb.elim
  | colon => exact hb.elim
  | sep c dc =>
    simp only [v6] at h
    split at h
    · cases h; exact (show 8 ≤ c from hb)
    · split at h
      · cases h; exact (show 8 ≤ c from hb)
      · cases h
  | dcolon c =>
    simp only [v6] at h
    split at h
    · cases h; exact (show 8 ≤ c from hb)
    · cases h
  | group c dc n d =>
    simp only [v6] at h
    split at h
    · cases h; show 8 ≤ c + 1; have : 8 ≤ c := hb; omega
    · split at h
      · split at h
        · cases h; exact (show 8 ≤ c from hb)
        · cases h
      · split at h
        · cases h; exact (show 8 ≤ c from hb)
        · cases h
  | v4 c dc st =>
    simp only [v6] at h
    cases hs : v4.step st y with
    | none => rw [hs] at h; cases h
    | some st' =>
      rw [hs] at h
      cases h
      exact (show 8 ≤ c from hb)

theorem big_accept {m : V6} (hb : V6Big m) : v6.accept m = false := by
  cases m with
  | start => exact hb.elim
  | colon => exact hb.elim
  | sep c dc => rfl
  | dcolon c =>
    have : 8 ≤ c := hb
    show decide (c ≤ 7) = false
    simp only [decide_eq_false_iff_not]
    omega
  | group c dc n d =>
    have : 8 ≤ c := hb
    show v6Fits dc (c + 1) = false
    cases dc <;> simp [v6Fits] <;> omega
  | v4 c dc st =>
    have : 8 ≤ c := hb
    show (v4.accept st && v6Fits dc (c + 2)) = false
    cases dc <;> simp [v6Fits] <;> omega

theorem big_accepts : ∀ (w : Http1Spec.Bytes) (m : V6), V6Big m → v6.accepts m w = false
  | [], m, hb => big_accept hb
  | y :: w, m, hb => by
    cases hs : v6.step m y with
    | none => exact v6.accepts_cons_none hs w
    | some m' =>
      rw [v6.accepts_cons_some hs]
      exact big_accepts w m' (big_step hb hs)


/-! ## How `uri::ipv6_address` ends -/

/-- The last lines of `uri::ipv6_address`: where the address ends after its
pieces, or none. -/
def ipv6Fin (st : PSt) : Option Nat :=
  if st.refused || !st.done then none
  else if st.compressed then (if st.count > 7 then none else some st.pos)
  else if st.count ≠ 8 then none else some st.pos

theorem ipv6Len_fin (s : Http1Spec.Bytes) :
    ipv6Len s = (ipv6Start s).bind (fun st0 => ipv6Fin (piecesM s 10 st0)) := by
  unfold ipv6Len ipv6Fin
  cases ipv6Start s <;> rfl

theorem fin_open {st : PSt} (h : st.done = false) : ipv6Fin st = none := by
  simp [ipv6Fin, h]

theorem fin_ref (p c : Nat) (dc o d : Bool) : ipv6Fin ⟨p, c, dc, o, d, true⟩ = none := by
  simp [ipv6Fin]

theorem fin_done (p c : Nat) (dc o : Bool) :
    ipv6Fin ⟨p, c, dc, o, true, false⟩ = if v6Fits dc c = true then some p else none := by
  cases dc
  · by_cases h : c = 8 <;> simp [ipv6Fin, v6Fits, h]
  · by_cases h : c ≤ 7
    · have h' : ¬ 7 < c := by omega
      simp [ipv6Fin, v6Fits, h, h']
    · have h' : 7 < c := by omega
      simp [ipv6Fin, v6Fits, h, h']

theorem piecesM_done (s : Http1Spec.Bytes) :
    ∀ (n : Nat) (st : PSt), st.done = true → piecesM s n st = st
  | 0, _, _ => rfl
  | _ + 1, _, h => by simp [piecesM, h]

theorem piecesM_lit (s : Http1Spec.Bytes) (n p c : Nat) (dc o r : Bool) :
    piecesM s n ⟨p, c, dc, o, true, r⟩ = ⟨p, c, dc, o, true, r⟩ :=
  piecesM_done s n _ rfl

theorem piecesM_stuck (s : Http1Spec.Bytes) :
    ∀ (n : Nat) (st : PSt), ¬ st.count < 9 → piecesM s n st = st
  | 0, _, _ => rfl
  | _ + 1, _, h => by simp [piecesM, h]

/-! ## One piece, by what follows its hex digits -/

section piece

variable {s : Http1Spec.Bytes} {st : PSt} {L : Nat}

theorem piece_none (hL : ((s.drop st.pos).takeWhile isHexdig).length = L) (h0 : L = 0) :
    pieceM s st = { st with done := true, refused := !st.opn } := by
  unfold pieceM
  simp only [hL, Nat.add_sub_cancel_left]
  rw [ite_eq_left h0]

theorem piece_dot (hL : ((s.drop st.pos).takeWhile isHexdig).length = L) (h0 : L ≠ 0)
    (hd : s[st.pos + L]? = some bDot) :
    pieceM s st =
      match ipv4RunLen (s.drop st.pos) with
      | none => { st with count := st.count + 2, done := true, refused := true }
      | some n => { st with pos := st.pos + n, count := st.count + 2, done := true } := by
  unfold pieceM
  simp only [hL, Nat.add_sub_cancel_left]
  rw [ite_eq_right h0, ite_eq_left hd]
  rfl

theorem piece_long (hL : ((s.drop st.pos).takeWhile isHexdig).length = L) (h0 : L ≠ 0)
    (hd : s[st.pos + L]? ≠ some bDot) (h4 : L > 4) :
    pieceM s st = { st with count := st.count + 1, done := true, refused := true } := by
  unfold pieceM
  simp only [hL, Nat.add_sub_cancel_left]
  rw [ite_eq_right h0, ite_eq_right hd, ite_eq_left h4]

theorem piece_last (hL : ((s.drop st.pos).takeWhile isHexdig).length = L) (h0 : L ≠ 0)
    (hd : s[st.pos + L]? ≠ some bDot) (h4 : ¬ L > 4) (hc : s[st.pos + L]? ≠ some bColon) :
    pieceM s st = { st with pos := st.pos + L, count := st.count + 1, done := true } := by
  unfold pieceM
  simp only [hL, Nat.add_sub_cancel_left]
  rw [ite_eq_right h0, ite_eq_right hd, ite_eq_right h4, ite_eq_left hc]

theorem piece_dcolon (hL : ((s.drop st.pos).takeWhile isHexdig).length = L) (h0 : L ≠ 0)
    (hd : s[st.pos + L]? ≠ some bDot) (h4 : ¬ L > 4) (hc : s[st.pos + L]? = some bColon)
    (hc2 : s[st.pos + L + 1]? = some bColon) :
    pieceM s st =
      { pos := st.pos + L + 2, count := st.count + 1, compressed := true, opn := true,
        done := st.compressed, refused := st.compressed } := by
  unfold pieceM
  simp only [hL, Nat.add_sub_cancel_left]
  rw [ite_eq_right h0, ite_eq_right hd, ite_eq_right h4, ite_eq_right (not_not_intro hc), ite_eq_left hc2]

theorem piece_colon (hL : ((s.drop st.pos).takeWhile isHexdig).length = L) (h0 : L ≠ 0)
    (hd : s[st.pos + L]? ≠ some bDot) (h4 : ¬ L > 4) (hc : s[st.pos + L]? = some bColon)
    (hc2 : s[st.pos + L + 1]? ≠ some bColon) :
    pieceM s st = { st with pos := st.pos + L + 1, count := st.count + 1, opn := false } := by
  unfold pieceM
  simp only [hL, Nat.add_sub_cancel_left]
  rw [ite_eq_right h0, ite_eq_right hd, ite_eq_right h4, ite_eq_right (not_not_intro hc), ite_eq_right hc2]

end piece

/-! ## Pieces against the machine -/

/-- Where the pieces stand against the machine: after "::" the machine is
just after "::", at the start it is at its start, after a ":" it is after
that ":"; and no ":" follows a single ":" (the piece before would have read
"::"). -/
def PRel (s : Http1Spec.Bytes) (st : PSt) (m : V6) : Prop :=
  st.done = false ∧ st.refused = false ∧
    ((st.opn = true ∧ st.compressed = true ∧ m = .dcolon st.count) ∨
      (st.opn = false ∧ s[st.pos]? ≠ some bColon ∧
        ((m = .start ∧ st.count = 0 ∧ st.compressed = false) ∨
          m = .sep st.count st.compressed)))

theorem rel_entry {s : Http1Spec.Bytes} {st : PSt} {m : V6} (h : PRel s st m) :
    V6Entry m st.count st.compressed := by
  obtain ⟨-, -, ⟨-, hc, rfl⟩ | ⟨-, -, ⟨rfl, h0, hc⟩ | rfl⟩⟩ := h
  · rw [hc]
    exact entry_dcolon _
  · rw [h0, hc]
    exact entry_start
  · exact entry_sep _ _

theorem rel_big {s : Http1Spec.Bytes} {st : PSt} {m : V6} (h : PRel s st m)
    (hc : 9 ≤ st.count) : V6Big m := by
  obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨-, -, ⟨rfl, h0, -⟩ | rfl⟩⟩ := h
  · show 8 ≤ st.count
    omega
  · omega
  · show 8 ≤ st.count
    omega

theorem v6char_false {x : Http1Spec.Byte} (hx : isV6Char x = false) :
    isHexdig x = false ∧ x ≠ bColon ∧ x ≠ bDot := by
  simp only [isV6Char, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

/-- The hex run at the front and the octet after it: either the run is all of
`w` and `x` follows, or a non-hex octet of `w` follows it. -/
theorem hex_split {x : Http1Spec.Byte} (hx : isHexdig x = false) (rest : Http1Spec.Bytes) :
    ∀ w : Http1Spec.Bytes, ∃ y t,
      w ++ x :: rest = (w ++ x :: rest).takeWhile isHexdig ++ y :: t ∧ isHexdig y = false ∧
      (((w ++ x :: rest).takeWhile isHexdig = w ∧ y = x ∧ t = rest) ∨
        ∃ w', w = (w ++ x :: rest).takeWhile isHexdig ++ y :: w' ∧ t = w' ++ x :: rest)
  | [] => ⟨x, rest, by simp [hx], hx, Or.inl ⟨by simp [hx], rfl, rfl⟩⟩
  | a :: w => by
    by_cases ha : isHexdig a = true
    · obtain ⟨y, t, e, hy, hc⟩ := hex_split hx rest w
      have ht : ((a :: w) ++ x :: rest).takeWhile isHexdig =
          a :: (w ++ x :: rest).takeWhile isHexdig := by
        simp [ha]
      rw [ht]
      refine ⟨y, t, congrArg (List.cons a) e, hy, ?_⟩
      rcases hc with ⟨h1, h2, h3⟩ | ⟨w', h1, h2⟩
      · exact Or.inl ⟨congrArg (List.cons a) h1, h2, h3⟩
      · exact Or.inr ⟨w', congrArg (List.cons a) h1, h2⟩
    · have ha' : isHexdig a = false := by simpa using ha
      have ht : ((a :: w) ++ x :: rest).takeWhile isHexdig = [] := by simp [ha']
      rw [ht]
      exact ⟨a, w ++ x :: rest, rfl, ha', Or.inr ⟨w, rfl, rfl⟩⟩

theorem drop_len_append (T R : Http1Spec.Bytes) (k : Nat) :
    (T ++ R).drop (T.length + k) = R.drop k := by
  rw [← List.drop_drop, List.drop_left]

theorem accepts_h16 {m : V6} {c : Nat} {dc : Bool} (he : V6Entry m c dc) {g : Http1Spec.Bytes}
    (hg : h16 g) : v6.accepts m g = v6Fits dc (c + 1) := by
  have h := v6.accepts_append (reach_h16 he hg) []
  simp only [List.append_nil] at h
  exact h.trans rfl

theorem some_if_iff {b : Bool} {p a c : Nat} {P : Prop} (hk : c = a ↔ P) :
    ((if b = true then some (p + c) else none) = some (p + a) ↔ P ∧ b = true) := by
  cases b <;> simp [hk]

/-- The pieces end the address where the machine, run over the same octets,
accepts them, when an octet the machine cannot read follows. -/
theorem pieces_iff (s : Http1Spec.Bytes) {x : Http1Spec.Byte} (hx : isV6Char x = false)
    (rest : Http1Spec.Bytes) : ∀ (n : Nat) (st : PSt) (m : V6) (w : Http1Spec.Bytes),
      PRel s st m → 9 ≤ st.count + n → s.drop st.pos = w ++ x :: rest →
      (ipv6Fin (piecesM s n st) = some (st.pos + w.length) ↔ v6.accepts m w = true) := by
  obtain ⟨hxh, hxc, hxd⟩ := v6char_false hx
  have hxdig : isDigit x = false := by
    cases hd : isDigit x with
    | false => rfl
    | true => simp [isHexdig, hd] at hxh
  intro n
  induction n with
  | zero =>
    intro st m w hr hn _
    rw [show piecesM s 0 st = st from rfl, fin_open hr.1,
      big_accepts w m (rel_big hr (by omega))]
    simp
  | succ n ih =>
    intro st m w hr hn hu
    by_cases hc : st.count < 9
    swap
    · rw [piecesM_stuck s _ st hc, fin_open hr.1, big_accepts w m (rel_big hr (by omega))]
      simp
    have he := rel_entry hr
    have hstep : piecesM s (n + 1) st = piecesM s n (pieceM s st) := by
      simp [piecesM, hr.1, hc]
    rw [hstep]
    obtain ⟨y, t, hsplit, hy, hcase⟩ := hex_split hxh rest w
    have hTall : ((w ++ x :: rest).takeWhile isHexdig).all isHexdig = true := List.all_takeWhile
    generalize hT : (w ++ x :: rest).takeWhile isHexdig = T at hsplit hcase hTall
    have hL : ((s.drop st.pos).takeWhile isHexdig).length = T.length := by rw [hu, hT]
    have hsy : s[st.pos + T.length]? = some y := by
      rw [← List.getElem?_drop, hu, hsplit]
      simp
    have hdrop : ∀ k, s.drop (st.pos + T.length + k) = (y :: t).drop k := by
      intro k
      rw [Nat.add_assoc, ← List.drop_drop, hu, hsplit, drop_len_append]
    have hsy1 : s[st.pos + T.length + 1]? = t[0]? := by
      have h1 := congrArg (fun l : Http1Spec.Bytes => l[0]?) (hdrop 1)
      simpa using h1
    by_cases h0 : T.length = 0
    · -- No hex digit: the address ends here.
      have hT0 : T = [] := List.eq_nil_of_length_eq_zero h0
      subst hT0
      rw [piece_none hL h0, piecesM_lit]
      obtain ⟨-, -, hrel⟩ := hr
      rcases hrel with ⟨ho, hcp, rfl⟩ | ⟨ho, hcol, hm⟩
      · rw [ho, hcp, Bool.not_true, fin_done]
        rcases hcase with ⟨h1, -, -⟩ | ⟨w', h1, -⟩
        · subst h1
          rw [show v6.accepts (V6.dcolon st.count) [] = v6Fits true st.count from rfl]
          cases v6Fits true st.count <;> simp
        · rw [List.nil_append] at h1
          subst h1
          rw [v6.accepts_cons_none (step_dcolon_none _ hy)]
          cases v6Fits true st.count <;> simp
      · rw [ho, Bool.not_false, fin_ref]
        simp only [reduceCtorEq, false_iff, Bool.not_eq_true]
        have hsy0 : s[st.pos]? = some y := by simpa using hsy
        have hyc : y ≠ bColon := fun e => hcol (by rw [hsy0, e])
        rcases hcase with ⟨h1, -, -⟩ | ⟨w', h1, -⟩
        · subst h1
          rcases hm with ⟨rfl, -, -⟩ | rfl <;> rfl
        · rw [List.nil_append] at h1
          subst h1
          rcases hm with ⟨rfl, -, -⟩ | rfl
          · exact v6.accepts_cons_none (step_start_none hy hyc) _
          · exact v6.accepts_cons_none (step_sep_none _ _ hy (fun h => hyc h.1)) _
    have hTne : T ≠ [] := fun e => h0 (by rw [e]; rfl)
    by_cases hyd : y = bDot
    · -- A ".": the closing IPv4 address.
      subst hyd
      rw [piece_dot hL h0 hsy, hu]
      rcases hcase with ⟨-, h2, -⟩ | ⟨w', hw, -⟩
      · exact absurd h2.symm hxd
      subst hw
      have hiff := ipv4RunLen_iff (T ++ bDot :: w') hxdig rest
      rw [accepts_v4 he hTne hTall w']
      cases hk : ipv4RunLen ((T ++ bDot :: w') ++ x :: rest) with
      | none =>
        dsimp only
        rw [piecesM_lit, fin_ref]
        rw [hk] at hiff
        simp only [reduceCtorEq, false_iff, not_and]
        intro hip
        exact absurd (hiff.mpr hip) (by simp)
      | some k =>
        dsimp only
        rw [piecesM_lit, hr.2.1, fin_done]
        rw [hk] at hiff
        simp only [Option.some.injEq] at hiff
        exact some_if_iff hiff
    have hd' : s[st.pos + T.length]? ≠ some bDot := by
      rw [hsy]
      simpa using hyd
    by_cases h4 : T.length > 4
    · -- Five hex digits or more.
      rw [piece_long hL h0 hd' h4, piecesM_lit, fin_ref]
      simp only [reduceCtorEq, false_iff, Bool.not_eq_true]
      rcases hcase with ⟨h1, -, -⟩ | ⟨w', h1, -⟩
      · subst h1
        simpa using long_hex he h4 hTall []
      · subst h1
        exact long_hex he h4 hTall _
    have hg : h16 T := (h16_iff T).mpr ⟨by omega, by omega, hTall⟩
    by_cases hyc : y = bColon
    · -- A ":" after the group.
      subst hyc
      rcases hcase with ⟨-, h2, -⟩ | ⟨w', hw, ht⟩
      · exact absurd h2.symm hxc
      subst hw
      have hacc : v6.accepts m (T ++ bColon :: w') =
          v6.accepts (.sep (st.count + 1) st.compressed) w' := by
        have e : T ++ bColon :: w' = (T ++ [bColon]) ++ w' := by simp
        rw [e, v6.accepts_append (reach_h16c he (h16c_of hg))]
      rw [hacc]
      by_cases hc2 : s[st.pos + T.length + 1]? = some bColon
      · -- "::"
        have hc2t := hc2
        rw [hsy1, ht] at hc2t
        cases w' with
        | nil => exact absurd (show x = bColon by simpa using hc2t) hxc
        | cons z w'' =>
          have hz : z = bColon := by simpa using hc2t
          subst hz
          rw [piece_dcolon hL h0 hd' h4 hsy hc2]
          cases hdc : st.compressed with
          | true =>
            rw [piecesM_lit, fin_ref]
            simp only [reduceCtorEq, false_iff, Bool.not_eq_true]
            exact v6.accepts_cons_none
              (step_sep_none _ true (by decide) (fun h => absurd h.2 (by decide))) _
          | false =>
            rw [v6.accepts_cons_some (step_sep_colon _)]
            have hrel' : PRel s
                { pos := st.pos + T.length + 2, count := st.count + 1, compressed := true,
                  opn := true, done := false, refused := false }
                (.dcolon (st.count + 1)) := ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
            have hd2 : s.drop (st.pos + T.length + 2) = w'' ++ x :: rest := by
              rw [hdrop 2]
              simp [ht]
            have hih := ih _ _ w'' hrel' (by show 9 ≤ st.count + 1 + n; omega) hd2
            dsimp only at hih
            rw [show st.pos + (T ++ bColon :: bColon :: w'').length =
              st.pos + T.length + 2 + w''.length by
                simp only [List.length_append, List.length_cons]; omega]
            exact hih
      · -- a single ":"
        rw [piece_colon hL h0 hd' h4 hsy hc2]
        have hrel' : PRel s ⟨st.pos + T.length + 1, st.count + 1, st.compressed, false, st.done,
            st.refused⟩ (.sep (st.count + 1) st.compressed) :=
          ⟨hr.1, hr.2.1, Or.inr ⟨rfl, hc2, Or.inr rfl⟩⟩
        have hd1 : s.drop (st.pos + T.length + 1) = w' ++ x :: rest := by
          rw [hdrop 1]
          simp [ht]
        have hih := ih _ _ w' hrel' (by show 9 ≤ st.count + 1 + n; omega) hd1
        dsimp only at hih
        rw [show st.pos + (T ++ bColon :: w').length =
          st.pos + T.length + 1 + w'.length by
            simp only [List.length_append, List.length_cons]; omega]
        exact hih
    · -- The group ends the address.
      have hc' : s[st.pos + T.length]? ≠ some bColon := by
        rw [hsy]
        simpa using hyc
      rw [piece_last hL h0 hd' h4 hc', piecesM_lit, hr.2.1, fin_done]
      rcases hcase with ⟨h1, -, -⟩ | ⟨w', h1, -⟩
      · subst h1
        rw [accepts_h16 he hg]
        cases v6Fits st.compressed (st.count + 1) <;> simp
      · subst h1
        have hstop : v6.accepts m (T ++ y :: w') = false := by
          rw [v6.accepts_append (reach_h16 he hg)]
          exact v6.accepts_cons_none (step_group_other _ _ _ _ hyc hyd hy) _
        rw [hstop]
        cases v6Fits st.compressed (st.count + 1) <;> simp

/-- `uri::ipv6_address` ends where the reference machine accepts, when an
octet that is not a hex digit, ":" or "." follows. -/
theorem ipv6Len_iff (w : Http1Spec.Bytes) {x : Http1Spec.Byte} (hx : isV6Char x = false)
    (rest : Http1Spec.Bytes) :
    ipv6Len (w ++ x :: rest) = some w.length ↔ v6.accepts .start w = true := by
  obtain ⟨-, hxc, -⟩ := v6char_false hx
  rw [ipv6Len_fin]
  unfold ipv6Start
  by_cases h0 : (w ++ x :: rest)[0]? = some bColon
  · rw [ite_eq_left h0]
    cases w with
    | nil =>
      exact absurd (show x = bColon by simpa using h0) hxc
    | cons a w1 =>
      have ha : a = bColon := by simpa using h0
      subst ha
      rw [v6.accepts_cons_some step_start_colon]
      by_cases h1 : ((bColon :: w1) ++ x :: rest)[1]? = some bColon
      · rw [ite_eq_left h1]
        cases w1 with
        | nil => exact absurd (show x = bColon by simpa using h1) hxc
        | cons b w2 =>
          have hb : b = bColon := by simpa using h1
          subst hb
          rw [v6.accepts_cons_some step_colon_colon]
          simp only [Option.bind_some]
          have h := pieces_iff ((bColon :: bColon :: w2) ++ x :: rest) hx rest 10
            ⟨2, 0, true, true, false, false⟩ (.dcolon 0) w2 ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
            (by decide) (by simp)
          rw [show (bColon :: bColon :: w2).length = 2 + w2.length by
            simp only [List.length_cons]; omega]
          exact h
      · rw [ite_eq_right h1]
        simp only [Option.bind_none, reduceCtorEq, false_iff, Bool.not_eq_true]
        cases w1 with
        | nil => rfl
        | cons b w2 =>
          have hb : b ≠ bColon := fun e => h1 (by simp [e])
          exact v6.accepts_cons_none (step_colon_none hb) w2
  · rw [ite_eq_right h0]
    simp only [Option.bind_some]
    have h := pieces_iff (w ++ x :: rest) hx rest 10 ⟨0, 0, false, false, false, false⟩ .start w
      ⟨rfl, rfl, Or.inr ⟨rfl, h0, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩ (by decide) (by simp)
    simpa using h

/-! ## The IP-literal -/

theorem rbracket_v6 : isV6Char bRBracket = false := by decide

/-- An address the reader ends before "]" is one the machine reads, and the
machine's scanner returns it. -/
theorem scan_of_ipv6Len {r : Http1Spec.Bytes} {e : Nat} (he : ipv6Len r = some e)
    (hb : r[e]? = some bRBracket) :
    v6.scan .start r = some (r.take e, r.drop e) ∧ r.drop e = bRBracket :: r.drop (e + 1) := by
  have hlt : e < r.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  have hd : r.drop e = bRBracket :: r.drop (e + 1) := by
    have h1 : (r.drop e)[0]? = some bRBracket := by simpa using hb
    cases hde : r.drop e with
    | nil =>
      rw [hde] at h1
      cases h1
    | cons z q =>
      rw [hde] at h1
      have hz : z = bRBracket := by simpa using h1
      have hq : r.drop (e + 1) = q := by
        have h2 := congrArg (List.drop 1) hde
        simpa using h2
      rw [hz, hq]
  have hsplit : r = r.take e ++ bRBracket :: r.drop (e + 1) := by
    rw [← hd, List.take_append_drop]
  have hlen : (r.take e).length = e := by
    simp only [List.length_take]
    omega
  have hacc : v6.accepts .start (r.take e) = true := by
    have h := (ipv6Len_iff (r.take e) rbracket_v6 (r.drop (e + 1))).mp
    rw [← hsplit, hlen] at h
    exact h he
  refine ⟨?_, hd⟩
  rw [hd]
  conv_lhs => rw [hsplit]
  exact v6.scan_complete (fun x q hq st => by cases hq; exact v6_step_none rbracket_v6 st) _ _
    hacc

/-- The reader of an IP-literal ends where the reference's scanner ends it. -/
theorem ipLitAgrees : IpLitAgrees := by
  intro s
  cases s with
  | nil => rfl
  | cons b r =>
    simp only [ipLiteralLen, scanIpLiteral]
    by_cases hb : (b == bLBracket) = true
    · rw [ite_eq_left hb, ite_eq_left hb]
      by_cases hv : startsV r = true
      · rw [ite_eq_left hv, ite_eq_left hv]
        cases hs : scanIpvFuture r with
        | none => rfl
        | some q =>
          obtain ⟨a, rest⟩ := q
          obtain ⟨e, -⟩ := scanIpvFuture_sound hs
          simp only [Option.map_some]
          cases rest with
          | nil =>
            have h : r[a.length]? = none := by
              rw [e]
              simp
            simp [h]
          | cons c rest =>
            have h : r[a.length]? = some c := by
              rw [e]
              simp
            rw [h]
            by_cases hc : c = bRBracket
            · subst hc
              simp
            · have hc' : (c == bRBracket) = false := by simpa using hc
              simp [hc, hc']
      · rw [ite_eq_right hv, ite_eq_right hv]
        cases hl : ipv6Len r with
        | none =>
          simp only
          cases hs : v6.scan .start r with
          | none => rfl
          | some q =>
            obtain ⟨a, rest⟩ := q
            cases rest with
            | nil => rfl
            | cons c rest =>
              by_cases hc : c = bRBracket
              · exfalso
                subst hc
                obtain ⟨e, hacc⟩ := v6.scan_sound _ _ _ _ hs
                have h := (ipv6Len_iff a rbracket_v6 rest).mpr hacc
                rw [← e, hl] at h
                cases h
              · have hc' : (c == bRBracket) = false := by simpa using hc
                simp [hc']
        | some k =>
          simp only
          by_cases hk : r[k]? = some bRBracket
          · obtain ⟨hsc, hd⟩ := scan_of_ipv6Len hl hk
            have hlt : k < r.length := by
              by_contra h
              rw [List.getElem?_eq_none (by omega)] at hk
              cases hk
            have hlen : (r.take k).length = k := by
              simp only [List.length_take]
              omega
            rw [ite_eq_left hk, hsc, hd]
            simp [hlen]
          · rw [ite_eq_right hk]
            cases hs : v6.scan .start r with
            | none => rfl
            | some q =>
              obtain ⟨a, rest⟩ := q
              cases rest with
              | nil => rfl
              | cons c rest =>
                by_cases hc : c = bRBracket
                · exfalso
                  subst hc
                  obtain ⟨e, hacc⟩ := v6.scan_sound _ _ _ _ hs
                  have h := (ipv6Len_iff a rbracket_v6 rest).mpr hacc
                  rw [← e, hl] at h
                  have hka : k = a.length := by simpa using h
                  apply hk
                  rw [e, hka]
                  simp
                · have hc' : (c == bRBracket) = false := by simpa using hc
                  simp [hc']
    · have hb' : (b == bLBracket) = false := by simpa using hb
      simp [hb']

#print axioms ipv4RunLen_iff
#print axioms accepts_v4
#print axioms long_hex
#print axioms big_accepts
#print axioms pieces_iff
#print axioms ipv6Len_iff
#print axioms scan_of_ipv6Len
#print axioms ipLitAgrees

end Http1Bridge
