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

end Http1Bridge
