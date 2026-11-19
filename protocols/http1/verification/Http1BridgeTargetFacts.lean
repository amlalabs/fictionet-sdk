import Http1BridgeUriMirror

/-! # Bridge facts: the target readers of `uri.rs` and the reference parsers

The readers in `Http1BridgeUriMirror` read from the front to the longest run
they can take; the reference parsers of `Http1Reference.Target` read a whole
word. A reader that ends at the end of a word read the word as the reference
reads it: a run of path octets and `[ "?" query ]` (`pathQuery_full`), a host
and port (`hostPortM_full`), an authority (`authorityM_full`), an
absolute-URI (`absoluteM_full`) and the request-target (`target_word_sound`,
`target_word_complete`).

The IP-literal is the one place where the readers are not the reference's
scanner: `uri::ipv6_address` reads by pieces, the reference by an octet
machine. The facts here take their agreement, `IpLitAgrees`, as an argument;
`Http1BridgeIpLiteral` proves it. This file imports no translation. -/

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

/-! ## Runs of class octets and pct-encoded triplets -/

theorem pctLen_le (p : Http1Spec.Byte → Bool) (s : Http1Spec.Bytes) : pctLen p s ≤ s.length := by
  induction s using pctLen.induct p with
  | case1 => simp [pctLen_nil]
  | case2 x r hx ih =>
    rw [pctLen_cons, ite_eq_left hx]
    simp only [List.length_cons]
    omega
  | case3 x r hx ha ih =>
    rw [pctLen_cons, ite_eq_right hx, ite_eq_left ha]
    match r, ha, ih with
    | _ :: _ :: r', _, ih =>
      simp only [List.drop_succ_cons, List.drop_zero, List.length_cons] at ih ⊢
      omega
  | case4 x r hx ha =>
    rw [pctLen_cons, ite_eq_right hx, ite_eq_right ha]
    simp

/-- A run reads the whole input exactly when the input is a run. -/
theorem pctLen_full (p : Http1Spec.Byte → Bool) (hp : p bPercent = false) (s : Http1Spec.Bytes) :
    pctLen p s = s.length ↔ pctAll p s = true := by
  have hl := spanPct_len p s
  have hall : pctAll p s = true → spanPct p s = some (s, []) := fun ha => by
    have := spanPct_append hp ha (pctStop_nil p)
    rwa [List.append_nil] at this
  cases hs : spanPct p s with
  | none =>
    rw [hs] at hl
    obtain ⟨t, ht, -⟩ := hl
    constructor
    · intro h
      rw [h, List.drop_length] at ht
      cases ht
    · intro ha
      rw [hall ha] at hs
      cases hs
  | some q =>
    obtain ⟨a, r⟩ := q
    rw [hs] at hl
    obtain ⟨e, ha, -⟩ := spanPct_sound p s a r hs
    constructor
    · intro h
      rw [hl, e, List.length_append] at h
      have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      rw [e, List.append_nil]
      exact ha
    · intro h
      rw [hall h] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [hl, hs.1]

/-- `[ "?" query ]` at the front of what follows a path run. -/
theorem queryPartLen_le (s : Http1Spec.Bytes) : queryPartLen s ≤ s.length := by
  cases s with
  | nil => simp [queryPartLen]
  | cons x r =>
    have := pctLen_le isQueryChar r
    simp only [queryPartLen, List.length_cons]
    split <;> omega

/-- A path run and `[ "?" query ]` read the whole input exactly when the
reference's `scanPathQuery` reads it. -/
theorem pathQuery_full (s : Http1Spec.Bytes) :
    pctLen isPathChar s + queryPartLen (s.drop (pctLen isPathChar s)) = s.length ↔
      (scanPathQuery s).isSome = true := by
  have hl := spanPct_len isPathChar s
  unfold scanPathQuery
  cases hs : spanPct isPathChar s with
  | none =>
    rw [hs] at hl
    obtain ⟨t, ht, -⟩ := hl
    rw [ht]
    simp only [queryPartLen, Option.isSome_none, Bool.false_eq_true, iff_false]
    have hle := pctLen_le isPathChar s
    have hlen := congrArg List.length ht
    simp only [List.length_drop, List.length_cons] at hlen
    have : (bPercent == bQuestion) = false := by decide
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    omega
  | some q =>
    obtain ⟨a, r⟩ := q
    rw [hs] at hl
    simp only at hl
    obtain ⟨e, -, -⟩ := spanPct_sound isPathChar s a r hs
    have hd : s.drop (pctLen isPathChar s) = r := by
      rw [hl, e, List.drop_left]
    rw [hd, hl, e, List.length_append]
    cases r with
    | nil => simp [queryPartLen]
    | cons c q =>
      simp only [queryPartLen, List.length_cons]
      by_cases hc : c = bQuestion
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and]
        rw [queryB]
        constructor
        · intro h
          have : pctLen isQueryChar q = q.length := by omega
          rw [(pctLen_full isQueryChar queryChar_not_pct q).mp this]
          rfl
        · intro h
          have h' : pctAll isQueryChar q = true := by
            cases hq : pctAll isQueryChar q with
            | true => rfl
            | false => simp [hq] at h
          rw [(pctLen_full isQueryChar queryChar_not_pct q).mpr h']
          omega
      · have hc' : (c == bQuestion) = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte, Bool.false_and, Option.isSome_none,
          iff_false]
        omega

/-! ## The host -/

/-- The reader of an IP-literal ends where the reference's scanner ends it
(`Http1BridgeIpLiteral` proves this). -/
def IpLitAgrees : Prop := ∀ s, ipLiteralLen s = (scanIpLiteral s).map (fun p => p.1.length)

theorem hostLen_of_scan (hip : IpLitAgrees) {s h r : Http1Spec.Bytes}
    (hs : scanHost s = some (h, r)) : hostLen s = some h.length := by
  unfold hostLen
  unfold scanHost at hs
  cases hb : startsBracket s with
  | true =>
    rw [hb] at hs
    simp only [↓reduceIte] at hs
    simp only [↓reduceIte]
    rw [hip, hs]
    rfl
  | false =>
    rw [hb] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hl := spanPct_len isRegChar s
    rw [hs] at hl
    simp only at hl
    rw [hl]

theorem scan_of_hostLen (hip : IpLitAgrees) {s : Http1Spec.Bytes} {n : Nat}
    (hn : hostLen s = some n) :
    scanHost s = some (s.take n, s.drop n) ∨
      (startsBracket s = false ∧ ∃ t, s.drop n = bPercent :: t) := by
  unfold hostLen at hn
  unfold scanHost
  cases hb : startsBracket s with
  | true =>
    rw [hb] at hn
    simp only [↓reduceIte] at hn
    rw [hip] at hn
    left
    simp only [↓reduceIte]
    cases hs : scanIpLiteral s with
    | none => rw [hs] at hn; cases hn
    | some q =>
      obtain ⟨h, r⟩ := q
      rw [hs] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      obtain ⟨e, -⟩ := scanIpLiteral_sound hs
      subst hn
      rw [e, List.take_left, List.drop_left]
  | false =>
    rw [hb] at hn
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hl := spanPct_len isRegChar s
    cases hs : spanPct isRegChar s with
    | none =>
      rw [hs] at hl
      obtain ⟨t, ht, -⟩ := hl
      right
      rw [← hn]
      refine ⟨?_, t, ht⟩
      simp
    | some q =>
      obtain ⟨a, r⟩ := q
      rw [hs] at hl
      simp only at hl
      obtain ⟨e, -, -⟩ := spanPct_sound isRegChar s a r hs
      left
      rw [← hn, hl, e, List.take_left, List.drop_left]

/-! ## Host and port -/

/-- What `hostPortM` gives for a host and port the reference reads. -/
def hpOf (h : Http1Spec.Bytes) : Option Http1Spec.Bytes → Nat × Nat × Nat × Bool
  | some d => (h.length, h.length + 1, h.length + 1 + d.length, true)
  | none => (h.length, h.length, h.length, false)

theorem hostPortM_of_scan (hip : IpLitAgrees) {s h : Http1Spec.Bytes} {p : Option Http1Spec.Bytes}
    {rest : Http1Spec.Bytes} (hs : scanHostPort s = some (h, p, rest)) :
    hostPortM s = some (hpOf h p) := by
  unfold scanHostPort at hs
  cases hsh : scanHost s with
  | none => rw [hsh] at hs; cases hs
  | some q =>
    obtain ⟨h0, r0⟩ := q
    rw [hsh] at hs
    obtain ⟨e, -, -⟩ := scanHost_sound hsh
    unfold hostPortM
    rw [hostLen_of_scan hip hsh]
    simp only
    cases r0 with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      rw [e, List.append_nil]
      simp [hpOf]
    | cons c r =>
      have hat : s[h0.length]? = some c := by rw [e]; simp
      rw [hat]
      by_cases hc : c = bColon
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        have hd : s.drop (h0.length + 1) = r := by rw [e]; simp
        simp only [↓reduceIte, hd, hpOf]
      · have hc' : (c == bColon) = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        have hne : ¬ (some c = some bColon) := by simpa using hc
        simp only [hne, ↓reduceIte, hpOf]

theorem drop_head {s : Http1Spec.Bytes} {n : Nat} {c : Http1Spec.Byte} {r : Http1Spec.Bytes}
    (hd : s.drop n = c :: r) : s[n]? = some c ∧ s.drop (n + 1) = r ∧ s.length = n + 1 + r.length := by
  have h1 : s[n]? = (s.drop n)[0]? := by simp
  have h2 : s.drop (n + 1) = (s.drop n).drop 1 := by simp [List.drop_drop]
  have hlen := congrArg List.length hd
  simp only [List.length_drop, List.length_cons] at hlen
  refine ⟨by rw [h1, hd]; rfl, by rw [h2, hd]; rfl, ?_⟩
  have : n < s.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at hd
    cases hd
  omega

theorem drop_nil_len {s : Http1Spec.Bytes} {n : Nat} (hd : s.drop n = []) : s.length ≤ n := by
  have := congrArg List.length hd
  simp only [List.length_drop, List.length_nil] at this
  omega

/-- A host and port that the reader reads to the end of the input is one the
reference reads. -/
theorem scan_of_hostPortM_full (hip : IpLitAgrees) {s : Http1Spec.Bytes}
    {q : Nat × Nat × Nat × Bool} (hq : hostPortM s = some q) (he : q.2.2.1 = s.length) :
    ∃ h p, scanHostPort s = some (h, p, []) ∧ hpOf h p = q ∧ s = h ++ portTail p := by
  unfold hostPortM at hq
  cases hl : hostLen s with
  | none => rw [hl] at hq; cases hq
  | some n =>
    rw [hl] at hq
    simp only at hq
    rcases scan_of_hostLen hip hl with hs | ⟨hb, t, ht⟩
    · cases hd : s.drop n with
      | nil =>
        have hat : s[n]? = none := List.getElem?_eq_none (drop_nil_len hd)
        rw [hat] at hq
        simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq] at hq
        subst hq
        simp only at he
        have htk : s.take n = s := List.take_of_length_le (by omega)
        have hsp : scanHostPort s = some (s, none, []) := by
          unfold scanHostPort
          rw [hs, hd, htk]
        refine ⟨s, none, hsp, ?_, by simp [portTail]⟩
        simp [hpOf, he]
      | cons c r =>
        obtain ⟨hat, hdr, hlen⟩ := drop_head hd
        rw [hat] at hq
        by_cases hc : c = bColon
        · subst hc
          simp only [↓reduceIte, Option.some.injEq] at hq
          subst hq
          rw [hdr] at he
          simp only at he
          have h2 : (r.takeWhile isDigit).length = r.length := by omega
          have hall : r.takeWhile isDigit = r :=
            List.IsPrefix.eq_of_length (List.takeWhile_prefix _) h2
          have hdw : r.dropWhile isDigit = [] := by
            have e3 := List.takeWhile_append_dropWhile (p := isDigit) (l := r)
            rw [hall] at e3
            have := congrArg List.length e3
            rw [List.length_append] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          have hsp : scanHostPort s = some (s.take n, some r, []) := by
            unfold scanHostPort
            rw [hs, hd]
            simp only [beq_self_eq_true, ↓reduceIte, hall, hdw]
          have hn : (s.take n).length = n := by simp; omega
          refine ⟨s.take n, some r, hsp, ?_, ?_⟩
          · simp only [hpOf, hn, hdr, hall]
          · simp only [portTail]
            have e := List.take_append_drop n s
            rw [hd] at e
            exact e.symm
        · have hne : ¬ (some c = some bColon) := by simpa using hc
          simp only [hne, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          exfalso
          simp only at he
          omega
    · exfalso
      obtain ⟨hat, -, hlen⟩ := drop_head ht
      rw [hat] at hq
      have hne : ¬ (some bPercent = some bColon) := by decide
      simp only [hne, ↓reduceIte, Option.some.injEq] at hq
      subst hq
      simp only at he
      omega


/-! ## Host and port followed by anything but "%" -/

theorem hostLen_le (hip : IpLitAgrees) {s : Http1Spec.Bytes} {n : Nat}
    (hn : hostLen s = some n) : n ≤ s.length := by
  unfold hostLen at hn
  split at hn
  · rw [hip] at hn
    cases hs : scanIpLiteral s with
    | none => rw [hs] at hn; cases hn
    | some q =>
      obtain ⟨h, r⟩ := q
      rw [hs] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      obtain ⟨e, -⟩ := scanIpLiteral_sound hs
      rw [← hn, e, List.length_append]
      omega
  · simp only [Option.some.injEq] at hn
    rw [← hn]
    exact pctLen_le _ _

theorem pctAt_ne {x : Http1Spec.Byte} {r : Http1Spec.Bytes} (h : x ≠ bPercent) :
    pctAt (x :: r) = false := by
  match r with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp [pctAt, h]

theorem dropWhile_eq_drop (p : Http1Spec.Byte → Bool) (r : Http1Spec.Bytes) :
    r.dropWhile p = r.drop (r.takeWhile p).length := by
  have e := List.takeWhile_append_dropWhile (p := p) (l := r)
  have h : (r.takeWhile p ++ r.dropWhile p).drop (r.takeWhile p).length = r.dropWhile p :=
    List.drop_left
  rw [e] at h
  exact h.symm

/-- A host and port the reader reads, followed by anything but "%", is the
reference's, with what follows it. -/
theorem scan_of_hostPortM (hip : IpLitAgrees) {s : Http1Spec.Bytes}
    {q : Nat × Nat × Nat × Bool} (hq : hostPortM s = some q)
    (hnp : ∀ t, s.drop q.2.2.1 ≠ bPercent :: t) :
    ∃ h p, scanHostPort s = some (h, p, s.drop q.2.2.1) ∧ hpOf h p = q ∧
      s = h ++ portTail p ++ s.drop q.2.2.1 := by
  unfold hostPortM at hq
  cases hl : hostLen s with
  | none => rw [hl] at hq; cases hq
  | some n =>
    rw [hl] at hq
    simp only at hq
    rcases scan_of_hostLen hip hl with hs | ⟨hb, t, ht⟩
    · cases hd : s.drop n with
      | nil =>
        have hat : s[n]? = none := List.getElem?_eq_none (drop_nil_len hd)
        rw [hat] at hq
        simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq] at hq
        subst hq
        have htk : s.take n = s := List.take_of_length_le (drop_nil_len hd)
        have hsp : scanHostPort s = some (s, none, []) := by
          unfold scanHostPort
          rw [hs, hd, htk]
        have hn : n = s.length := Nat.le_antisymm (hostLen_le hip hl) (drop_nil_len hd)
        simp only [hd]
        refine ⟨s, none, hsp, ?_, by simp [portTail]⟩
        simp [hpOf, hn]
      | cons c r =>
        obtain ⟨hat, hdr, hlen⟩ := drop_head hd
        rw [hat] at hq
        have hn : (s.take n).length = n := by simp; omega
        by_cases hc : c = bColon
        · subst hc
          simp only [↓reduceIte, Option.some.injEq] at hq
          subst hq
          simp only
          rw [hdr]
          have hrest : s.drop (n + 1 + (r.takeWhile isDigit).length) = r.dropWhile isDigit := by
            rw [← List.drop_drop, hdr, dropWhile_eq_drop]
          rw [hrest]
          have hsp : scanHostPort s = some (s.take n, some (r.takeWhile isDigit),
              r.dropWhile isDigit) := by
            unfold scanHostPort
            rw [hs, hd]
            simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨s.take n, some (r.takeWhile isDigit), hsp, ?_, ?_⟩
          · simp only [hpOf, hn]
          · simp only [portTail]
            have e := List.take_append_drop n s
            rw [hd] at e
            conv_lhs => rw [← e]
            simp only [List.append_assoc, List.cons_append, List.takeWhile_append_dropWhile]
        · have hne : ¬ (some c = some bColon) := by simpa using hc
          simp only [hne, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          simp only
          rw [hd]
          have hc' : (c == bColon) = false := by simpa using hc
          have hsp : scanHostPort s = some (s.take n, none, c :: r) := by
            unfold scanHostPort
            rw [hs, hd]
            simp only [hc', Bool.false_eq_true, ↓reduceIte]
          refine ⟨s.take n, none, hsp, by simp only [hpOf, hn], ?_⟩
          simp only [portTail, List.append_nil]
          have e := List.take_append_drop n s
          rw [hd] at e
          exact e.symm
    · exfalso
      obtain ⟨hat, -, -⟩ := drop_head ht
      rw [hat] at hq
      have hne : ¬ (some bPercent = some bColon) := by decide
      simp only [hne, ↓reduceIte, Option.some.injEq] at hq
      subst hq
      exact hnp t ht

/-! ## The lead of an authority (`uri::lead`) -/

/-- The run of userinfo octets at the front is all DIGITs. -/
def allDigitsRun (s : Http1Spec.Bytes) : Bool := (s.take (pctLen isUserChar s)).all isDigit

theorem user_eq (x : Http1Spec.Byte) : isUserChar x = (isRegChar x || x == bColon) := rfl

theorem colon_not_reg : isRegChar bColon = false := by decide

theorem pct_not_user : isUserChar bPercent = false := by decide

theorem pctAt_head {x : Http1Spec.Byte} {r : Http1Spec.Bytes} (h : pctAt (x :: r) = true) :
    x = bPercent ∧ ∃ h1 h2 r', r = h1 :: h2 :: r' := by
  match r, h with
  | h1 :: h2 :: r', h =>
    simp only [pctAt, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h1, h2, r', rfl⟩

/-- After the first ":" the lead reads the userinfo run and notes whether it is
all DIGITs. -/
theorem leadGo_seen : ∀ (n : Nat) (s : Http1Spec.Bytes), s.length ≤ n → ∀ pos colon digits,
    leadGo s pos colon true digits =
      (pos + pctLen isUserChar s, colon, true, digits && allDigitsRun s) := by
  intro n
  induction n with
  | zero =>
    intro s hs pos colon digits
    match s, hs with
    | [], _ => simp [leadGo, pctLen_nil, allDigitsRun]
  | succ n ih =>
    intro s hs pos colon digits
    match s, hs with
    | [], _ => simp [leadGo, pctLen_nil, allDigitsRun]
    | x :: r, hs =>
      simp only [List.length_cons] at hs
      rw [leadGo]
      by_cases hc : x = bColon
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih r (by omega)]
        have hu : pctLen isUserChar (bColon :: r) = pctLen isUserChar r + 1 := by
          rw [pctLen_cons]
          simp only [show isUserChar bColon = true by decide, ↓reduceIte]
        simp only [allDigitsRun, hu, List.take_succ_cons, List.all_cons,
          show isDigit bColon = false by decide, Bool.false_and, Bool.and_false]
        simp only [Prod.mk.injEq, and_true]
        omega
      · have hc' : (x == bColon) = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte]
        by_cases hr : isRegChar x = true
        · simp only [hr, ↓reduceIte, Bool.not_true, Bool.false_or]
          rw [ih r (by omega)]
          have hu : pctLen isUserChar (x :: r) = pctLen isUserChar r + 1 := by
            rw [pctLen_cons]
            simp only [user_eq, hr, Bool.true_or, ↓reduceIte]
          simp only [allDigitsRun, hu, List.take_succ_cons, List.all_cons, Bool.and_assoc,
            Prod.mk.injEq, and_true]
          omega
        · have hr' : isRegChar x = false := by simpa using hr
          have hux : isUserChar x = false := by simp [user_eq, hr', hc']
          simp only [hr', Bool.false_eq_true, ↓reduceIte]
          by_cases hp : pctAt (x :: r) = true
          · simp only [hp, ↓reduceIte, Bool.not_true, Bool.and_false]
            obtain ⟨rfl, h1, h2, r', rfl⟩ := pctAt_head hp
            rw [ih _ (by simp at hs ⊢; omega)]
            have hu : pctLen isUserChar (bPercent :: h1 :: h2 :: r') =
                pctLen isUserChar ((h1 :: h2 :: r').drop 2) + 3 := by
              rw [pctLen_cons]
              simp only [pct_not_user, hp, Bool.false_eq_true, ↓reduceIte]
            simp only [allDigitsRun, hu, List.all_cons, List.take_succ_cons,
              show isDigit bPercent = false by decide, Bool.false_and, Bool.and_false,
              Prod.mk.injEq, and_true]
            simp only [List.drop_succ_cons, List.drop_zero]
            omega
          · have hp' : pctAt (x :: r) = false := by simpa using hp
            simp only [hp', Bool.false_eq_true, ↓reduceIte]
            have hu : pctLen isUserChar (x :: r) = 0 := by
              rw [pctLen_cons]
              simp only [hux, hp', Bool.false_eq_true, ↓reduceIte]
            simp [allDigitsRun, hu]

/-- Before the first ":" the lead reads a reg-name run; at a ":" it goes on
as `leadGo_seen` says; at anything else it stops. -/
theorem leadGo_unseen : ∀ (n : Nat) (s : Http1Spec.Bytes), s.length ≤ n → ∀ pos colon digits,
    leadGo s pos colon false digits =
      if s[pctLen isRegChar s]? = some bColon then
        (pos + pctLen isRegChar s + 1 + pctLen isUserChar (s.drop (pctLen isRegChar s + 1)),
          pos + pctLen isRegChar s, true,
          digits && allDigitsRun (s.drop (pctLen isRegChar s + 1)))
      else (pos + pctLen isRegChar s, colon, false, digits) := by
  intro n
  induction n with
  | zero =>
    intro s hs pos colon digits
    match s, hs with
    | [], _ => simp [leadGo, pctLen_nil]
  | succ n ih =>
    intro s hs pos colon digits
    match s, hs with
    | [], _ => simp [leadGo, pctLen_nil]
    | x :: r, hs =>
      simp only [List.length_cons] at hs
      rw [leadGo]
      by_cases hc : x = bColon
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        rw [leadGo_seen r.length r le_rfl]
        have hk : pctLen isRegChar (bColon :: r) = 0 := by
          rw [pctLen_cons]
          simp only [colon_not_reg, pctAt_ne (show bColon ≠ bPercent by decide), Bool.false_eq_true,
            ↓reduceIte]
        simp [hk]
      · have hc' : (x == bColon) = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte]
        by_cases hr : isRegChar x = true
        · simp only [hr, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true]
          rw [ih r (by omega)]
          have hk : pctLen isRegChar (x :: r) = pctLen isRegChar r + 1 := by
            rw [pctLen_cons]
            simp only [hr, ↓reduceIte]
          rw [hk]
          have e1 : (x :: r)[pctLen isRegChar r + 1]? = r[pctLen isRegChar r]? := by simp
          have e2 : (x :: r).drop (pctLen isRegChar r + 1 + 1) = r.drop (pctLen isRegChar r + 1) := by
            simp
          rw [e1, e2]
          split <;> simp only [Prod.mk.injEq, and_true] <;> omega
        · have hr' : isRegChar x = false := by simpa using hr
          simp only [hr', Bool.false_eq_true, ↓reduceIte]
          by_cases hp : pctAt (x :: r) = true
          · simp only [hp, ↓reduceIte, Bool.not_false, Bool.and_true]
            obtain ⟨rfl, h1, h2, r', rfl⟩ := pctAt_head hp
            rw [ih _ (by simp at hs ⊢; omega)]
            have hk : pctLen isRegChar (bPercent :: h1 :: h2 :: r') =
                pctLen isRegChar r' + 3 := by
              rw [pctLen_cons]
              simp only [show isRegChar bPercent = false by decide, hp, Bool.false_eq_true,
                ↓reduceIte, List.drop_succ_cons, List.drop_zero]
            rw [hk]
            simp only [List.drop_succ_cons, List.drop_zero]
            have e1 : (bPercent :: h1 :: h2 :: r')[pctLen isRegChar r' + 3]? =
                r'[pctLen isRegChar r']? := by simp
            rw [e1]
            split <;> simp only [Prod.mk.injEq, and_true] <;> omega
          · have hp' : pctAt (x :: r) = false := by simpa using hp
            simp only [hp', Bool.false_eq_true, ↓reduceIte]
            have hk : pctLen isRegChar (x :: r) = 0 := by
              rw [pctLen_cons]
              simp only [hr', hp', Bool.false_eq_true, ↓reduceIte]
            simp [hk, hc]

/-- `uri::lead`: the reg-name run, then a ":" and the userinfo run after it
(the lead and whether that run is all DIGITs), or the run alone. -/
theorem leadM_eq (s : Http1Spec.Bytes) :
    leadM s =
      if s[pctLen isRegChar s]? = some bColon then
        (pctLen isRegChar s + 1 + pctLen isUserChar (s.drop (pctLen isRegChar s + 1)),
          pctLen isRegChar s, allDigitsRun (s.drop (pctLen isRegChar s + 1)))
      else (pctLen isRegChar s, pctLen isRegChar s, true) := by
  unfold leadM
  rw [leadGo_unseen s.length s le_rfl]
  by_cases h : s[pctLen isRegChar s]? = some bColon <;> simp [h]

#print axioms pctLen_full
#print axioms pathQuery_full
#print axioms hostLen_of_scan
#print axioms scan_of_hostLen
#print axioms hostPortM_of_scan
#print axioms scan_of_hostPortM_full
#print axioms hostLen_le
#print axioms scan_of_hostPortM
#print axioms leadGo_seen
#print axioms leadGo_unseen
#print axioms leadM_eq

end Http1Bridge
