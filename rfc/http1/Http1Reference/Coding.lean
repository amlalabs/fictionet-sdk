import Http1Reference.Token
import Http1Reference.ListSyntax

/-!
# Transfer codings and Transfer-Encoding (RFC 9110 10.1.4, RFC 9112 6.1)

A scanner that reads one transfer-coding with its parameters at the front of a
list in one forward pass, and the Transfer-Encoding field value as a recipient
reads it and as a sender generates it (RFC 9110 5.6.1, 5.6.3).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## BWS -/

/-- The language BWS stands for on each side. -/
def bwsLang (bws : Bool) : Lang := if bws then BWS else lit []

/-- Skip BWS where the side accepts it. -/
def skipBws (bws : Bool) (s : Bytes) : Bytes := if bws then s.dropWhile isWsp else s

theorem bwsLang_ows {bws : Bool} {w : Bytes} (h : bwsLang bws w) : OWS w := by
  cases bws
  · have hw : w = [] := h
    rw [hw]
    exact ows_nil
  · exact h

theorem skipBws_sound (bws : Bool) (s : Bytes) : ∃ w, s = w ++ skipBws bws s ∧ bwsLang bws w := by
  cases bws
  · exact ⟨[], rfl, rfl⟩
  · exact ⟨s.takeWhile isWsp, List.takeWhile_append_dropWhile.symm, ows_takeWhile s⟩

theorem skipBws_append (bws : Bool) (w t : Bytes) (hw : bwsLang bws w)
    (ht : ∀ x r, t = x :: r → isWsp x = false) : skipBws bws (w ++ t) = t := by
  cases bws
  · have hw' : w = [] := hw
    rw [hw']
    rfl
  · have hw' : w.all isWsp = true := (ows_iff w).mp hw
    simp only [skipBws, ite_true]
    rw [dropWhile_append_all isWsp t w hw', dropWhile_of_head isWsp t ht]

/-! ## What octets start with -/

/-- Optional whitespace and then an octet that is not a tchar: no tchar at the
front. -/
theorem ows_sep_head (w : Bytes) (y : Byte) (t : Bytes) (hw : OWS w) (hy : isTchar y = false) :
    ∀ x r, w ++ y :: t = x :: r → isTchar x = false := by
  intro x r h
  cases w with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact h.1 ▸ hy
  | cons c w' =>
    simp only [List.cons_append, List.cons.injEq] at h
    have hc := (ows_iff _).mp hw
    simp only [List.all_cons, Bool.and_eq_true] at hc
    exact isWsp_not_tchar x (h.1 ▸ hc.1)

/-- A token and then anything: a tchar at the front. -/
theorem token_append_head (n t : Bytes) (hn : token n) :
    ∀ x r, n ++ t = x :: r → isTchar x = true := by
  obtain ⟨hne, hall⟩ := (token_iff n).mp hn
  cases n with
  | nil => exact absurd rfl hne
  | cons c n' =>
    intro x r h
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact h.1 ▸ hall.1

/-- `token / quoted-string` does not start with whitespace. -/
theorem tokenOrQuoted_head {raw v : Bytes} (h : TokenOrQuoted raw v) (t : Bytes) :
    ∀ x r, raw ++ t = x :: r → isWsp x = false := by
  intro x r hx
  rcases h with ⟨ht, _⟩ | ⟨body, rfl, _⟩
  · exact (isTchar_head x (token_append_head raw t ht x r hx)).2
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hx
    rw [← hx.1]
    decide

/-- After an element of a list, the first octet that is not whitespace is not a
semicolon. -/
theorem sep_not_semi {rest : Bytes} (h : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) :
    ∀ x r, rest.dropWhile isWsp = x :: r → x ≠ bSemi := by
  intro x r hx
  rcases h with rfl | ⟨w, r', hw, rfl⟩
  · cases hx
  · rw [dropWhile_append_all isWsp _ w ((ows_iff _).mp hw)] at hx
    simp only [List.dropWhile_cons, isWsp_comma, Bool.false_eq_true, ite_false,
      List.cons.injEq] at hx
    rw [← hx.1]
    decide

/-- Octets whose first non-whitespace octet is `y`: whitespace, `y`, whitespace,
and what follows it. -/
theorem split_at_sep_ows {s r : Bytes} {y : Byte} (hd : s.dropWhile isWsp = y :: r) :
    ∃ w1 w2, OWS w1 ∧ OWS w2 ∧ s = w1 ++ [y] ++ w2 ++ r.dropWhile isWsp :=
  ⟨_, _, ows_takeWhile s, ows_takeWhile r, split_at_sep hd⟩

/-! ## One parameter -/

/-- After a parameter name: `BWS "=" BWS ( token / quoted-string )`, the value
and what follows it. -/
def scanParamValue (bws : Bool) (s : Bytes) : Option (Bytes × Bytes) :=
  match skipBws bws s with
  | [] => none
  | e :: b => if e == bEq then scanTokenOrQuoted (skipBws bws b) else none

theorem scanParamValue_sound (bws : Bool) (s v rest : Bytes)
    (h : scanParamValue bws s = some (v, rest)) :
    ∃ w1 w2 raw, s = w1 ++ [bEq] ++ w2 ++ raw ++ rest ∧ bwsLang bws w1 ∧ bwsLang bws w2 ∧
      TokenOrQuoted raw v := by
  unfold scanParamValue at h
  split at h
  · cases h
  · rename_i e b hs
    split at h
    · rename_i he
      have he' : e = bEq := by simpa using he
      subst he'
      obtain ⟨w1, h1, hw1⟩ := skipBws_sound bws s
      obtain ⟨w2, h2, hw2⟩ := skipBws_sound bws b
      obtain ⟨raw, h3, hT, _⟩ := (scanTokenOrQuoted_iff _ v rest).mp h
      refine ⟨w1, w2, raw, h1.trans ?_, hw1, hw2, hT⟩
      rw [hs, h2, h3]
      simp
    · cases h

theorem scanParamValue_append (bws : Bool) (w1 w2 raw v rest : Bytes) (hw1 : bwsLang bws w1)
    (hw2 : bwsLang bws w2) (hT : TokenOrQuoted raw v)
    (hr : token raw → ∀ x r, rest = x :: r → isTchar x = false) :
    scanParamValue bws (w1 ++ [bEq] ++ w2 ++ raw ++ rest) = some (v, rest) := by
  have e1 : skipBws bws (w1 ++ [bEq] ++ w2 ++ raw ++ rest) = bEq :: (w2 ++ (raw ++ rest)) := by
    rw [show w1 ++ [bEq] ++ w2 ++ raw ++ rest = w1 ++ bEq :: (w2 ++ (raw ++ rest)) by simp]
    refine skipBws_append bws w1 _ hw1 ?_
    intro x r h
    cases h
    decide
  have e2 : skipBws bws (w2 ++ (raw ++ rest)) = raw ++ rest :=
    skipBws_append bws w2 _ hw2 (tokenOrQuoted_head hT rest)
  rw [scanParamValue, e1]
  simp only [beq_self_eq_true, ite_true, e2]
  exact (scanTokenOrQuoted_iff _ v rest).mpr ⟨raw, rfl, hT, hr⟩

/-! ## A run of parameters -/

/-- Where a run of transfer parameters stopped. -/
inductive ParamsEnd where
  /-- Something that is not a parameter follows: the octets left, with the
  whitespace that was skipped to look for a ";". -/
  | rest (rest : Bytes)
  /-- A parameter named "q" follows, where the caller reads a weight (RFC 9110
  10.1.4): the octets after the name. -/
  | weight (after : Bytes)

/-- `*( OWS ";" OWS transfer-parameter )` at the front: the parameters and where
the run stopped. With `qWeight`, a parameter named "q" stops the run: in TE it is
the weight, not a parameter of the coding (RFC 9110 10.1.4). The fuel is one more
than the octets left; each round consumes a semicolon. -/
def scanParams (bws qWeight : Bool) : Nat → Bytes → Option (List (Bytes × Bytes) × ParamsEnd)
  | 0, _ => none
  | fuel + 1, s =>
    match s.dropWhile isWsp with
    | [] => some ([], .rest s)
    | x :: r =>
      if x == bSemi then
        let t := scanToken (r.dropWhile isWsp)
        if t.1.isEmpty then none
        else if qWeight && ciEq t.1 (str "q") then some ([], .weight t.2)
        else
          match scanParamValue bws t.2 with
          | none => none
          | some (v, rest) =>
            (scanParams bws qWeight fuel rest).map (fun p => ((t.1, v) :: p.1, p.2))
      else some ([], .rest s)

/-- No ";" where a parameter would start: the run is empty. -/
theorem scanParams_stop (bws qw : Bool) (fuel : Nat) (s : Bytes)
    (h : ∀ x r, s.dropWhile isWsp = x :: r → x ≠ bSemi) :
    scanParams bws qw (fuel + 1) s = some ([], .rest s) := by
  rw [scanParams]
  split
  · rfl
  · rename_i x r hd
    simp [h x r hd]

/-- One round on a parameter that is not a weight. -/
theorem scanParams_param (bws qw : Bool) (fuel : Nat) (w1 w2 n after v rest : Bytes)
    (hw1 : OWS w1) (hw2 : OWS w2) (hn : token n)
    (ha : ∀ x r, after = x :: r → isTchar x = false)
    (hq : (qw && ciEq n (str "q")) = false) (hv : scanParamValue bws after = some (v, rest)) :
    scanParams bws qw (fuel + 1) (w1 ++ [bSemi] ++ w2 ++ n ++ after) =
      (scanParams bws qw fuel rest).map (fun p => ((n, v) :: p.1, p.2)) := by
  obtain ⟨hne, hall⟩ := (token_iff n).mp hn
  obtain ⟨hd1, hd2⟩ := dropWhile_sep bSemi (by decide) w1 w2 n after hw1 hw2
  have hd3 : (n ++ after).dropWhile isWsp = n ++ after :=
    dropWhile_of_head isWsp _ (fun x r h => (isTchar_head x (token_append_head n after hn x r h)).2)
  have ht : scanToken (n ++ after) = (n, after) := scanToken_append n after hall ha
  have hne' : n.isEmpty = false := by
    cases n with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  rw [scanParams, hd1]
  simp only [beq_self_eq_true, ite_true, hd2, hd3, ht, hne', hq, hv, Bool.false_eq_true, ite_false]

/-- One round on a weight. -/
theorem scanParams_weight (bws : Bool) (fuel : Nat) (w1 w2 n after : Bytes)
    (hw1 : OWS w1) (hw2 : OWS w2) (hn : token n)
    (ha : ∀ x r, after = x :: r → isTchar x = false) (hq : ciEq n (str "q") = true) :
    scanParams bws true (fuel + 1) (w1 ++ [bSemi] ++ w2 ++ n ++ after) =
      some ([], .weight after) := by
  obtain ⟨hne, hall⟩ := (token_iff n).mp hn
  obtain ⟨hd1, hd2⟩ := dropWhile_sep bSemi (by decide) w1 w2 n after hw1 hw2
  have hd3 : (n ++ after).dropWhile isWsp = n ++ after :=
    dropWhile_of_head isWsp _ (fun x r h => (isTchar_head x (token_append_head n after hn x r h)).2)
  have ht : scanToken (n ++ after) = (n, after) := scanToken_append n after hall ha
  have hne' : n.isEmpty = false := by
    cases n with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  rw [scanParams, hd1]
  simp only [beq_self_eq_true, ite_true, hd2, hd3, ht, hne', hq, Bool.and_self, Bool.false_eq_true,
    ite_false]

/-- What a run of parameters and then `tail` starts with is not a tchar, when
`tail` does not start with one. -/
theorem transferParams_head {B : Lang} {praw : Bytes} {ps : List (Bytes × Bytes)}
    (hP : TransferParams B praw ps) (tail : Bytes)
    (ht : ∀ x r, tail = x :: r → isTchar x = false) :
    ∀ x r, praw ++ tail = x :: r → isTchar x = false := by
  cases hP with
  | nil => simpa using ht
  | @cons w1 w2 x' rest nv ps hw1 hw2 _ _ =>
    intro x r h
    rw [show w1 ++ [bSemi] ++ w2 ++ x' ++ rest ++ tail =
      w1 ++ bSemi :: (w2 ++ x' ++ rest ++ tail) by simp] at h
    exact ows_sep_head w1 bSemi _ hw1 (by decide) x r h

theorem transferParams_length {B : Lang} {praw : Bytes} {ps : List (Bytes × Bytes)}
    (hP : TransferParams B praw ps) : ps.length ≤ praw.length := by
  induction hP with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ ih =>
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- What the scanner returns is a run of parameters at the front. When it stops
on a weight, the weight's `OWS ";" OWS` and its name "q" follow the run. With
`qWeight`, no parameter of the run is named "q". -/
theorem scanParams_sound (bws qw : Bool) :
    ∀ (fuel : Nat) (s : Bytes) (ps : List (Bytes × Bytes)) (e : ParamsEnd),
      scanParams bws qw fuel s = some (ps, e) →
      (∀ p ∈ ps, (qw && ciEq p.1 (str "q")) = false) ∧
      (∀ rest, e = .rest rest → ∃ praw, s = praw ++ rest ∧ TransferParams (bwsLang bws) praw ps) ∧
      (∀ after, e = .weight after → qw = true ∧ ∃ praw w1 w2 n,
        s = praw ++ (w1 ++ [bSemi] ++ w2 ++ n ++ after) ∧ TransferParams (bwsLang bws) praw ps ∧
          OWS w1 ∧ OWS w2 ∧ token n ∧ ciEq n (str "q") = true)
  | 0, _, _, _, h => by simp [scanParams] at h
  | fuel + 1, s, ps, e, h => by
    rw [scanParams] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp, ?_, ?_⟩
      · intro rest h
        cases h
        exact ⟨[], rfl, .nil⟩
      · intro after h
        cases h
    · rename_i x r hd
      split at h
      · rename_i hx
        have hx' : x = bSemi := by simpa using hx
        subst hx'
        obtain ⟨w1, w2, hw1, hw2, hs⟩ := split_at_sep_ows hd
        obtain ⟨hts, htall, _⟩ := scanToken_spec (r.dropWhile isWsp)
        generalize scanToken (r.dropWhile isWsp) = t at h hts htall
        obtain ⟨n, after⟩ := t
        simp only at h hts htall
        rw [hts] at hs
        split at h
        · cases h
        · rename_i hne
          have hn : token n := (token_iff n).mpr ⟨fun hv => by simp [hv] at hne, htall⟩
          split at h
          · rename_i hq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true] at hq
            refine ⟨by simp, ?_, ?_⟩
            · intro rest h
              cases h
            · intro after' h
              cases h
              exact ⟨hq.1, [], w1, w2, n, by rw [hs]; simp, .nil, hw1, hw2, hn, hq.2⟩
          · rename_i hq
            cases hv : scanParamValue bws after with
            | none => simp [hv] at h
            | some p =>
              obtain ⟨v, rest1⟩ := p
              simp only [hv] at h
              cases hrec : scanParams bws qw fuel rest1 with
              | none => simp [hrec] at h
              | some p' =>
                obtain ⟨ps', e'⟩ := p'
                simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hnoq, hrest, hweight⟩ := scanParams_sound bws qw fuel rest1 ps' e' hrec
                obtain ⟨b1, b2, raw, hafter, hb1, hb2, hT⟩ :=
                  scanParamValue_sound bws after v rest1 hv
                have hparam : TransferParameter (bwsLang bws) (n ++ b1 ++ [bEq] ++ b2 ++ raw)
                    (n, v) := ⟨n, b1, b2, raw, v, rfl, hn, hb1, hb2, hT, rfl⟩
                rw [hafter] at hs
                refine ⟨?_, ?_, ?_⟩
                · intro p hp
                  simp only [List.mem_cons] at hp
                  rcases hp with rfl | hp
                  · simpa using hq
                  · exact hnoq p hp
                · intro rest h
                  obtain ⟨praw, hr, hP⟩ := hrest rest h
                  refine ⟨w1 ++ [bSemi] ++ w2 ++ (n ++ b1 ++ [bEq] ++ b2 ++ raw) ++ praw, ?_,
                    .cons hw1 hw2 hparam hP⟩
                  rw [hs, hr]
                  simp
                · intro after' h
                  obtain ⟨hqw, praw, w1', w2', n', hr, hP, hw1', hw2', hn', hq'⟩ := hweight after' h
                  refine ⟨hqw, w1 ++ [bSemi] ++ w2 ++ (n ++ b1 ++ [bEq] ++ b2 ++ raw) ++ praw,
                    w1', w2', n', ?_, .cons hw1 hw2 hparam hP, hw1', hw2', hn', hq'⟩
                  rw [hs, hr]
                  simp
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp, ?_, ?_⟩
        · intro rest h
          cases h
          exact ⟨[], rfl, .nil⟩
        · intro after h
          cases h

/-- The scanner reads through a run of parameters, and goes on from what follows
it, when that does not start with a tchar. -/
theorem scanParams_append (bws qw : Bool) {praw : Bytes} {ps : List (Bytes × Bytes)}
    (hP : TransferParams (bwsLang bws) praw ps)
    (hq : ∀ p ∈ ps, (qw && ciEq p.1 (str "q")) = false) (tail : Bytes)
    (ht : ∀ x r, tail = x :: r → isTchar x = false) (fuel : Nat) :
    scanParams bws qw (fuel + ps.length) (praw ++ tail) =
      (scanParams bws qw fuel tail).map (fun p => (ps ++ p.1, p.2)) := by
  induction hP with
  | nil => cases h : scanParams bws qw fuel tail <;> simp [h]
  | @cons w1 w2 x rest nv ps' hw1 hw2 hparam hrest ih =>
    obtain ⟨n, b1, b2, raw, v, rfl, hn, hb1, hb2, hT, rfl⟩ := hparam
    have hq' : ∀ p ∈ ps', (qw && ciEq p.1 (str "q")) = false :=
      fun p hp => hq p (List.mem_cons_of_mem _ hp)
    have hqn : (qw && ciEq n (str "q")) = false := hq (n, v) (List.mem_cons_self ..)
    have htail := transferParams_head hrest tail ht
    have hv := scanParamValue_append bws b1 b2 raw v (rest ++ tail) hb1 hb2 hT (fun _ => htail)
    have hafter : ∀ x r, b1 ++ [bEq] ++ b2 ++ raw ++ (rest ++ tail) = x :: r →
        isTchar x = false := by
      intro x r h
      rw [show b1 ++ [bEq] ++ b2 ++ raw ++ (rest ++ tail) =
        b1 ++ bEq :: (b2 ++ raw ++ (rest ++ tail)) by simp] at h
      exact ows_sep_head b1 bEq _ (bwsLang_ows hb1) (by decide) x r h
    have hstep := scanParams_param bws qw (fuel + ps'.length) w1 w2 n
      (b1 ++ [bEq] ++ b2 ++ raw ++ (rest ++ tail)) v (rest ++ tail) hw1 hw2 hn hafter hqn hv
    have heq : w1 ++ [bSemi] ++ w2 ++ (n ++ b1 ++ [bEq] ++ b2 ++ raw) ++ rest ++ tail =
        w1 ++ [bSemi] ++ w2 ++ n ++ (b1 ++ [bEq] ++ b2 ++ raw ++ (rest ++ tail)) := by simp
    rw [heq, List.length_cons, ← Nat.add_assoc, hstep, ih hq']
    cases scanParams bws qw fuel tail <;> simp

/-- A run of parameters followed by `tail` is read whole, with enough fuel for
the octets, and the scanner stops where it stops on `tail`. -/
theorem scanParams_complete (bws qw : Bool) {praw : Bytes} {ps : List (Bytes × Bytes)}
    (hP : TransferParams (bwsLang bws) praw ps)
    (hq : ∀ p ∈ ps, (qw && ciEq p.1 (str "q")) = false) (tail : Bytes)
    (ht : ∀ x r, tail = x :: r → isTchar x = false) (e : ParamsEnd)
    (hstop : ∀ fuel, scanParams bws qw (fuel + 1) tail = some ([], e)) :
    scanParams bws qw ((praw ++ tail).length + 1) (praw ++ tail) = some (ps, e) := by
  have hlen := transferParams_length hP
  have hfuel : (praw ++ tail).length + 1 = ((praw ++ tail).length - ps.length + 1) + ps.length := by
    simp only [List.length_append]
    omega
  rw [hfuel, scanParams_append bws qw hP hq tail ht, hstop]
  simp

/-! ## transfer-coding -/

/-- transfer-coding = token *( OWS ";" OWS transfer-parameter ) at the front, one pass:
the coding and what follows it. `bws`: whether BWS is accepted around "=" (a recipient
accepts it, a sender generates none; RFC 9110 5.6.3). Whitespace after the last
parameter is not part of the coding. -/
def scanTransferCoding (bws : Bool) (s : Bytes) : Option (TransferCoding × Bytes) :=
  let t := scanToken s
  if t.1.isEmpty then none
  else
    match scanParams bws false (t.2.length + 1) t.2 with
    | some (ps, .rest rest) => some (⟨t.1, ps⟩, rest)
    | _ => none

theorem scanTransferCoding_ok (bws : Bool) :
    ElemScan (TransferCodingParseB (bwsLang bws)) (scanTransferCoding bws) where
  sound := by
    intro s tc rest h
    unfold scanTransferCoding at h
    obtain ⟨hts, htall, _⟩ := scanToken_spec s
    generalize scanToken s = t at h hts htall
    obtain ⟨n, after⟩ := t
    simp only at h hts htall
    split at h
    · cases h
    · rename_i hne
      have hne' : n ≠ [] := fun hv => by simp [hv] at hne
      split at h
      · rename_i ps rest' hsp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨_, hrest, _⟩ := scanParams_sound bws false _ _ _ _ hsp
        obtain ⟨praw, hr, hP⟩ := hrest _ rfl
        refine ⟨n ++ praw, by rw [hts, hr]; simp, ⟨praw, rfl, (token_iff n).mpr ⟨hne', htall⟩, hP⟩, ?_⟩
        intro hv
        exact hne' (List.append_eq_nil_iff.mp hv).1
      · cases h
  complete := by
    rintro raw tc rest ⟨praw, rfl, hn, hP⟩ _ hrest
    have htail := sep_not_tchar hrest
    obtain ⟨hne, hall⟩ := (token_iff _).mp hn
    have ht : scanToken (tc.name ++ (praw ++ rest)) = (tc.name, praw ++ rest) :=
      scanToken_append _ _ hall (transferParams_head hP rest htail)
    have hsp := scanParams_complete bws false hP (by simp) rest htail (.rest rest)
      (fun fuel => scanParams_stop bws false fuel rest (sep_not_semi hrest))
    have hne' : tc.name.isEmpty = false := by
      cases hname : tc.name with
      | nil => exact absurd hname hne
      | cons _ _ => rfl
    simp only [scanTransferCoding, List.append_assoc, ht, hne', hsp, Bool.false_eq_true, ite_false]
  head := by
    rintro x r tc ⟨praw, hs, hn, _⟩
    exact isTchar_head x (token_append_head tc.name praw hn x r hs.symm)
  nonempty := by
    rintro tc ⟨praw, hs, hn, _⟩
    exact ((token_iff _).mp hn).1 (List.append_eq_nil_iff.mp hs.symm).1

/-! ## Transfer-Encoding -/

/-- Transfer-Encoding as a recipient reads the combined field value (RFC 9112 6.1). -/
def parseTransferEncoding (v : Bytes) : Option (List TransferCoding) :=
  recipientList (scanTransferCoding true) v

theorem parseTransferEncoding_iff (v : Bytes) (tcs : List TransferCoding) :
    parseTransferEncoding v = some tcs ↔ TransferEncodingValue v tcs :=
  recipientList_iff (scanTransferCoding_ok true) v tcs

/-- Transfer-Encoding as a sender generates it: no empty elements, no BWS. -/
def parseSenderTransferEncoding (v : Bytes) : Option (List TransferCoding) :=
  senderList (scanTransferCoding false) v

theorem parseSenderTransferEncoding_iff (v : Bytes) (tcs : List TransferCoding) :
    parseSenderTransferEncoding v = some tcs ↔ SenderTransferEncoding v tcs :=
  senderList_iff (scanTransferCoding_ok false) v tcs

/-! ## Checks

Each check runs the parser on a short input. `decide +kernel` has the kernel
evaluate it. Plain `decide` evaluates the same term in the elaborator first, and
that reached the build's 8 GB memory cap on these inputs. -/

/-- RFC 9112 6.1: `Transfer-Encoding: gzip, chunked`. -/
example : parseTransferEncoding (str "gzip, chunked") =
    some [⟨str "gzip", []⟩, ⟨str "chunked", []⟩] := by decide +kernel

/-- The sender form of the same value. -/
example : parseSenderTransferEncoding (str "gzip, chunked") =
    some [⟨str "gzip", []⟩, ⟨str "chunked", []⟩] := by decide +kernel

/-- A quoted parameter value with a quoted-pair: the value is unquoted. -/
example : parseTransferEncoding (str "x;a=\"b\\\"c\"") =
    some [⟨str "x", [(str "a", str "b\"c")]⟩] := by decide +kernel

/-- A recipient skips empty list elements (RFC 9110 5.6.1.2). -/
example : parseTransferEncoding (str ", gzip,, chunked ,") =
    some [⟨str "gzip", []⟩, ⟨str "chunked", []⟩] := by decide +kernel

/-- A sender generates no empty list elements (RFC 9110 5.6.1.1). -/
example : parseSenderTransferEncoding (str "gzip,, chunked") = none := by decide +kernel

/-- A recipient accepts BWS around "=" and removes it (RFC 9110 5.6.3). -/
example : parseTransferEncoding (str "x ; a = b, chunked") =
    some [⟨str "x", [(str "a", str "b")]⟩, ⟨str "chunked", []⟩] := by decide +kernel

/-- A sender generates no BWS (RFC 9110 5.6.3). -/
example : parseSenderTransferEncoding (str "x;a = b") = none := by decide +kernel

/-- Whitespace after the last parameter is not part of the coding. -/
example : scanTransferCoding true (str "x;a=b , y") =
    some (⟨str "x", [(str "a", str "b")]⟩, str " , y") := by decide +kernel

/-- The empty field value is the empty list. -/
example : parseTransferEncoding [] = some [] := by decide +kernel

/-- Whitespace before the first element is not part of the list syntax. -/
example : parseTransferEncoding (str " gzip") = none := by decide +kernel

/-- An unclosed quoted-string. -/
example : parseTransferEncoding (str "x;a=\"b") = none := by decide +kernel

/-- A ";" with no parameter after it. -/
example : parseTransferEncoding (str "gzip;") = none := by decide +kernel

end Http1Spec.Ref
