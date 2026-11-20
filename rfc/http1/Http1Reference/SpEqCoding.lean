import Http1Reference.SpEq
import Http1Reference.SpEqCodingFacts

/-!
# Transfer-Encoding reads alike up to runs of SP
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-! ## Quoted strings -/

theorem scanQuoted_close (x : Byte) (r : Bytes) (hq : (x == bDQUOTE) = true) :
    scanQuoted (x :: r) = some ([], r) := by
  cases r <;> simp [scanQuoted, hq]

theorem scanQuoted_pair (x y : Byte) (r : Bytes) (hq : ¬ (x == bDQUOTE) = true)
    (hb : (x == bBackslash) = true) :
    scanQuoted (x :: y :: r) =
      if isQuotedPairChar y then (scanQuoted r).map (fun p => (y :: p.1, p.2)) else none := by
  simp [scanQuoted, hq, hb]

theorem scanQuoted_plain (x : Byte) (r : Bytes) (hq : ¬ (x == bDQUOTE) = true)
    (hb : ¬ (x == bBackslash) = true) :
    scanQuoted (x :: r) =
      if isQdtext x then (scanQuoted r).map (fun p => (x :: p.1, p.2)) else none := by
  cases r <;> simp [scanQuoted, hq, hb]

/-- A quoted string closes or not whatever the length of its runs of SP (SP is
qdtext and may follow a backslash), and what follows it is squashed. `b`: the
octet before was an SP. -/
theorem scanQuoted_squash : ∀ (n : Nat) (s : Bytes) (b : Bool), s.length ≤ n →
    (scanQuoted (squashGo b s)).map (·.2) = (scanQuoted s).map (fun p => squashGo false p.2) := by
  intro n
  induction n with
  | zero =>
    intro s b hn
    cases s with
    | nil => rfl
    | cons x r => simp at hn
  | succ n ih =>
    intro s b hn
    cases s with
    | nil => rfl
    | cons x r =>
      simp only [List.length_cons] at hn
      by_cases hx : (x == bSP) = true
      · have hxe := eq_of_beq hx
        subst hxe
        have h1 : ¬ (bSP == bDQUOTE) = true := by decide
        have h2 : ¬ (bSP == bBackslash) = true := by decide
        have h3 : isQdtext bSP = true := by decide
        have hr := ih r true (by omega)
        rw [scanQuoted_plain bSP r h1 h2]
        cases b
        · have hsq : squashGo false (bSP :: r) = bSP :: squashGo true r := by simp [squashGo]
          rw [hsq, scanQuoted_plain bSP _ h1 h2]
          simp only [h3, ite_true, Option.map_map]
          exact hr
        · have hsq : squashGo true (bSP :: r) = squashGo true r := by simp [squashGo]
          rw [hsq]
          simp only [h3, ite_true, Option.map_map]
          exact hr
      · have hsq : squashGo b (x :: r) = x :: squashGo false r := by simp [squashGo, hx]
        rw [hsq]
        by_cases hq : (x == bDQUOTE) = true
        · rw [scanQuoted_close x _ hq, scanQuoted_close x _ hq]
          rfl
        · by_cases hb : (x == bBackslash) = true
          · cases r with
            | nil => simp [scanQuoted, hq, hb, squashGo]
            | cons y r' =>
              simp only [List.length_cons] at hn
              have hr := ih r' (y == bSP) (by omega)
              rw [squashGo_false_cons, scanQuoted_pair x y _ hq hb, scanQuoted_pair x y _ hq hb]
              by_cases hy : isQuotedPairChar y = true
              · simp only [hy, ite_true, Option.map_map]
                exact hr
              · simp [hy]
          · have hr := ih r false (by omega)
            rw [scanQuoted_plain x _ hq hb, scanQuoted_plain x _ hq hb]
            by_cases ht : isQdtext x = true
            · simp only [ht, ite_true, Option.map_map]
              exact hr
            · simp [ht]

/-- `token / quoted-string` at the front is read or not alike, and what follows
it is squashed. -/
theorem scanTokenOrQuoted_squash (s : Bytes) :
    (scanTokenOrQuoted (squashGo false s)).map (·.2) =
      (scanTokenOrQuoted s).map (fun p => squashGo false p.2) := by
  cases s with
  | nil => rfl
  | cons x r =>
    by_cases hq : (x == bDQUOTE) = true
    · rw [squashGo_false_cons]
      simp only [scanTokenOrQuoted, hq, ite_true]
      exact scanQuoted_squash r.length r _ (Nat.le_refl _)
    · have h1 : scanTokenOrQuoted (x :: r) =
          if (scanToken (x :: r)).1.isEmpty then none else some (scanToken (x :: r)) := by
        simp [scanTokenOrQuoted, hq]
      have h2 : scanTokenOrQuoted (squashGo false (x :: r)) =
          if (scanToken (squashGo false (x :: r))).1.isEmpty then none
          else some (scanToken (squashGo false (x :: r))) := by
        rw [squashGo_false_cons]
        simp [scanTokenOrQuoted, hq]
      rw [h1, h2, scanToken_squash]
      by_cases he : (scanToken (x :: r)).1.isEmpty = true <;> simp [he]

/-! ## Parameters -/

/-- `BWS "=" BWS ( token / quoted-string )` is read or not alike, and what
follows it is squashed. -/
theorem scanParamValue_squash (s : Bytes) :
    (scanParamValue true (squashGo false s)).map (·.2) =
      (scanParamValue true s).map (fun p => squashGo false p.2) := by
  unfold scanParamValue
  simp only [skipBws, ite_true]
  rw [squashGo_dropWhile_wsp]
  cases s.dropWhile isWsp with
  | nil => rfl
  | cons e b =>
    rw [squashGo_false_cons]
    by_cases he : (e == bEq) = true
    · have hs : (e == bSP) = false := by rw [eq_of_beq he]; decide
      simp only [he, ite_true, hs]
      rw [squashGo_dropWhile_wsp]
      exact scanTokenOrQuoted_squash _
    · simp [he]

theorem scanParamValue_length (s v rest : Bytes) (h : scanParamValue true s = some (v, rest)) :
    rest.length ≤ s.length := by
  obtain ⟨w1, w2, raw, hs, _⟩ := scanParamValue_sound true s v rest h
  rw [hs]
  simp only [List.length_append]
  omega

/-- Where a run of parameters stopped, squashed. -/
def sqEnd : ParamsEnd → ParamsEnd
  | .rest r => .rest (squashGo false r)
  | .weight a => .weight (squashGo false a)

/-- A run of parameters is read or not alike, with any fuel that covers the
octets, and it stops at the same place. -/
theorem scanParams_squash (qw : Bool) : ∀ (f f' : Nat) (s : Bytes), s.length < f →
    (squashGo false s).length < f' →
    (scanParams true qw f' (squashGo false s)).map (·.2) =
      (scanParams true qw f s).map (fun p => sqEnd p.2) := by
  intro f
  induction f with
  | zero => intro f' s h; omega
  | succ f ih =>
    intro f' s hf hf'
    cases f' with
    | zero => omega
    | succ f' =>
      have hdl := dropWhile_length_le isWsp s
      have hdl' := dropWhile_length_le isWsp (squashGo false s)
      simp only [scanParams]
      rw [squashGo_dropWhile_wsp] at hdl' ⊢
      cases hd : s.dropWhile isWsp with
      | nil => rfl
      | cons x r =>
        rw [hd] at hdl hdl'
        rw [squashGo_false_cons] at hdl' ⊢
        simp only [List.length_cons] at hdl hdl'
        by_cases hx : (x == bSemi) = true
        · have hs : (x == bSP) = false := by rw [eq_of_beq hx]; decide
          rw [hs] at hdl' ⊢
          simp only [hx, ite_true]
          have hr1 := dropWhile_length_le isWsp r
          have hr2 := dropWhile_length_le isWsp (squashGo false r)
          rw [squashGo_dropWhile_wsp] at hr2 ⊢
          rw [scanToken_squash]
          have ht1 := dropWhile_length_le isTchar (r.dropWhile isWsp)
          have ht2 := dropWhile_length_le isTchar (squashGo false (r.dropWhile isWsp))
          rw [squashGo_dropWhile isTchar (by decide)] at ht2
          have ht1' : (scanToken (r.dropWhile isWsp)).2.length ≤ (r.dropWhile isWsp).length := ht1
          have ht2' : (squashGo false (scanToken (r.dropWhile isWsp)).2).length ≤
              (squashGo false (r.dropWhile isWsp)).length := ht2
          generalize scanToken (r.dropWhile isWsp) = t at ht1' ht2' ⊢
          by_cases he : t.1.isEmpty = true
          · simp [he]
          · by_cases hw : (qw && ciEq t.1 (str "q")) = true
            · simp [he, hw, sqEnd]
            · simp only [he, hw, Bool.false_eq_true, ite_false]
              have hv := scanParamValue_squash t.2
              cases h1 : scanParamValue true t.2 with
              | none =>
                rw [h1] at hv
                cases h2 : scanParamValue true (squashGo false t.2) with
                | none => rfl
                | some p => rw [h2] at hv; simp at hv
              | some p =>
                obtain ⟨v, rest⟩ := p
                rw [h1] at hv
                cases h2 : scanParamValue true (squashGo false t.2) with
                | none => rw [h2] at hv; simp at hv
                | some p' =>
                  obtain ⟨v', rest'⟩ := p'
                  rw [h2] at hv
                  simp only [Option.map_some, Option.some.injEq] at hv
                  have hl := scanParamValue_length _ _ _ h1
                  have hl' := scanParamValue_length _ _ _ h2
                  subst hv
                  have hrec := ih f' rest (by omega) (by omega)
                  simp only [Option.map_map] at hrec ⊢
                  exact hrec
        · simp [hx, sqEnd]

/-! ## One transfer coding -/

/-- A transfer coding is read or not alike, with the same name, and what
follows it is squashed. -/
theorem scanTransferCoding_scanSq : ScanSq TransferCoding.name (scanTransferCoding true) := by
  intro s
  unfold scanTransferCoding
  simp only [scanToken_squash]
  generalize scanToken s = t
  by_cases he : t.1.isEmpty = true
  · simp [he]
  · simp only [he, Bool.false_eq_true, ite_false]
    have h := scanParams_squash false (t.2.length + 1) ((squashGo false t.2).length + 1) t.2
      (by omega) (by omega)
    cases h1 : scanParams true false (t.2.length + 1) t.2 with
    | none =>
      rw [h1] at h
      cases h2 : scanParams true false ((squashGo false t.2).length + 1) (squashGo false t.2) with
      | none => rfl
      | some p => rw [h2] at h; simp at h
    | some p =>
      obtain ⟨ps, e⟩ := p
      rw [h1] at h
      cases h2 : scanParams true false ((squashGo false t.2).length + 1) (squashGo false t.2) with
      | none => rw [h2] at h; simp at h
      | some p' =>
        obtain ⟨ps', e'⟩ := p'
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        cases e <;> rfl

theorem scanTransferCoding_length (s : Bytes) (tc : TransferCoding) (rest : Bytes)
    (h : scanTransferCoding true s = some (tc, rest)) : rest.length ≤ s.length := by
  obtain ⟨raw, hs, _, _⟩ := (scanTransferCoding_ok true).sound s tc rest h
  rw [hs, List.length_append]
  omega

/-- Whether chunked is the final coding is read off the names. -/
theorem chunkedFinal_names {tcs tcs' : List TransferCoding}
    (h : tcs'.map TransferCoding.name = tcs.map TransferCoding.name) :
    chunkedFinal tcs' = chunkedFinal tcs := by
  have hc : ∀ l : List TransferCoding, chunkedFinal l =
      match (l.map TransferCoding.name).getLast? with
      | some n => ciEq n (str "chunked")
      | none => false := by
    intro l
    rw [List.getLast?_map]
    unfold chunkedFinal
    cases l.getLast? <;> rfl
  rw [hc, hc, h]

/-- A Transfer-Encoding value parses or not whatever the length of its
runs of SP (SP stands only in OWS, BWS and quoted strings), and so does whether
chunked is the final coding. -/
theorem parseTransferEncoding_spEq {v v' : Bytes} (h : SpEq v v') :
    (parseTransferEncoding v = none ↔ parseTransferEncoding v' = none) ∧
      ∀ tcs tcs', parseTransferEncoding v = some tcs → parseTransferEncoding v' = some tcs' →
        chunkedFinal tcs' = chunkedFinal tcs := by
  have hl := recipientList_spEq TransferCoding.name scanTransferCoding_scanSq
    scanTransferCoding_length h
  unfold parseTransferEncoding
  constructor
  · constructor
    · intro h0
      rw [h0] at hl
      cases h1 : recipientList (scanTransferCoding true) v' with
      | none => rfl
      | some l => rw [h1] at hl; simp at hl
    · intro h0
      rw [h0] at hl
      cases h1 : recipientList (scanTransferCoding true) v with
      | none => rfl
      | some l => rw [h1] at hl; simp at hl
  · intro tcs tcs' h1 h2
    rw [h1, h2] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    exact chunkedFinal_names hl.symm

end ClientFacts

end Http1Spec.Ref
