import Http1TrailerScanner

/-! # The reference of the lines, on a trailer section

What `ref` of `Http1BridgeLinesFacts` settles about a trailer section (`trLB`
bounds: no start-line, the limit on the octets before the closing CRLF, the
line limit), in the reference's `trailerRun` terms:

* `tr_unsettled_le`: octets no prefix of which settles the section are at most
  one octet past the section's limit (a CR that starts a line is not counted
  while it can still begin the closing CRLF), so the decoder's buffer, two
  octets longer than the limit, holds them;
* `tr_split_some`: they hold no LF without a CR before it. -/

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts Http1BridgeLinesModel
open Http1Rfc.TrailerOctets Http1TrailerScanner

namespace Http1TrailerVerdict

set_option autoImplicit false

variable {server : Bool} {mt ml : Nat}

theorem noDec_prefix (B : LB) {q : Bytes} {x : Http1Spec.Byte} (h : NoDec B (q ++ [x]) (q ++ [x]).length) :
    NoDec B q q.length := by
  intro k h1 h2
  have := h k h1 (by simp; omega)
  rwa [List.take_append_of_le_length h2] at this

theorem last_none (B : LB) {q : Bytes} (h : NoDec B q q.length) (hq : 1 ≤ q.length) :
    verdictAt B q = none := by
  have := h q.length hq le_rfl
  rwa [List.take_length] at this

/-- Octets no prefix of which settles a section hold no LF without a CR before
it. -/
theorem tr_split_some (B : LB) : ∀ q : Bytes, NoDec B q q.length → ∃ ls t, split q = some (ls, t) := by
  intro q
  induction q using snoc_ind with
  | h0 => exact fun _ => ⟨[], [], rfl⟩
  | h1 q x ih =>
    intro h
    obtain ⟨ls, t, hs⟩ := ih (noDec_prefix B h)
    by_cases hx : x = bLF
    · subst hx
      by_cases hc : t.getLast? = some bCR
      · exact ⟨_, _, by rw [split_snoc, hs, splitStep_crlf _ _ hc]⟩
      · have := last_none B h (by simp)
        rw [verdictAt_bare B q ls t hs hc] at this
        cases this
    · exact ⟨_, _, by rw [split_snoc, hs, splitStep_other _ _ _ hx]⟩

/-- Octets no prefix of which settles a trailer section are at most one octet
past its limit. -/
theorem tr_unsettled_le : ∀ q : Bytes, NoDec (trLB server mt ml) q q.length → q.length ≤ mt + 1 := by
  intro q
  induction q using snoc_ind with
  | h0 => exact fun _ => by simp
  | h1 q x ih =>
    intro h
    have hq := noDec_prefix (trLB server mt ml) h
    have hle := ih hq
    simp only [List.length_append, List.length_singleton]
    by_cases hlt : q.length < mt + 1
    · omega
    exfalso
    have heq : q.length = mt + 1 := by omega
    obtain ⟨ls, t, hs⟩ := tr_split_some _ q hq
    have hlen := split_length _ _ _ hs
    have hv := last_none _ hq (by omega)
    -- at the limit, only a CR that starts a line keeps the section unsettled
    have ht : t = [bCR] := by
      unfold verdictAt at hv
      rw [hs] at hv
      simp only at hv
      split at hv
      · rename_i hc
        simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc
        obtain ⟨ht0, hls⟩ := hc
        subst ht0
        obtain ⟨L, l, rfl⟩ : ∃ L l, ls = L ++ [l] := by
          rcases List.eq_nil_or_concat ls with h0 | ⟨L, l, h1⟩
          · simp [h0] at hls
          · exact ⟨L, l, by simpa using h1⟩
        have hg : (L ++ [l]).getLast! = l := by simp [List.getLast!_eq_getLast?_getD]
        simp only [List.dropLast_concat, hg] at hv
        unfold closeVerdict at hv
        rw [tr_started] at hv
        have hsz : size (trLB server mt ml) (L ++ [l]) [] > mt := by
          rw [tr_size]; simp at hlen ⊢; omega
        by_cases hl : l.isEmpty = true
        · simp [hl] at hv
        · simp only [↓reduceIte, hl] at hv
          split at hv
          · cases hv
          · rw [tr_maxSection] at hv
            simp [hsz] at hv
      · unfold openVerdict at hv
        rw [tr_started] at hv
        simp only [Bool.true_or, ↓reduceIte] at hv
        split at hv
        · cases hv
        · rename_i hsz
          rw [tr_size] at hsz
          by_contra hne
          apply hsz
          have : (t == [bCR]) = false := by simpa using hne
          rw [this]; simp; omega
    subst ht
    by_cases hx : x = bLF
    · subst hx
      have := last_none _ h (by simp)
      rw [verdictAt_crlf _ q ls [bCR] hs (by rfl)] at this
      unfold closeVerdict at this
      rw [tr_started] at this
      simp at this
    · have := last_none _ h (by simp)
      rw [verdictAt_other _ q x ls [bCR] hs hx] at this
      unfold openVerdict at this
      rw [tr_started] at this
      simp only [Bool.true_or, ↓reduceIte] at this
      split at this
      · cases this
      · rename_i hsz
        apply hsz
        have : size (trLB server mt ml) ls ([bCR] ++ [x]) = off ls ls.length + 2 := by
          rw [tr_size]; simp
        rw [this, tr_maxSection]
        simp at hlen
        omega

end Http1TrailerVerdict
