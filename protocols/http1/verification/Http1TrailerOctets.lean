import Http1TrailerLines
import Http1RfcLinesServer

/-! # The reference's trailer section, octet by octet

`trailerRun` reads a trailer section given so far. Before its closing empty
line, its answer depends on two things only (`tr_open`, `tr_bare`): whether
the lines read can still be those of a field section with its obs-folds
replaced (`okq`: the reference's `trailerLinesOk` and `trailerTailOk`), and
whether the octets the limits count are over them (`tlq`: `tooLarge` of
`partOf`). A server answers the limit first, a client the malformed section
first (`runOf`).

Both only turn once as octets come: a section ruled out stays ruled out, one
over its limits stays over them. So a reader that knows the first prefix
length at which each turns (`r` and `p`, thresholds) knows where the section
first breaks and why (`first_break`): at `min r p`, over its limits for a
server when `p ≤ r` and malformed for a client when `r ≤ p`. -/

namespace Http1Rfc.TrailerOctets

open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts Http1Spec.Ref.HeadFacts
  Http1BridgeLinesFacts Http1Rfc.TrailerRef Http1Rfc.Lines

set_option autoImplicit false

/-- The reference's answer on a trailer section read so far and not ended,
from whether its lines can still be a field section's and whether it is over
the limits. -/
def runOf (server ok tl : Bool) (c : Bytes) : ChunkRun :=
  if server then
    (if tl then .broken c .trailerTooLarge else if ok then .more c else .broken c .badChunked)
  else
    (if !ok then .broken c .badChunked else if tl then .broken c .trailerTooLarge else .more c)

/-- The lines read so far can still be those of a trailer section (no LF
without a CR before it). -/
def okq (q : Bytes) : Bool :=
  match split q with
  | some (ls, t) => trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t
  | none => false

/-- The octets the limits count are over them. -/
def tlq (b : BodyLimits) (q : Bytes) : Bool := tooLarge b (partOf q)

/-- The error at the first octet that breaks a section whose lines are first
ruled out at `r` octets and whose limits are first passed at `p`. -/
def errOf (server : Bool) (r p : Nat) : RequestError :=
  if server then (if p ≤ r then .trailerTooLarge else .badChunked)
  else (if r ≤ p then .badChunked else .trailerTooLarge)

theorem sect_lines {q : Bytes} {ls : List Bytes} {t : Bytes} (hs : split q = some (ls, t))
    (hne : ∀ l ∈ ls, l ≠ []) :
    q = joinLines ls ++ t ∧ bLF ∉ t ∧ Lines strictChoices (joinLines ls) ls := by
  obtain ⟨hp, ht, hl⟩ := split_shape q ls t hs
  exact ⟨hp, ht, lines_join ls (fun l h => ⟨hne l h, hl l h⟩)⟩

/-- Before the empty line, the reference reads the section by `okq` and `tlq`. -/
theorem tr_open (server : Bool) (b : BodyLimits) (c q : Bytes) {ls : List Bytes} {t : Bytes}
    (hs : split q = some (ls, t)) (hne : ∀ l ∈ ls, l ≠ []) :
    trailerRun server b c q = runOf server (okq q) (tlq b q) c := by
  obtain ⟨hq, ht, hL⟩ := sect_lines hs hne
  have hpart : unfPart (joinLines ls) t = partOf q := by
    rw [hq]; exact (part_unfinished hL ht).symm
  have hok : okq q = (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) := by
    simp only [okq, hs]
  have htl : tlq b q = tooLarge b (unfPart (joinLines ls) t) := by rw [tlq, hpart]
  rw [trailerRun_split_open server b c q hs hne, hok, htl]
  unfold runOf
  cases server <;>
    cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;>
    cases tooLarge b (unfPart (joinLines ls) t) <;> rfl

/-- An LF with no CR before it, after lines none of which is empty: no lines
of a section, and over the limits as the octets with the LF are. -/
theorem tr_bare (server : Bool) (b : BodyLimits) (c q : Bytes) {ls : List Bytes} {t : Bytes}
    (hs : split q = some (ls, t)) (hne : ∀ l ∈ ls, l ≠ []) (hcr : t.getLast? ≠ some bCR) :
    trailerRun server b c (q ++ [bLF]) = runOf server false (tlq b (q ++ [bLF])) c := by
  obtain ⟨hq, ht, hL⟩ := sect_lines hs hne
  have e : q ++ [bLF] = joinLines ls ++ (t ++ bLF :: []) := by rw [hq]; simp
  have hpart : partOf (q ++ [bLF]) = q ++ [bLF] := by
    rw [e]; exact part_bare hL ht hcr
  unfold runOf tlq
  rw [hpart]
  cases server with
  | false =>
    rw [e, tr_bare_client strict_ok hL ht hcr [] b c]
    rfl
  | true =>
    rw [e, tr_bare_server strict_ok hL ht hcr [] b c]
    simp

theorem okq_bare {q : Bytes} {ls : List Bytes} {t : Bytes} (hs : split q = some (ls, t))
    (hcr : t.getLast? ≠ some bCR) : okq (q ++ [bLF]) = false := by
  unfold okq
  rw [split_snoc, hs, splitStep_bare _ _ hcr]

/-- Where a section first breaks, from the thresholds at which its lines are
ruled out (`r`) and its limits passed (`p`): every prefix from `n0` up to `K`
octets reads as `runOf` with those thresholds, the section is unbroken at
`n0`, and breaks by `K`. Then it is unbroken one octet before `min r p` and
broken there, with `errOf`. -/
theorem first_break (server : Bool) (b : BodyLimits) (c W : Bytes) (n0 K r p : Nat)
    (hrun : ∀ j, n0 ≤ j → j ≤ K →
      trailerRun server b c (W.take j) = runOf server (decide (j < r)) (decide (p ≤ j)) c)
    (hn0 : n0 < r ∧ n0 < p) (hbr : r ≤ K ∨ p ≤ K) :
    n0 < min r p ∧ min r p ≤ K ∧
      trailerRun server b c (W.take (min r p - 1)) = .more c ∧
      trailerRun server b c (W.take (min r p)) = .broken c (errOf server r p) := by
  have hm1 : n0 < min r p := by omega
  have hm2 : min r p ≤ K := by omega
  refine ⟨hm1, hm2, ?_, ?_⟩
  · rw [hrun _ (by omega) (by omega)]
    have h1 : decide (min r p - 1 < r) = true := by simp; omega
    have h2 : decide (p ≤ min r p - 1) = false := by simp; omega
    rw [h1, h2]
    cases server <;> rfl
  · rw [hrun _ (by omega) hm2]
    unfold runOf errOf
    by_cases hpr : p ≤ r
    · have h1 : decide (min r p < r) = decide (p < r) := by
        simp only [decide_eq_decide]; omega
      have h2 : decide (p ≤ min r p) = true := by simp; omega
      rw [h1, h2]
      by_cases hpr' : p < r
      · have h3 : ¬ r ≤ p := by omega
        cases server <;> simp [hpr', hpr, h3]
      · have : r = p := by omega
        subst this; cases server <;> simp
    · have h1 : decide (min r p < r) = false := by simp; omega
      have h2 : decide (p ≤ min r p) = false := by simp; omega
      rw [h1, h2]
      have h3 : r ≤ p := by omega
      cases server <;> simp [hpr, h3]

end Http1Rfc.TrailerOctets
