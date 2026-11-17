import Http1Reference.ServerOk
import Http1Reference.Client

/-!
# What a waiting decoder holds (RFC 9112 2.1, 3; RFC 9110 5.4)

A decoder that waits on an unfinished head holds a bounded number of octets.
The header limits do not count the request-line (RFC 9112 2.1), so the server
bounds it by the checks on its words: a first word within `maxMethod`, a second
within `maxTarget`, and after the second SP at most a version and the CR of the
line end.
-/

namespace Http1Spec.Ref

open Interface HeadFacts ServerFacts ServerOkFacts

set_option autoImplicit false

namespace BoundFacts

/-- An unfinished request-line that passes the three checks on its words. -/
theorem start_bound (M T : Nat) (tail : Bytes) (hm : methodLongPartialB M tail = false)
    (h2 : secondWordLongB T tail = false) (ho : startLineOverB tail = false) :
    tail.length ≤ M + T + 11 := by
  unfold methodLongPartialB at hm
  unfold secondWordLongB at h2
  unfold startLineOverB at ho
  rcases cut_cases tail with ha | ⟨a, r1, rfl, ha⟩
  · rw [nosp_takeWhile ha] at hm
    have := of_decide_eq_false hm
    omega
  · rw [sp_takeWhile r1 ha] at hm
    rw [sp_dropWhile r1 ha] at h2 ho
    simp only at h2 ho
    have hm' := of_decide_eq_false hm
    have h2' := of_decide_eq_false h2
    simp only [List.length_append, List.length_cons]
    rcases cut_cases r1 with hb | ⟨b, vp, rfl, hb⟩
    · rw [nosp_takeWhile hb] at h2'
      omega
    · rw [sp_takeWhile vp hb] at h2'
      rw [sp_dropWhile vp hb] at ho
      have ho' := of_decide_eq_false ho
      simp only [List.length_append, List.length_cons]
      by_cases hcr : (vp.getLast? == some bCR) = true
      · rw [hcr] at ho'
        simp only [↓reduceIte] at ho'
        omega
      · have hcr' : (vp.getLast? == some bCR) = false := by simpa using hcr
        rw [hcr'] at ho'
        simp only [Bool.false_eq_true, ↓reduceIte] at ho'
        omega

/-- The empty lines a strict server ignores before a request are at most one CRLF. -/
theorem empties_length {ch : Choices} (h : StrictServer ch) (p : Bytes) :
    p.length ≤ (dropEmptyLines ch ch.emptyLinesBeforeRequest p).length + 2 := by
  obtain ⟨es, hin, hle, hall, _⟩ := dropEmptyLines_split ch ch.emptyLinesBeforeRequest p
  rw [h.empties] at hle
  have hc : (concat es).length ≤ 2 := by
    match es, hle, hall with
    | [], _, _ => simp [concat]
    | [e], _, hall =>
      rw [lineEnd_strict h.lf (hall e (by simp))]
      simp [concat, CRLF]
    | _ :: _ :: _, hle, _ => simp at hle
  have := congrArg List.length hin
  rw [List.length_append] at this
  omega

end BoundFacts

open BoundFacts

/-- While the server decoder waits in the request-line, it holds at most this many octets. -/
theorem requestOpen_wait_start (cfg : DecoderConfig) (p tail : Bytes)
    (hs : headOf cfg.choices true p = .inStart tail) (hw : (requestOpen cfg p).stop = none) :
    tail.length ≤ cfg.limits.maxMethod + cfg.limits.maxTarget + 11 := by
  have hu : ∀ start fls ah, headOf cfg.choices true p ≠ .complete start fls ah :=
    fun a b c hh => by rw [hs] at hh; cases hh
  have he := requestOpen_unfinished_wait cfg p hu hw
  obtain ⟨ht, hT⟩ := wait_limits hu he
  rw [requestOpen_unfinished cfg p hu] at he
  simp only [ht, hT, hs, Bool.false_eq_true, ↓reduceIte, startReport] at he
  cases hm : methodLongPartialB cfg.limits.maxMethod tail with
  | true => simp [hm, rejected] at he
  | false =>
    cases h2 : secondWordLongB cfg.limits.maxTarget tail with
    | true => simp [hm, h2, rejected] at he
    | false =>
      cases ho : startLineOverB tail with
      | true => simp [hm, h2, ho, rejected] at he
      | false => exact start_bound _ _ tail hm h2 ho

/-- A server decoder that has not stopped at any prefix holds a bounded unfinished head. -/
theorem requestOpen_head_bound (cfg : DecoderConfig) (h : StrictServer cfg.choices) (p : Bytes)
    (hw : ∀ q, q <+: p → (requestOpen cfg q).stop = none)
    (hu : ∀ start fls rest, headOf cfg.choices true p ≠ .complete start fls rest) :
    p.length ≤ cfg.limits.maxMethod + cfg.limits.maxTarget + cfg.limits.maxHeader + 14 := by
  have hwp := hw p (List.prefix_refl p)
  have he := requestOpen_unfinished_wait cfg p hu hwp
  obtain ⟨ht, hT⟩ := wait_limits hu he
  have hlen := empties_length h p
  cases hsc : headOf cfg.choices true p with
  | complete a b c => exact absurd hsc (hu a b c)
  | bareLF =>
    rw [requestOpen_unfinished cfg p hu] at he
    simp [ht, hT, hsc, rejected] at he
  | inStart tail =>
    have hb := requestOpen_wait_start cfg p tail hsc hwp
    rw [headOf_server] at hsc
    obtain ⟨rfl, _⟩ := scanHead_eq_inStart hsc
    omega
  | inFields start lines tl =>
    have hsc' := hsc
    rw [headOf_server] at hsc'
    obtain ⟨hst, _, hD, _⟩ := scanHead_eq_inFields hsc'
    -- the header section so far is within its limit
    have hsect : (joinLines lines ++ tl).length ≤ cfg.limits.maxHeader := by
      rw [headerTooLargeB_eq, Bool.or_eq_false_iff, headSectionLen_incomplete hu,
        headFieldBytes_eq, hD, afterLF_crlf _ hst] at hT
      simpa using hT.1
    -- the request-line was waited on up to its CR
    have hstart : start.length ≤ cfg.limits.maxMethod + cfg.limits.maxTarget + 10 := by
      cases start with
      | nil => simp
      | cons x s =>
        have hD' : dropEmptyLines cfg.choices (cfg.choices.emptyLinesBefore true) p =
            (x :: s ++ [bCR]) ++ bLF :: (joinLines lines ++ tl) := by
          rw [show cfg.choices.emptyLinesBefore true = cfg.choices.emptyLinesBeforeRequest from rfl,
            hD]
          simp
        obtain ⟨pre, hp, hpre⟩ := dropEmptyLines_prefix cfg.choices _ p _ _ hD' (by simp)
        have hq : headOf cfg.choices true (pre ++ (x :: s ++ [bCR])) = .inStart (x :: s ++ [bCR]) := by
          unfold headOf
          rw [hpre]
          exact scanHead_noLF (by
            simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hst, by decide⟩)
        have := requestOpen_wait_start cfg _ _ hq (hw _ ⟨bLF :: (joinLines lines ++ tl), by
          rw [hp]⟩)
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
    rw [hD] at hlen
    simp only [List.length_append, List.length_cons] at hlen hsect
    omega

/-- A client decoder that waits on an unfinished head holds at most `maxHeader` octets. -/
theorem responseOpen_head_bound (cfg : DecoderConfig) (method p : Bytes)
    (hw : (responseOpen cfg method p).stop = none)
    (hu : ∀ start fls rest, headOf cfg.choices false p ≠ .complete start fls rest) :
    p.length ≤ cfg.limits.maxHeader := by
  cases hsc : headOf cfg.choices false p with
  | complete a b c => exact absurd hsc (hu a b c)
  | bareLF => simp [responseOpen, hsc, gaveUp] at hw
  | inStart tail =>
    by_cases hl : p.length > cfg.limits.maxHeader
    · simp [responseOpen, hsc, hl, gaveUp] at hw
    · omega
  | inFields start lines tl =>
    by_cases hl : p.length > cfg.limits.maxHeader
    · simp [responseOpen, hsc, hl, gaveUp] at hw
    · omega

end Http1Spec.Ref
