import Http1BridgeLinesLemmas
import Http1TrailerRef

/-! # The reference's trailer section on the lines of the octets

`split` (`Http1BridgeLinesFacts`) cuts octets into the lines ended by CRLF and
the unfinished line, as the lines scanner reads them. `trailerRun` reads the
same octets through `scanFieldLines`. While no line is empty the section is
unfinished, and `trailerRun` judges the lines and the unfinished line
(`trailerRun_split_open`); octets that end with the empty line end the section
(`trailerRun_split_end`). -/

namespace Http1Rfc.TrailerRef

open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts Http1Spec.Ref.HeadFacts
  Http1BridgeLinesFacts

set_option autoImplicit false

/-- Lines with their CRLF are the spec's `Lines`. -/
theorem lines_join : ∀ (ls : List Bytes), (∀ l ∈ ls, l ≠ [] ∧ bLF ∉ l) →
    Lines strictChoices (joinLines ls) ls
  | [], _ => Lines.nil
  | l :: ls, h => by
    rw [joinLines_cons]
    exact lines_cons_mk (h l (by simp)).1 (h l (by simp)).2
      (lines_join ls (fun l' hl' => h l' (by simp [hl'])))

/-- Octets whose lines are none of them empty: the section is unfinished, and
the reference judges its lines and its unfinished line. -/
theorem trailerRun_split_open (server : Bool) (b : BodyLimits) (c p : Bytes) {ls : List Bytes}
    {t : Bytes} (hs : split p = some (ls, t)) (hne : ∀ l ∈ ls, l ≠ []) :
    trailerRun server b c p =
      if server then
        (if tooLarge b (unfPart (joinLines ls) t) then .broken c .trailerTooLarge
        else if (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) = true then .more c
        else .broken c .badChunked)
      else
        (if (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) = true then
          (if tooLarge b (unfPart (joinLines ls) t) then .broken c .trailerTooLarge else .more c)
        else .broken c .badChunked) := by
  obtain ⟨hp, ht, hl⟩ := split_shape p ls t hs
  have hL := lines_join ls (fun l h => ⟨hne l h, hl l h⟩)
  rw [hp]
  cases server with
  | true => exact tr_unf_server strict_ok hL ht b c
  | false => exact tr_unf_client strict_ok hL ht b c

/-- Octets that end with the empty line after lines none of which is empty:
the section ends there. -/
theorem trailerRun_split_end (server : Bool) (b : BodyLimits) (c p : Bytes) {ls : List Bytes}
    (hs : split p = some (ls ++ [[]], [])) (hne : ∀ l ∈ ls, l ≠ []) (rest : Bytes) :
    trailerRun server b c (p ++ rest) =
      if server then
        (if hasFoldB ls then .broken c .obsFold
        else if tooLarge b (joinLines ls) then .broken c .trailerTooLarge
        else match parseFieldsStrict ls with
          | some ts => .done c ts rest
          | none => .broken c .badChunked)
      else
        (match parseFieldsFold ls with
        | some ts => if tooLarge b (joinLines ls) then .broken c .trailerTooLarge else .done c ts rest
        | none => .broken c .badChunked) := by
  obtain ⟨hp, -, hl⟩ := split_shape p _ [] hs
  have hL := lines_join ls (fun l h => ⟨hne l h, hl l (by simp [h])⟩)
  have e : p ++ rest = joinLines ls ++ bCR :: bLF :: rest := by
    rw [hp, joinLines_app]
    simp [joinLines_cons, joinLines_nil]
  rw [e]
  cases server with
  | true => exact tr_complete_server strict_ok hL b c rest
  | false => exact tr_complete_client strict_ok hL b c rest

end Http1Rfc.TrailerRef
