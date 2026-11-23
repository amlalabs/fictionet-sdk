import Http1Reference.ChunkedFacts7

/-! # The reference's trailer section as octets arrive

`trailerRun` (and so `chunkedRun`) reads the octets of a trailer section given
so far. Octets that break the body break it whatever follows
(`trailerRun_broken_append`, `chunkedRun_broken_append`): the body stays
broken, with the same content, though the error named can change as more
octets come (a section a server finds both malformed and over its limits is
named by the limit, and a client's section over its limits can turn out
malformed). A body that ended stays ended (`trailerRun_done_append`). So a
reference that reads a body that can still end on some octets read it so on
every shorter prefix (`chunkedRun_more_prefix`). -/

namespace Http1Rfc.TrailerRef

open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts Http1Spec.Ref.HeadFacts

set_option autoImplicit false

/-- The octets of a trailer section the limits count. -/
def partOf (t : Bytes) : Bytes := trailerPart t (scanFieldLines [] (t.length + 1) [] t)

theorem part_complete {sect rest : Bytes} {ls : List Bytes} (hl : Lines strictChoices sect ls) :
    partOf (sect ++ bCR :: bLF :: rest) = sect := by
  unfold partOf
  rw [scan_complete strict_ok hl]
  exact take_sect sect rest

theorem part_unfinished {sect tail : Bytes} {ls : List Bytes} (hl : Lines strictChoices sect ls)
    (ht : bLF ∉ tail) : partOf (sect ++ tail) = unfPart sect tail := by
  unfold partOf
  rw [scan_unfinished strict_ok hl ht]
  exact ChunkedFacts.part_unf sect tail ls

theorem part_bare {sect q r : Bytes} {ls : List Bytes} (hl : Lines strictChoices sect ls)
    (hq : bLF ∉ q) (hcr : q.getLast? ≠ some bCR) :
    partOf (sect ++ (q ++ bLF :: r)) = sect ++ (q ++ bLF :: r) := by
  unfold partOf
  rw [scan_bare strict_ok hl hq hcr r]
  rfl

theorem dropLast_prefix (l : Bytes) : l.dropLast <+: l := List.dropLast_prefix l

theorem unfPart_prefix (sect tail : Bytes) : unfPart sect tail <+: sect ++ tail := by
  unfold unfPart
  split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

/-- The octets counted grow with the octets. -/
theorem part_mono (t x : Bytes) : partOf t <+: partOf (t ++ x) := by
  have h := strict_ok
  rcases lines_cases strictChoices _ t (Nat.le_refl _) with ⟨sect, ls, rest, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · rw [part_complete hl, show sect ++ bCR :: bLF :: rest ++ x = sect ++ bCR :: bLF :: (rest ++ x)
      by simp, part_complete hl]
    exact List.prefix_refl _
  · rw [part_unfinished hl ht]
    have hp := unfPart_prefix sect tail
    rcases lines_cases strictChoices _ (sect ++ tail ++ x) (Nat.le_refl _) with
      ⟨sect', ls', rest', he, hl'⟩ | ⟨sect', ls', tail', he, hl', ht'⟩ |
      ⟨sect', ls', q', r', he, hl', hq', hcr'⟩
    · rw [he, part_complete hl']
      by_cases hlen : (sect ++ tail).length ≤ sect'.length
      · have : sect ++ tail <+: sect' := by
          have hpre : sect ++ tail <+: sect' ++ bCR :: bLF :: rest' := ⟨x, he⟩
          exact List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) hlen
        exact hp.trans this
      · have hlong : sect'.length + 1 ≤ (sect ++ tail).length := by omega
        have htk : ∀ k, k ≤ (sect ++ tail).length →
            (sect' ++ bCR :: bLF :: rest').take k = (sect ++ tail).take k := by
          intro k hk
          rw [← he, List.take_append_of_le_length hk]
        by_cases hlen2 : (sect ++ tail).length = sect'.length + 1
        · -- the octets are the section and the CR of its closing CRLF
          have e : sect ++ tail = sect' ++ [bCR] := by
            have := htk _ (Nat.le_of_eq hlen2.symm)
            rw [hlen2.symm, List.take_length] at this
            rw [← this, List.take_append, List.take_of_length_le (by omega), hlen2]
            simp
          obtain ⟨rfl, -, rfl⟩ := unfinished_unique h hl hl' ht (by decide) e
          simp [unfPart]
        · exfalso
          have h2 := htk (sect'.length + 2) (by omega)
          rw [List.take_append, List.take_of_length_le (by omega)] at h2
          simp only [show sect'.length + 2 - sect'.length = 2 by omega] at h2
          have e : sect ++ tail = sect' ++ bCR :: bLF :: (sect ++ tail).drop (sect'.length + 2) := by
            conv => lhs; rw [← List.take_append_drop (sect'.length + 2) (sect ++ tail)]
            rw [← h2]
            simp
          exact complete_not_unfinished h hl' hl ht e.symm
    · rw [he, part_unfinished hl' ht']
      by_cases htl : tail' = [bCR]
      · cases x with
        | nil =>
          obtain ⟨rfl, -, rfl⟩ := unfinished_unique h hl hl' ht ht' (by simpa using he)
          exact List.prefix_refl _
        | cons z x =>
          have hd : sect ++ tail <+: (sect' ++ tail').dropLast := by
            rw [← he]
            refine ⟨(z :: x).dropLast, ?_⟩
            rw [List.dropLast_append_of_ne_nil (by simp)]
          have : (sect' ++ tail').dropLast = unfPart sect' tail' := by
            rw [htl]; simp [unfPart]
          rw [← this]
          exact hp.trans hd
      · have : unfPart sect' tail' = sect' ++ tail' := by simp [unfPart, htl]
        rw [this, ← he]
        exact hp.trans (List.prefix_append _ _)
    · rw [he, part_bare hl' hq' hcr', ← he]
      exact hp.trans (List.prefix_append _ _)
  · rw [show sect ++ (q ++ bLF :: r) ++ x = sect ++ (q ++ bLF :: (r ++ x)) by simp,
      part_bare hl hq hcr, part_bare hl hq hcr]
    exact ⟨x, by simp⟩

theorem tooLarge_mono {b : BodyLimits} {p p' : Bytes} (h : tooLarge b p = true) (hp : p <+: p') :
    tooLarge b p' = true := by
  obtain ⟨u, rfl⟩ := hp
  unfold tooLarge at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · left; simp only [decide_eq_true_eq, List.length_append] at h ⊢; omega
  · right; exact fieldLineTooLongB_append _ _ _ h

theorem unfPart_eq {sect tail : Bytes} {ls : List Bytes} (hl : Lines strictChoices sect ls)
    (ht : bLF ∉ tail) : unfPart sect tail = partOf (sect ++ tail) := (part_unfinished hl ht).symm

/-- Lines that fail the checks fail them in every longer reading. -/
theorem bad_complete_none {sect tail : Bytes} {ls : List Bytes} (hl : Lines strictChoices sect ls)
    (ht : bLF ∉ tail)
    (hbad : (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) = false)
    {x sect' rest : Bytes} {ls' : List Bytes} (hl' : Lines strictChoices sect' ls')
    (he : sect ++ tail ++ x = sect' ++ bCR :: bLF :: rest) :
    parseFieldsFold ls' = none ∧ parseFieldsStrict ls' = none := by
  have hb := trailer_bad_complete strict_ok hl ht
    (fun ⟨h1, h2⟩ => by rw [h1, h2] at hbad; cases hbad) hl' he
  exact ⟨fold_none_of_bad hb, strict_none_of_bad hb⟩

/-- A broken trailer section stays broken, with the same content. -/
theorem trailerRun_broken_append {server : Bool} {b : BodyLimits} {c t c' : Bytes}
    {e : RequestError} (hr : trailerRun server b c t = .broken c' e) (x : Bytes) :
    ∃ e', trailerRun server b c (t ++ x) = .broken c' e' := by
  have h := strict_ok
  have hc : c' = c := by
    have := trailerRun_content server b c t
    rw [hr] at this
    exact this
  subst hc
  rcases lines_cases strictChoices _ t (Nat.le_refl _) with ⟨sect, ls, rest, rfl, hl⟩ |
    ⟨sect, ls, tail, rfl, hl, ht⟩ | ⟨sect, ls, q, r, rfl, hl, hq, hcr⟩
  · rw [show sect ++ bCR :: bLF :: rest ++ x = sect ++ bCR :: bLF :: (rest ++ x) by simp]
    cases server with
    | false =>
      rw [tr_complete_client h hl] at hr ⊢
      cases hp : parseFieldsFold ls with
      | none => exact ⟨_, rfl⟩
      | some ts =>
        rw [hp] at hr
        dsimp only at hr ⊢
        by_cases hb : tooLarge b sect = true
        · exact ⟨_, by rw [ite_eq_left hb]⟩
        · rw [ite_eq_right hb] at hr; cases hr
    | true =>
      rw [tr_complete_server h hl] at hr ⊢
      by_cases hf : hasFoldB ls = true
      · exact ⟨_, by rw [ite_eq_left hf]⟩
      · rw [ite_eq_right hf] at hr ⊢
        by_cases hb : tooLarge b sect = true
        · exact ⟨_, by rw [ite_eq_left hb]⟩
        · rw [ite_eq_right hb] at hr ⊢
          cases hp : parseFieldsStrict ls with
          | none => exact ⟨_, rfl⟩
          | some ts => rw [hp] at hr; cases hr
  · -- why the unfinished section is broken
    have hwhy : (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) = false ∨
        tooLarge b (partOf (sect ++ tail)) = true := by
      rw [← unfPart_eq hl ht]
      cases server with
      | false =>
        rw [tr_unf_client h hl ht] at hr
        by_cases hok : (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) = true
        · rw [ite_eq_left hok] at hr
          by_cases hb : tooLarge b (unfPart sect tail) = true
          · exact Or.inr hb
          · rw [ite_eq_right hb] at hr; cases hr
        · exact Or.inl (by simpa using hok)
      | true =>
        rw [tr_unf_server h hl ht] at hr
        by_cases hb : tooLarge b (unfPart sect tail) = true
        · exact Or.inr hb
        · rw [ite_eq_right hb] at hr
          by_cases hok : (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) = true
          · rw [ite_eq_left hok] at hr; cases hr
          · exact Or.inl (by simpa using hok)
    have hbig : tooLarge b (partOf (sect ++ tail)) = true →
        tooLarge b (partOf (sect ++ tail ++ x)) = true := fun hb => tooLarge_mono hb (part_mono _ x)
    rcases lines_cases strictChoices _ (sect ++ tail ++ x) (Nat.le_refl _) with
      ⟨sect', ls', rest', he, hl'⟩ | ⟨sect', ls', tail', he, hl', ht'⟩ |
      ⟨sect', ls', q', r', he, hl', hq', hcr'⟩
    · rw [he]
      have hbig' : tooLarge b (partOf (sect ++ tail)) = true → tooLarge b sect' = true := by
        intro hb; have := hbig hb; rwa [he, part_complete hl'] at this
      cases server with
      | false =>
        rw [tr_complete_client h hl']
        cases hp : parseFieldsFold ls' with
        | none => exact ⟨_, rfl⟩
        | some ts =>
          dsimp only
          rcases hwhy with hbad | hb
          · rw [(bad_complete_none hl ht hbad hl' he).1] at hp; cases hp
          · exact ⟨_, by rw [ite_eq_left (hbig' hb)]⟩
      | true =>
        rw [tr_complete_server h hl']
        by_cases hf : hasFoldB ls' = true
        · exact ⟨_, by rw [ite_eq_left hf]⟩
        · rw [ite_eq_right hf]
          rcases hwhy with hbad | hb
          · by_cases hb : tooLarge b sect' = true
            · exact ⟨_, by rw [ite_eq_left hb]⟩
            · rw [ite_eq_right hb, (bad_complete_none hl ht hbad hl' he).2]
              exact ⟨_, rfl⟩
          · exact ⟨_, by rw [ite_eq_left (hbig' hb)]⟩
    · rw [he]
      have hbig' : tooLarge b (partOf (sect ++ tail)) = true →
          tooLarge b (unfPart sect' tail') = true := by
        intro hb; have := hbig hb; rwa [he, ← unfPart_eq hl' ht'] at this
      have hbad' : (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) tail) = false →
          (trailerLinesOk false ls' && trailerTailOk (!ls'.isEmpty) tail') = false := by
        intro hbad
        have := trailer_bad_unfinished h hl ht
          (fun ⟨h1, h2⟩ => by rw [h1, h2] at hbad; cases hbad) hl' ht' he
        cases hx : (trailerLinesOk false ls' && trailerTailOk (!ls'.isEmpty) tail') with
        | false => rfl
        | true => rw [Bool.and_eq_true] at hx; exact absurd hx this
      cases server with
      | false =>
        rw [tr_unf_client h hl' ht']
        rcases hwhy with hbad | hb
        · rw [hbad' hbad]; exact ⟨_, rfl⟩
        · split
          · exact ⟨_, by rw [ite_eq_left (hbig' hb)]⟩
          · exact ⟨_, rfl⟩
      | true =>
        rw [tr_unf_server h hl' ht']
        rcases hwhy with hbad | hb
        · split
          · exact ⟨_, rfl⟩
          · rw [hbad' hbad]; exact ⟨_, rfl⟩
        · exact ⟨_, by rw [ite_eq_left (hbig' hb)]⟩
    · rw [he]
      cases server with
      | false => exact ⟨_, tr_bare_client h hl' hq' hcr' r' b _⟩
      | true =>
        rw [tr_bare_server h hl' hq' hcr' r' b _]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  · rw [show sect ++ (q ++ bLF :: r) ++ x = sect ++ (q ++ bLF :: (r ++ x)) by simp]
    cases server with
    | false => exact ⟨_, tr_bare_client h hl hq hcr _ b _⟩
    | true =>
      rw [tr_bare_server h hl hq hcr _ b _]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- A broken chunked body stays broken, with the same content. -/
theorem chunkedRun_broken_append {server : Bool} {b : BodyLimits} {s c : Bytes}
    {e : RequestError} (hr : chunkedRun server b s = .broken c e) (x : Bytes) :
    ∃ e', chunkedRun server b (s ++ x) = .broken c e' := by
  rw [chunkedRun_frame] at hr ⊢
  have g := fr_append (some b) x s.length s [] (Nat.le_refl _)
  cases hF : fr (some b) [] s with
  | more d => rw [hF] at hr; cases hr
  | broken d e0 =>
    rw [hF] at hr g
    have g : fr (some b) [] (s ++ x) = .broken d e0 := g
    rw [g]
    exact ⟨e, hr⟩
  | trailer d t =>
    rw [hF] at hr g
    have g : fr (some b) [] (s ++ x) = .trailer d (t ++ x) := g
    rw [g]
    exact trailerRun_broken_append hr x

/-- An ended chunked body stays ended, with what follows it longer. -/
theorem chunkedRun_done_append {server : Bool} {b : BodyLimits} {s c rest : Bytes}
    {ts : List Field} (hr : chunkedRun server b s = .done c ts rest) (x : Bytes) :
    chunkedRun server b (s ++ x) = .done c ts (rest ++ x) := by
  rw [chunkedRun_frame] at hr ⊢
  have g := fr_append (some b) x s.length s [] (Nat.le_refl _)
  cases hF : fr (some b) [] s with
  | more d => rw [hF] at hr; cases hr
  | broken d e0 => rw [hF] at hr; cases hr
  | trailer d t =>
    rw [hF] at hr g
    have g : fr (some b) [] (s ++ x) = .trailer d (t ++ x) := g
    rw [g]
    exact trailerRun_done_append strict_ok hr x

/-- A chunked body the reference reads as unfinished was unfinished on every
shorter prefix. -/
theorem chunkedRun_more_prefix {server : Bool} {b : BodyLimits} {s x c : Bytes}
    (hr : chunkedRun server b (s ++ x) = .more c) : ∃ c', chunkedRun server b s = .more c' := by
  cases hs : chunkedRun server b s with
  | more c' => exact ⟨c', rfl⟩
  | broken c' e =>
    obtain ⟨e', he⟩ := chunkedRun_broken_append hs x
    rw [hr] at he; cases he
  | done c' ts rest =>
    have := chunkedRun_done_append hs x
    rw [hr] at this; cases this

end Http1Rfc.TrailerRef
