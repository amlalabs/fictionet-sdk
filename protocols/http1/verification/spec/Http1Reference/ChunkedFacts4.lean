import Http1Reference.ChunkedFacts3

/-!
# The chunks of a chunked body (RFC 9112 7.1)

`frameGo` is `chunksGo` stopped at the last-chunk line: it returns the octets
after that line instead of reading the trailer section. The chunks and the
last-chunk line at the front of the octets (`Framed`) are what it finds, so the
spec's relations about a chunked body all reduce to its answer and to the
trailer octets.
-/

namespace Http1Spec.Ref.ChunkedFacts

set_option autoImplicit false

/-! ## Octets with no CR and no LF -/

/-- No CR and no LF, as `readSizeLine` tests it. -/
abbrev Clean (l : Bytes) : Prop := l.all (fun x => x != bCR && x != bLF) = true

theorem clean_iff {l : Bytes} : Clean l ↔ bCR ∉ l ∧ bLF ∉ l := by
  unfold Clean
  rw [List.all_eq_true]
  constructor
  · intro h
    exact ⟨fun m => by have := h _ m; simp at this, fun m => by have := h _ m; simp at this⟩
  · rintro ⟨h1, h2⟩ x hx
    have e1 : x ≠ bCR := fun e => h1 (e ▸ hx)
    have e2 : x ≠ bLF := fun e => h2 (e ▸ hx)
    simp [e1, e2]

theorem clean_append {a b : Bytes} (ha : Clean a) (hb : Clean b) : Clean (a ++ b) := by
  show (a ++ b).all _ = true
  rw [List.all_append, ha, hb]
  rfl

theorem clean_of_sizeLine {l : Bytes} {n : Nat} {e : List ChunkExt}
    (h : ChunkSizeLine BWS l n e) : Clean l :=
  clean_iff.mpr (chunkSizeLine_no_crlf h)

/-! ## The chunk-size line on each shape of the octets -/

theorem rs_line {l : Bytes} (hl : Clean l) (r : Bytes) :
    readSizeLine (l ++ bCR :: bLF :: r) = .line l r := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append (fun x : Byte => x != bCR && x != bLF)
    (bCR :: bLF :: r) (by intro x t e; cases e; decide) l hl
  unfold readSizeLine
  simp only [h1, h2]
  simp

theorem rs_unf {l : Bytes} (hl : Clean l) : readSizeLine l = .unfinished l false := by
  have h2 : l.dropWhile (fun x => x != bCR && x != bLF) = [] := dropWhile_all_nil _ l hl
  have h1 : l.takeWhile (fun x => x != bCR && x != bLF) = l := by
    have := List.takeWhile_append_dropWhile (p := fun x : Byte => x != bCR && x != bLF) (l := l)
    rw [h2, List.append_nil] at this
    exact this
  unfold readSizeLine
  simp only [h1, h2]

theorem rs_unfcr {l : Bytes} (hl : Clean l) : readSizeLine (l ++ [bCR]) = .unfinished l true := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append (fun x : Byte => x != bCR && x != bLF)
    [bCR] (by intro x t e; cases e; decide) l hl
  unfold readSizeLine
  simp only [h1, h2]
  simp

theorem rs_bad_lf {l : Bytes} (hl : Clean l) (r : Bytes) :
    readSizeLine (l ++ bLF :: r) = .bad := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append (fun x : Byte => x != bCR && x != bLF)
    (bLF :: r) (by intro x t e; cases e; decide) l hl
  unfold readSizeLine
  simp only [h1, h2]
  simp [show (bLF == bCR) = false by decide]

theorem rs_bad_cr {l : Bytes} (hl : Clean l) {y : Byte} (hy : y ≠ bLF) (r : Bytes) :
    readSizeLine (l ++ bCR :: y :: r) = .bad := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append (fun x : Byte => x != bCR && x != bLF)
    (bCR :: y :: r) (by intro x t e; cases e; decide) l hl
  unfold readSizeLine
  simp only [h1, h2]
  simp [hy]

/-- Every octet string starts with octets that are neither CR nor LF, and then
ends, or goes on with CR at its end, CRLF, LF, or CR and another octet. -/
theorem size_cases (s : Bytes) : ∃ l, Clean l ∧
    (s = l ∨ s = l ++ [bCR] ∨ (∃ r, s = l ++ bCR :: bLF :: r) ∨ (∃ r, s = l ++ bLF :: r) ∨
      ∃ y r, y ≠ bLF ∧ s = l ++ bCR :: y :: r) := by
  refine ⟨s.takeWhile (fun x => x != bCR && x != bLF), takeWhile_all _ s, ?_⟩
  have hs := List.takeWhile_append_dropWhile (p := fun x : Byte => x != bCR && x != bLF) (l := s)
  cases hd : s.dropWhile (fun x => x != bCR && x != bLF) with
  | nil =>
    rw [hd, List.append_nil] at hs
    exact Or.inl hs.symm
  | cons x r =>
    have hx := dropWhile_head _ s x r hd
    rw [hd] at hs
    have hx' : x = bCR ∨ x = bLF := by
      by_cases h1 : x = bCR
      · exact Or.inl h1
      · by_cases h2 : x = bLF
        · exact Or.inr h2
        · simp [h1, h2] at hx
    rcases hx' with rfl | rfl
    · cases r with
      | nil => exact Or.inr (Or.inl hs.symm)
      | cons y r =>
        by_cases hy : y = bLF
        · subst hy
          exact Or.inr (Or.inr (Or.inl ⟨r, hs.symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, r, hy, hs.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hs.symm⟩)))

/-- The octets after a chunk-size line against the chunk size: too few for the
data and its CRLF, the data and one octet, or the data and two octets and more. -/
theorem data_cases (r : Bytes) (size : Nat) :
    r.length ≤ size ∨ (∃ d x, r = d ++ [x] ∧ d.length = size) ∨
    ∃ d x y r', r = d ++ x :: y :: r' ∧ d.length = size := by
  by_cases h : r.length ≤ size
  · exact Or.inl h
  · have hlen : (r.take size).length = size := by
      rw [List.length_take]
      omega
    have hs := List.take_append_drop size r
    cases hd : r.drop size with
    | nil =>
      have := congrArg List.length hd
      rw [List.length_drop, List.length_nil] at this
      omega
    | cons x t =>
      rw [hd] at hs
      cases t with
      | nil => exact Or.inr (Or.inl ⟨_, x, hs.symm, hlen⟩)
      | cons y r' => exact Or.inr (Or.inr ⟨_, x, y, r', hs.symm, hlen⟩)

/-! ## The chunks, without the trailer section -/

/-- What the chunks amount to. -/
inductive Frame where
  /-- The last-chunk line came: the content, and the octets after that line. -/
  | trailer (c t : Bytes)
  /-- The chunks have not ended and still can. -/
  | more (c : Bytes)
  /-- The chunks cannot be read to their end. -/
  | broken (c : Bytes) (e : RequestError)

/-- The reader's answer: the trailer section is read where the chunks end. -/
def Frame.fin (lim : Option BodyLimits) : Frame → ChunkRun
  | .trailer c t => trailerRun lim c t
  | .more c => .more c
  | .broken c e => .broken c e

def Frame.content : Frame → Bytes
  | .trailer c _ => c
  | .more c => c
  | .broken c _ => c

/-- `chunksGo` up to the last-chunk line. -/
def frameGo (lim : Option BodyLimits) : Nat → Bytes → Bytes → Frame
  | 0, c, _ => .more c
  | fuel + 1, c, s =>
    match readSizeLine s with
    | .bad => .broken c .badChunked
    | .unfinished p cr =>
      if (if cr then (parseChunkLine p).isSome else chunkLinePrefixB p) then .more c
      else .broken c .badChunked
    | .line l rest =>
      match parseChunkLine l with
      | none => .broken c .badChunked
      | some (size, _) =>
        if size == 0 then .trailer c rest
        else if (match lim with
            | some b => decide (c.length + size > b.maxContent)
            | none => false) then .broken c .contentTooLarge
        else
          let c' := c ++ rest.take size
          match rest.drop size with
          | [] => .more c'
          | [x] => if x == bCR then .more c' else .broken c' .badChunked
          | x :: y :: rest' =>
            if x == bCR && y == bLF then frameGo lim fuel c' rest' else .broken c' .badChunked

theorem chunksGo_frame (lim : Option BodyLimits) : ∀ (f : Nat) (c s : Bytes),
    chunksGo lim f c s = (frameGo lim f c s).fin lim
  | 0, _, _ => rfl
  | f + 1, c, s => by
    rw [chunksGo, frameGo]
    cases readSizeLine s with
    | bad => rfl
    | unfinished p cr =>
      dsimp only
      cases (if cr = true then (parseChunkLine p).isSome else chunkLinePrefixB p) <;> rfl
    | line l rest =>
      dsimp only
      cases parseChunkLine l with
      | none => rfl
      | some p =>
        obtain ⟨size, e⟩ := p
        dsimp only
        cases size == 0 with
        | true => rfl
        | false =>
          have hov : ∀ (A : ChunkRun) (B : Frame), A = B.fin lim →
              (if (match lim with
                | some b => decide (c.length + size > b.maxContent)
                | none => false) = true then ChunkRun.broken c .contentTooLarge else A) =
              Frame.fin lim (if (match lim with
                | some b => decide (c.length + size > b.maxContent)
                | none => false) = true then Frame.broken c .contentTooLarge else B) := by
            intro A B hAB
            cases lim with
            | none => exact hAB
            | some b =>
              dsimp only
              by_cases hd : decide (c.length + size > b.maxContent) = true <;>
                simp only [hd, ↓reduceIte] <;> first | rfl | exact hAB
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply hov
          · cases rest.drop size with
            | nil => rfl
            | cons x t =>
              cases t with
              | nil =>
                dsimp only
                cases x == bCR <;> rfl
              | cons y r' =>
                dsimp only
                cases (x == bCR && y == bLF) with
                | true => exact chunksGo_frame lim f _ _
                | false => rfl

/-- The content limit is passed by a chunk of this size. -/
def over (lim : Option BodyLimits) (n size : Nat) : Bool :=
  match lim with
  | some b => decide (n + size > b.maxContent)
  | none => false

section
variable (lim : Option BodyLimits) (f : Nat) (c : Bytes)

theorem fg_unf {l : Bytes} (hl : Clean l) :
    frameGo lim (f + 1) c l =
      if chunkLinePrefixB l then .more c else .broken c .badChunked := by
  simp [frameGo, rs_unf hl]

theorem fg_unfcr {l : Bytes} (hl : Clean l) :
    frameGo lim (f + 1) c (l ++ [bCR]) =
      if (parseChunkLine l).isSome then .more c else .broken c .badChunked := by
  simp [frameGo, rs_unfcr hl]

theorem fg_bad_lf {l : Bytes} (hl : Clean l) (r : Bytes) :
    frameGo lim (f + 1) c (l ++ bLF :: r) = .broken c .badChunked := by
  simp [frameGo, rs_bad_lf hl]

theorem fg_bad_cr {l : Bytes} (hl : Clean l) {y : Byte} (hy : y ≠ bLF) (r : Bytes) :
    frameGo lim (f + 1) c (l ++ bCR :: y :: r) = .broken c .badChunked := by
  simp [frameGo, rs_bad_cr hl hy]

theorem fg_none {l : Bytes} (hl : Clean l) (hp : parseChunkLine l = none) (r : Bytes) :
    frameGo lim (f + 1) c (l ++ bCR :: bLF :: r) = .broken c .badChunked := by
  simp [frameGo, rs_line hl, hp]

theorem fg_last {l : Bytes} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (0, e)) (r : Bytes) :
    frameGo lim (f + 1) c (l ++ bCR :: bLF :: r) = .trailer c r := by
  simp [frameGo, rs_line hl, hp]

theorem fg_over {l : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = true) (r : Bytes) :
    frameGo lim (f + 1) c (l ++ bCR :: bLF :: r) = .broken c .contentTooLarge := by
  unfold over at ho
  simp [frameGo, rs_line hl, hp, hz, ho]

theorem fg_short {l r : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = false) (hr : r.length ≤ size) :
    frameGo lim (f + 1) c (l ++ bCR :: bLF :: r) = .more (c ++ r) := by
  unfold over at ho
  simp [frameGo, rs_line hl, hp, hz, ho, List.drop_of_length_le hr, List.take_of_length_le hr]

theorem fg_cr {l d : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = false) (hd : d.length = size) (x : Byte) :
    frameGo lim (f + 1) c (l ++ bCR :: bLF :: (d ++ [x])) =
      if x == bCR then .more (c ++ d) else .broken (c ++ d) .badChunked := by
  unfold over at ho
  subst hd
  simp [frameGo, rs_line hl, hp, hz, ho]

theorem fg_bad_end {l d : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = false) (hd : d.length = size) {x y : Byte}
    (hxy : (x == bCR && y == bLF) = false) (r' : Bytes) :
    frameGo lim (f + 1) c (l ++ bCR :: bLF :: (d ++ x :: y :: r')) =
      .broken (c ++ d) .badChunked := by
  unfold over at ho
  subst hd
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hxy
  simp [frameGo, rs_line hl, hp, hz, ho]
  exact fun hx hy => by rcases hxy with h | h <;> contradiction

theorem fg_chunk {l d : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = false) (hd : d.length = size) (r' : Bytes) :
    frameGo lim (f + 1) c (l ++ bCR :: bLF :: (d ++ bCR :: bLF :: r')) =
      frameGo lim f (c ++ d) r' := by
  unfold over at ho
  subst hd
  simp [frameGo, rs_line hl, hp, hz, ho]

end

/-- Fuel beyond the octets left changes nothing. -/
theorem frameGo_fuel2 (lim : Option BodyLimits) : ∀ (f f' : Nat) (c s : Bytes), s.length < f →
    s.length < f' → frameGo lim f c s = frameGo lim f' c s
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, g + 1, c, s, h, h' => by
    obtain ⟨l, hl, hs⟩ := size_cases s
    rcases hs with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨y, r, hy, rfl⟩
    · rw [fg_unf lim f c hl, fg_unf lim g c hl]
    · rw [fg_unfcr lim f c hl, fg_unfcr lim g c hl]
    · cases hp : parseChunkLine l with
      | none => rw [fg_none lim f c hl hp, fg_none lim g c hl hp]
      | some p =>
        obtain ⟨size, e⟩ := p
        by_cases hz : size = 0
        · subst hz
          rw [fg_last lim f c hl hp, fg_last lim g c hl hp]
        · by_cases ho : over lim c.length size = true
          · rw [fg_over lim f c hl hp hz ho, fg_over lim g c hl hp hz ho]
          · have ho : over lim c.length size = false := by simpa using ho
            rcases data_cases r size with hr | ⟨d, x, rfl, hd⟩ | ⟨d, x, y', r', rfl, hd⟩
            · rw [fg_short lim f c hl hp hz ho hr, fg_short lim g c hl hp hz ho hr]
            · rw [fg_cr lim f c hl hp hz ho hd, fg_cr lim g c hl hp hz ho hd]
            · by_cases hxy : (x == bCR && y' == bLF) = true
              · obtain ⟨rfl, rfl⟩ : x = bCR ∧ y' = bLF := by simpa using hxy
                rw [fg_chunk lim f c hl hp hz ho hd, fg_chunk lim g c hl hp hz ho hd]
                simp only [List.length_append, List.length_cons] at h h'
                exact frameGo_fuel2 lim f g _ r' (by omega) (by omega)
              · have hxy : (x == bCR && y' == bLF) = false := by simpa using hxy
                rw [fg_bad_end lim f c hl hp hz ho hd hxy, fg_bad_end lim g c hl hp hz ho hd hxy]
    · rw [fg_bad_lf lim f c hl, fg_bad_lf lim g c hl]
    · rw [fg_bad_cr lim f c hl hy, fg_bad_cr lim g c hl hy]

/-- The chunks at the front of `s`, after content `c`. -/
def fr (lim : Option BodyLimits) (c s : Bytes) : Frame := frameGo lim (s.length + 1) c s

theorem chunkedRun_frame (lim : Option BodyLimits) (s : Bytes) :
    chunkedRun lim s = (fr lim [] s).fin lim :=
  chunksGo_frame lim _ _ _

section
variable (lim : Option BodyLimits) (c : Bytes)

theorem fr_unf {l : Bytes} (hl : Clean l) :
    fr lim c l = if chunkLinePrefixB l then .more c else .broken c .badChunked :=
  fg_unf lim _ c hl

theorem fr_unfcr {l : Bytes} (hl : Clean l) :
    fr lim c (l ++ [bCR]) =
      if (parseChunkLine l).isSome then .more c else .broken c .badChunked :=
  fg_unfcr lim _ c hl

theorem fr_bad_lf {l : Bytes} (hl : Clean l) (r : Bytes) :
    fr lim c (l ++ bLF :: r) = .broken c .badChunked :=
  fg_bad_lf lim _ c hl r

theorem fr_bad_cr {l : Bytes} (hl : Clean l) {y : Byte} (hy : y ≠ bLF) (r : Bytes) :
    fr lim c (l ++ bCR :: y :: r) = .broken c .badChunked :=
  fg_bad_cr lim _ c hl hy r

theorem fr_none {l : Bytes} (hl : Clean l) (hp : parseChunkLine l = none) (r : Bytes) :
    fr lim c (l ++ bCR :: bLF :: r) = .broken c .badChunked :=
  fg_none lim _ c hl hp r

theorem fr_last {l : Bytes} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (0, e)) (r : Bytes) :
    fr lim c (l ++ bCR :: bLF :: r) = .trailer c r :=
  fg_last lim _ c hl hp r

theorem fr_over {l : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = true) (r : Bytes) :
    fr lim c (l ++ bCR :: bLF :: r) = .broken c .contentTooLarge :=
  fg_over lim _ c hl hp hz ho r

theorem fr_short {l r : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = false) (hr : r.length ≤ size) :
    fr lim c (l ++ bCR :: bLF :: r) = .more (c ++ r) :=
  fg_short lim _ c hl hp hz ho hr

theorem fr_cr {l d : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = false) (hd : d.length = size) (x : Byte) :
    fr lim c (l ++ bCR :: bLF :: (d ++ [x])) =
      if x == bCR then .more (c ++ d) else .broken (c ++ d) .badChunked :=
  fg_cr lim _ c hl hp hz ho hd x

theorem fr_bad_end {l d : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = false) (hd : d.length = size) {x y : Byte}
    (hxy : (x == bCR && y == bLF) = false) (r' : Bytes) :
    fr lim c (l ++ bCR :: bLF :: (d ++ x :: y :: r')) = .broken (c ++ d) .badChunked :=
  fg_bad_end lim _ c hl hp hz ho hd hxy r'

theorem fr_chunk {l d : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0)
    (ho : over lim c.length size = false) (hd : d.length = size) (r' : Bytes) :
    fr lim c (l ++ bCR :: bLF :: (d ++ bCR :: bLF :: r')) = fr lim (c ++ d) r' := by
  unfold fr
  rw [fg_chunk lim _ c hl hp hz ho hd r']
  exact frameGo_fuel2 lim _ _ _ _ (by simp only [List.length_append, List.length_cons]; omega)
    (Nat.lt_succ_self _)

end

/-! ## Chunk-size lines that cannot be completed -/

theorem prefixB_of_parse {l : Bytes} {n : Nat} {e : List ChunkExt}
    (h : parseChunkLine l = some (n, e)) : chunkLinePrefixB l = true :=
  (chunkLinePrefixB_iff l).mpr ⟨[], n, e, by simpa using (parseChunkLine_iff l n e).mp h⟩

theorem prefixB_append {a b : Bytes} (h : chunkLinePrefixB (a ++ b) = true) :
    chunkLinePrefixB a = true := by
  obtain ⟨x, n, e, hx⟩ := (chunkLinePrefixB_iff _).mp h
  exact (chunkLinePrefixB_iff a).mpr ⟨b ++ x, n, e, by simpa using hx⟩

theorem prefixB_false_append {a : Bytes} (h : chunkLinePrefixB a = false) (b : Bytes) :
    chunkLinePrefixB (a ++ b) = false ∧ parseChunkLine (a ++ b) = none := by
  have h1 : chunkLinePrefixB (a ++ b) = false := by
    cases hb : chunkLinePrefixB (a ++ b) with
    | false => rfl
    | true => rw [prefixB_append hb] at h; cases h
  refine ⟨h1, ?_⟩
  cases hp : parseChunkLine (a ++ b) with
  | none => rfl
  | some p =>
    obtain ⟨n, e⟩ := p
    rw [prefixB_of_parse hp] at h1
    cases h1

/-! ## The chunks and the last-chunk line in the spec's terms -/

/-- The chunks and the last-chunk line at the front of `s`: their content `d`,
and the octets `t` after the last-chunk line. -/
def Framed (ch : Choices) (s d t : Bytes) : Prop :=
  ∃ parts chunks lastRaw lastLine exts,
    s = concat parts ++ lastRaw ++ CRLF ++ t ∧ Each2 (RecvChunk ch) parts chunks ∧
    bLF ∉ lastRaw ∧ NormCR ch lastRaw lastLine ∧ LastChunkLine BWS lastLine exts ∧
    d = concat (chunks.map (·.data))

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem framed_last {l : Bytes} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (0, e)) (t : Bytes) : Framed ch (l ++ bCR :: bLF :: t) [] t :=
  ⟨[], [], l, l, e, by simp [concat, CRLF], Each2.nil, (clean_iff.mp hl).2,
    (normCR_strict h).mpr ⟨(clean_iff.mp hl).1, rfl⟩,
    (lastChunkLine_iff _ _).mpr ((parseChunkLine_iff _ _ _).mp hp), rfl⟩

omit h in
theorem zero_line : Clean [bZero] ∧ parseChunkLine [bZero] = some (0, []) :=
  ⟨by decide, (parseChunkLine_iff _ _ _).mpr ((lastChunkLine_iff _ _).mp
    ⟨[bZero], [], rfl, by simp, by decide, ⟨[], rfl, Each2.nil⟩⟩)⟩

theorem framed_zero (t : Bytes) : Framed ch (bZero :: bCR :: bLF :: t) [] t :=
  framed_last h zero_line.1 zero_line.2 t

theorem recvChunk_mk {l d : Bytes} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (d.length, e)) (hd : d ≠ []) :
    RecvChunk ch (l ++ bCR :: bLF :: (d ++ [bCR, bLF])) ⟨e, d⟩ :=
  ⟨l, l, by simp [CRLF], (clean_iff.mp hl).2, (normCR_strict h).mpr ⟨(clean_iff.mp hl).1, rfl⟩,
    (parseChunkLine_iff _ _ _).mp hp, hd⟩

theorem recvChunk_inv {part : Bytes} {ck : Chunk} (hc : RecvChunk ch part ck) :
    ∃ l, Clean l ∧ parseChunkLine l = some (ck.data.length, ck.exts) ∧ ck.data ≠ [] ∧
      part = l ++ bCR :: bLF :: (ck.data ++ [bCR, bLF]) := by
  obtain ⟨raw, line, he, hlf, hn, hs, hd⟩ := hc
  obtain ⟨hcr, rfl⟩ := (normCR_strict h).mp hn
  exact ⟨line, clean_iff.mpr ⟨hcr, hlf⟩, (parseChunkLine_iff _ _ _).mpr hs, hd, by
    rw [he]; simp [CRLF]⟩

omit h in
theorem framed_cons {part r d t : Bytes} {ck : Chunk} (hc : RecvChunk ch part ck)
    (hf : Framed ch r d t) : Framed ch (part ++ r) (ck.data ++ d) t := by
  obtain ⟨parts, chunks, lastRaw, lastLine, exts, he, hp, hlf, hn, hl, hd⟩ := hf
  exact ⟨part :: parts, ck :: chunks, lastRaw, lastLine, exts, by rw [he]; simp [concat],
    Each2.cons hc hp, hlf, hn, hl, by rw [hd]; simp [concat]⟩

/-- The reader goes through whole chunks. -/
theorem fr_skip {parts : List Bytes} {chunks : List Chunk}
    (hp : Each2 (RecvChunk ch) parts chunks) : ∀ (c x : Bytes),
    fr none c (concat parts ++ x) = fr none (c ++ concat (chunks.map (·.data))) x := by
  induction hp with
  | nil => intro c x; simp [concat]
  | @cons part ck parts chunks hc _ ih =>
    intro c x
    obtain ⟨l, hl, hpl, hne, rfl⟩ := recvChunk_inv h hc
    have e : concat ((l ++ bCR :: bLF :: (ck.data ++ [bCR, bLF])) :: parts) ++ x =
        l ++ bCR :: bLF :: (ck.data ++ bCR :: bLF :: (concat parts ++ x)) := by simp [concat]
    have hz : ck.data.length ≠ 0 := by
      intro e0
      exact hne (List.eq_nil_of_length_eq_zero e0)
    rw [e, fr_chunk none c hl hpl hz rfl rfl, ih]
    simp [concat]

/-- The chunks and last-chunk line of the spec are the ones the reader finds. -/
theorem framed_fr {s d t : Bytes} (hf : Framed ch s d t) (c : Bytes) :
    fr none c s = .trailer (c ++ d) t := by
  obtain ⟨parts, chunks, lastRaw, lastLine, exts, he, hp, hlf, hn, hl, hd⟩ := hf
  obtain ⟨hcr, rfl⟩ := (normCR_strict h).mp hn
  have e : concat parts ++ lastLine ++ CRLF ++ t = concat parts ++ (lastLine ++ bCR :: bLF :: t) := by
    simp [CRLF]
  rw [he, e, fr_skip h hp, hd]
  exact fr_last none _ (clean_iff.mpr ⟨hcr, hlf⟩)
    ((parseChunkLine_iff _ _ _).mpr ((lastChunkLine_iff _ _).mp hl)) t

/-- A chunk's data can be completed, and the body ended after it. -/
theorem data_completes {l r : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0) (hr : r.length ≤ size) :
    ∃ ext d, Framed ch (l ++ bCR :: bLF :: r ++ ext) d [bCR, bLF] := by
  obtain ⟨pad, hpad⟩ : ∃ pad : Bytes, pad.length = size - r.length :=
    ⟨List.replicate (size - r.length) bZero, by simp⟩
  have hlen : (r ++ pad).length = size := by
    rw [List.length_append, hpad]
    omega
  have hc := recvChunk_mk h hl (d := r ++ pad) (e := e) (by rw [hlen]; exact hp)
    (by intro e0; rw [e0] at hlen; exact hz hlen.symm)
  have := framed_cons hc (framed_zero h [bCR, bLF])
  exact ⟨pad ++ bCR :: bLF :: bZero :: bCR :: bLF :: [bCR, bLF], _, by simpa using this⟩

/-- A chunk-size line can be followed by octets that end the body. -/
theorem line_completes {l : Bytes} {n : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (n, e)) :
    ∃ ext d, Framed ch (l ++ bCR :: bLF :: ext) d [bCR, bLF] := by
  by_cases hz : n = 0
  · subst hz
    exact ⟨[bCR, bLF], [], framed_last h hl hp _⟩
  · obtain ⟨ext, d, hf⟩ := data_completes h (r := []) hl hp hz (Nat.zero_le _)
    exact ⟨ext, d, by simpa using hf⟩

theorem ccp_data {l tail d : Bytes} {size : Nat} {e : List ChunkExt} (hl : Clean l)
    (hp : parseChunkLine l = some (size, e)) (hz : size ≠ 0) (hpre : d <+: tail.take size) :
    Interface.ChunkContentPrefix ch (l ++ bCR :: bLF :: tail) d := by
  have := Interface.ChunkContentPrefix.data (ch := ch) (raw := l) (line := l) (tail := tail)
    (content := d) (size := size) (exts := e) (clean_iff.mp hl).2
    ((normCR_strict h).mpr ⟨(clean_iff.mp hl).1, rfl⟩) ((parseChunkLine_iff _ _ _).mp hp)
    (Nat.pos_of_ne_zero hz) hpre
  simpa [CRLF] using this

/-! ## What the reader's answer says of the octets -/

/-- What an answer of the reader, started after content `c`, says of `s`. -/
def FrameOk (ch : Choices) (c s : Bytes) : Frame → Prop
  | .trailer c' t => ∃ d, c' = c ++ d ∧ Framed ch s d t ∧ Interface.ChunkContentPrefix ch s d
  | .more c' => ∃ d, c' = c ++ d ∧ Interface.ChunkContentPrefix ch s d ∧
      ∃ ext d', Framed ch (s ++ ext) d' [bCR, bLF]
  | .broken c' e => e = .badChunked ∧ ∃ d, c' = c ++ d ∧ Interface.ChunkContentPrefix ch s d

omit h in
theorem frameOk_cons {part r c : Bytes} {ck : Chunk} (hc : RecvChunk ch part ck) {F : Frame}
    (hF : FrameOk ch (c ++ ck.data) r F) : FrameOk ch c (part ++ r) F := by
  cases F with
  | trailer c' t =>
    obtain ⟨d, rfl, hf, hpre⟩ := hF
    exact ⟨ck.data ++ d, by simp, framed_cons hc hf, .chunk hc hpre⟩
  | more c' =>
    obtain ⟨d, rfl, hpre, ext, d', hf⟩ := hF
    exact ⟨ck.data ++ d, by simp, .chunk hc hpre, ext, ck.data ++ d', by
      rw [List.append_assoc]; exact framed_cons hc hf⟩
  | broken c' e =>
    obtain ⟨he, d, rfl, hpre⟩ := hF
    exact ⟨he, ck.data ++ d, by simp, .chunk hc hpre⟩

theorem frame_ok : ∀ (n : Nat) (s c : Bytes), s.length ≤ n → FrameOk ch c s (fr none c s)
  | n, s, c, hn => by
    obtain ⟨l, hl, hs⟩ := size_cases s
    rcases hs with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨y, r, hy, rfl⟩
    · rw [fr_unf none c hl]
      split
      · rename_i hb
        obtain ⟨x, m, es, hx⟩ := (chunkLinePrefixB_iff _).mp hb
        obtain ⟨ext, d, hf⟩ := line_completes h (clean_of_sizeLine hx)
          ((parseChunkLine_iff _ _ _).mpr hx)
        exact ⟨[], by simp, .empty _, x ++ bCR :: bLF :: ext, d, by simpa using hf⟩
      · exact ⟨rfl, [], by simp, .empty _⟩
    · rw [fr_unfcr none c hl]
      split
      · rename_i hb
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hb
        obtain ⟨m, es⟩ := p
        obtain ⟨ext, d, hf⟩ := line_completes h hl hp
        exact ⟨[], by simp, .empty _, bLF :: ext, d, by simpa using hf⟩
      · exact ⟨rfl, [], by simp, .empty _⟩
    · cases hp : parseChunkLine l with
      | none =>
        rw [fr_none none c hl hp]
        exact ⟨rfl, [], by simp, .empty _⟩
      | some p =>
        obtain ⟨size, e⟩ := p
        by_cases hz : size = 0
        · subst hz
          rw [fr_last none c hl hp]
          exact ⟨[], by simp, framed_last h hl hp r, .empty _⟩
        · rcases data_cases r size with hr | ⟨d, x, rfl, hd⟩ | ⟨d, x, y', r', rfl, hd⟩
          · rw [fr_short none c hl hp hz rfl hr]
            obtain ⟨ext, d', hf⟩ := data_completes h hl hp hz hr
            exact ⟨r, rfl, ccp_data h hl hp hz (by rw [List.take_of_length_le hr]; exact List.prefix_refl _),
              ext, d', hf⟩
          · have hpre : d <+: (d ++ [x]).take size := by
              rw [List.take_left' hd]
              exact List.prefix_refl _
            rw [fr_cr none c hl hp hz rfl hd]
            split
            · rename_i hx
              have hx : x = bCR := eq_of_beq hx
              subst hx
              have hne : d ≠ [] := by
                intro e0; rw [e0] at hd; exact hz hd.symm
              have hc := recvChunk_mk h hl (d := d) (e := e) (by rw [hd]; exact hp) hne
              have := framed_cons hc (framed_zero h [bCR, bLF])
              exact ⟨d, rfl, ccp_data h hl hp hz hpre,
                bLF :: bZero :: bCR :: bLF :: [bCR, bLF], _, by simpa using this⟩
            · exact ⟨rfl, d, rfl, ccp_data h hl hp hz hpre⟩
          · have hpre : d <+: (d ++ x :: y' :: r').take size := by
              rw [List.take_left' hd]
              exact List.prefix_refl _
            by_cases hxy : (x == bCR && y' == bLF) = true
            · obtain ⟨rfl, rfl⟩ : x = bCR ∧ y' = bLF := by simpa using hxy
              rw [fr_chunk none c hl hp hz rfl hd]
              have hne : d ≠ [] := by
                intro e0; rw [e0] at hd; exact hz hd.symm
              have hc := recvChunk_mk h hl (d := d) (e := e) (by rw [hd]; exact hp) hne
              cases n with
              | zero => simp at hn
              | succ n =>
                have hr' : r'.length ≤ n := by
                  simp only [List.length_append, List.length_cons] at hn
                  omega
                have := frameOk_cons hc (frame_ok n r' (c ++ d) hr')
                simpa using this
            · have hxy : (x == bCR && y' == bLF) = false := by simpa using hxy
              rw [fr_bad_end none c hl hp hz rfl hd hxy]
              exact ⟨rfl, d, rfl, ccp_data h hl hp hz hpre⟩
    · rw [fr_bad_lf none c hl]
      exact ⟨rfl, [], by simp, .empty _⟩
    · rw [fr_bad_cr none c hl hy]
      exact ⟨rfl, [], by simp, .empty _⟩

/-! ## The content limit -/

/-- The server's content limit is passed at a chunk-size line: the chunks before
it, the line, and the reader's answer for all the octets and for the octets up
to the end of that line. -/
def Trip (ch : Choices) (b : BodyLimits) (c s : Bytes) : Prop :=
  ∃ parts chunks raw size exts tail,
    s = concat parts ++ (raw ++ bCR :: bLF :: tail) ∧ Each2 (RecvChunk ch) parts chunks ∧
    Clean raw ∧ parseChunkLine raw = some (size, exts) ∧ size ≠ 0 ∧
    c.length + (concat (chunks.map (·.data))).length + size > b.maxContent ∧
    fr (some b) c s = .broken (c ++ concat (chunks.map (·.data))) .contentTooLarge ∧
    fr (some b) c (concat parts ++ (raw ++ [bCR, bLF])) =
      .broken (c ++ concat (chunks.map (·.data))) .contentTooLarge

/-- A server reads the chunks as a client does, unless the content limit is
passed. -/
theorem trip_or (b : BodyLimits) : ∀ (n : Nat) (s c : Bytes), s.length ≤ n →
    Trip ch b c s ∨ fr (some b) c s = fr none c s
  | n, s, c, hn => by
    obtain ⟨l, hl, hs⟩ := size_cases s
    rcases hs with rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨y, r, hy, rfl⟩
    · exact Or.inr ((fr_unf _ c hl).trans (fr_unf _ c hl).symm)
    · exact Or.inr ((fr_unfcr _ c hl).trans (fr_unfcr _ c hl).symm)
    · cases hp : parseChunkLine l with
      | none => exact Or.inr ((fr_none _ c hl hp r).trans (fr_none _ c hl hp r).symm)
      | some p =>
        obtain ⟨size, e⟩ := p
        by_cases hz : size = 0
        · subst hz
          exact Or.inr ((fr_last _ c hl hp r).trans (fr_last _ c hl hp r).symm)
        · by_cases ho : over (some b) c.length size = true
          · refine Or.inl ⟨[], [], l, size, e, r, by simp [concat], Each2.nil, hl, hp, hz, ?_, ?_, ?_⟩
            · simpa [over, concat] using ho
            · simpa [concat] using fr_over (some b) c hl hp hz ho r
            · simpa [concat] using fr_over (some b) c hl hp hz ho []
          · have ho : over (some b) c.length size = false := by simpa using ho
            rcases data_cases r size with hr | ⟨d, x, rfl, hd⟩ | ⟨d, x, y', r', rfl, hd⟩
            · exact Or.inr ((fr_short _ c hl hp hz ho hr).trans (fr_short _ c hl hp hz rfl hr).symm)
            · exact Or.inr ((fr_cr _ c hl hp hz ho hd x).trans (fr_cr _ c hl hp hz rfl hd x).symm)
            · by_cases hxy : (x == bCR && y' == bLF) = true
              · obtain ⟨rfl, rfl⟩ : x = bCR ∧ y' = bLF := by simpa using hxy
                have hne : d ≠ [] := by
                  intro e0; rw [e0] at hd; exact hz hd.symm
                have hc := recvChunk_mk h hl (d := d) (e := e) (by rw [hd]; exact hp) hne
                cases n with
                | zero => simp at hn
                | succ n =>
                  have hr' : r'.length ≤ n := by
                    simp only [List.length_append, List.length_cons] at hn
                    omega
                  rcases trip_or b n r' (c ++ d) hr' with
                    ⟨parts, chunks, raw, size', exts, tail, rfl, hp', hraw, hpr, hz', hlim, h1, h2⟩ | heq
                  · refine Or.inl ⟨(l ++ bCR :: bLF :: (d ++ [bCR, bLF])) :: parts,
                      ⟨e, d⟩ :: chunks, raw, size', exts, tail, by simp [concat],
                      Each2.cons hc hp', hraw, hpr, hz', ?_, ?_, ?_⟩
                    · simp only [List.length_append, List.map_cons, concat, List.foldr_cons] at hlim ⊢
                      omega
                    · rw [fr_chunk (some b) c hl hp hz ho hd, h1]
                      simp [concat]
                    · have e2 : concat ((l ++ bCR :: bLF :: (d ++ [bCR, bLF])) :: parts) ++
                          (raw ++ [bCR, bLF]) = l ++ bCR :: bLF :: (d ++ bCR :: bLF ::
                            (concat parts ++ (raw ++ [bCR, bLF]))) := by simp [concat]
                      rw [e2, fr_chunk (some b) c hl hp hz ho hd, h2]
                      simp [concat]
                  · exact Or.inr (by
                      rw [fr_chunk (some b) c hl hp hz ho hd, fr_chunk none c hl hp hz rfl hd, heq])
              · have hxy : (x == bCR && y' == bLF) = false := by simpa using hxy
                exact Or.inr ((fr_bad_end _ c hl hp hz ho hd hxy r').trans
                  (fr_bad_end _ c hl hp hz rfl hd hxy r').symm)
    · exact Or.inr ((fr_bad_lf _ c hl r).trans (fr_bad_lf _ c hl r).symm)
    · exact Or.inr ((fr_bad_cr _ c hl hy r).trans (fr_bad_cr _ c hl hy r).symm)

end

end Http1Spec.Ref.ChunkedFacts
