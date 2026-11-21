import Http1Reference.ChunkedFacts7

/-!
# The chunk extensions a server has received (RFC 9112 7.1.1)

RFC 9112 7.1.1: "A server ought to limit the total length of chunk extensions
received in a request to an amount reasonable for the services provided, in
the same way that it applies length limitations and timeouts for other parts
of a message, and generate an appropriate 4xx (Client Error) response if that
amount is exceeded."

The spec counts the extension octets of the chunk-size lines received so far
(`ChunkExtReceived`): those of whole chunks, and those of the line after them,
as far as it has arrived. `chunkExtOverB` decides whether some such count is
over a limit. It walks the chunks at the front of the octets one by one
(`chunkSplit`), adding the extension octets of each chunk-size line, and stops
once the data of the chunks walked would pass `bound`. With `bound` the length
of the octets it never stops early (`chunkExtOverB_iff`). The other bound the
server uses is the content it read before a chunk over its content limit:
then the walk stops at that chunk's size line (`chunkExtOverB_trip`).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

open ChunkedFacts

/-! ## One chunk at the front of the octets -/

/-- The chunk at the front of `s` (RFC 9112 7.1: chunk-size [ chunk-ext ] CRLF
chunk-data CRLF), the octets after it, and its size. -/
def chunkSplit (s : Bytes) : Option (Bytes × Bytes × Nat) :=
  match readSizeLine s with
  | .line l rest =>
    match parseChunkLine l with
    | some (n, _) =>
      if n = 0 then none
      else
        match rest.drop n with
        | x :: y :: r =>
          if x = bCR ∧ y = bLF then some (l ++ bCR :: bLF :: (rest.take n ++ [bCR, bLF]), r, n)
          else none
        | _ => none
    | none => none
  | _ => none

/-- The size of the chunk a part holds. -/
def partSize (q : Bytes) : Nat :=
  match chunkSplit q with
  | some (_, _, n) => n
  | none => 0

theorem chunkSplit_line {l : Bytes} (hl : Clean l) (Y : Bytes) :
    chunkSplit (l ++ bCR :: bLF :: Y) =
      match parseChunkLine l with
      | some (n, _) =>
        if n = 0 then none
        else
          match Y.drop n with
          | x :: y :: r =>
            if x = bCR ∧ y = bLF then some (l ++ bCR :: bLF :: (Y.take n ++ [bCR, bLF]), r, n)
            else none
          | _ => none
      | none => none := by
  unfold chunkSplit
  rw [rs_line hl]

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem chunkSplit_complete {q : Bytes} {d : Chunk} (hc : RecvChunk ch q d) (r : Bytes) :
    chunkSplit (q ++ r) = some (q, r, d.data.length) := by
  obtain ⟨l, hl, hp, hne, rfl⟩ := recvChunk_inv h hc
  have e : l ++ bCR :: bLF :: (d.data ++ [bCR, bLF]) ++ r =
      l ++ bCR :: bLF :: (d.data ++ bCR :: bLF :: r) := by simp
  have hn : d.data.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
  rw [e, chunkSplit_line hl, hp]
  simp [hn]

theorem partSize_of {q : Bytes} {d : Chunk} (hc : RecvChunk ch q d) :
    partSize q = d.data.length := by
  have := chunkSplit_complete h hc []
  rw [List.append_nil] at this
  simp [partSize, this]

theorem chunkSplit_sound {s q r : Bytes} {n : Nat} (hs : chunkSplit s = some (q, r, n)) :
    s = q ++ r ∧ ∃ d, RecvChunk ch q d ∧ d.data.length = n := by
  obtain ⟨l, hl, hshape⟩ := size_cases s
  rcases hshape with rfl | rfl | ⟨r0, rfl⟩ | ⟨r0, rfl⟩ | ⟨y, r0, hy, rfl⟩
  · unfold chunkSplit at hs; rw [rs_unf hl] at hs; cases hs
  · unfold chunkSplit at hs; rw [rs_unfcr hl] at hs; cases hs
  · rw [chunkSplit_line hl] at hs
    cases hp : parseChunkLine l with
    | none => rw [hp] at hs; cases hs
    | some pe =>
      obtain ⟨n0, e⟩ := pe
      rw [hp] at hs
      by_cases hz : n0 = 0
      · simp [hz] at hs
      · simp only [hz, ↓reduceIte] at hs
        cases hd : r0.drop n0 with
        | nil => rw [hd] at hs; cases hs
        | cons x t =>
          cases t with
          | nil => rw [hd] at hs; cases hs
          | cons y r1 =>
            rw [hd] at hs
            by_cases hxy : x = bCR ∧ y = bLF
            · obtain ⟨rfl, rfl⟩ := hxy
              simp only [and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl, rfl⟩ := hs
              have hr0 : r0 = r0.take n0 ++ bCR :: bLF :: r1 := by
                rw [← hd, List.take_append_drop]
              have hlen : n0 < r0.length := by
                have := congrArg List.length hr0
                simp only [List.length_append, List.length_cons, List.length_take] at this
                omega
              have htl : (r0.take n0).length = n0 := by rw [List.length_take]; omega
              have hne : r0.take n0 ≠ [] := by
                intro e0; rw [e0] at htl; simp at htl; omega
              refine ⟨?_, ⟨e, r0.take n0⟩, recvChunk_mk h hl (by rw [htl]; exact hp) hne, htl⟩
              conv => lhs; rw [hr0]
              simp
            · simp only [hxy, ↓reduceIte] at hs; cases hs
  · unfold chunkSplit at hs; rw [rs_bad_lf hl] at hs; cases hs
  · unfold chunkSplit at hs; rw [rs_bad_cr hl hy] at hs; cases hs

end

/-! ## Walking the chunks -/

/-- From a chunk boundary, with `a` extension octets and `k` data octets counted
before it: is some count over `maxExt`, walking only chunks whose data stays
within `bound`? -/
def extGo (maxExt bound : Nat) : Nat → Nat → Nat → Bytes → Bool
  | 0, _, _, _ => false
  | f + 1, a, k, s =>
    decide (a + chunkExtOctets (lineStart s) > maxExt) ||
      match chunkSplit s with
      | some (p, r, n) =>
        decide (k + n ≤ bound) && extGo maxExt bound f (a + chunkExtOctets (lineStart p)) (k + n) r
      | none => false

/-- Some count of the chunk extensions received, over chunks whose data stays
within `bound`, is over `maxExt`. -/
def chunkExtOverB (maxExt bound : Nat) (s : Bytes) : Bool :=
  extGo maxExt bound (s.length + 1) 0 0 s

/-- What `extGo` decides, as the spec counts the extension octets. -/
def ExtWithin (ch : Choices) (maxExt bound a k : Nat) (s : Bytes) : Prop :=
  ∃ parts chunks tail, s = concat parts ++ tail ∧ Each2 (RecvChunk ch) parts chunks ∧
    k + (parts.map partSize).sum ≤ bound ∧
    a + (parts.map (fun p => chunkExtOctets (lineStart p))).sum +
      chunkExtOctets (lineStart tail) > maxExt

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem extGo_iff (maxExt bound : Nat) : ∀ (f a k : Nat) (s : Bytes), s.length < f → k ≤ bound →
    (extGo maxExt bound f a k s = true ↔ ExtWithin ch maxExt bound a k s)
  | 0, _, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, a, k, s, hf, hk => by
    constructor
    · intro hg
      unfold extGo at hg
      rw [Bool.or_eq_true] at hg
      rcases hg with h1 | h2
      · exact ⟨[], [], s, by simp [concat], Each2.nil, by simpa using hk, by simpa using h1⟩
      · cases hcs : chunkSplit s with
        | none => rw [hcs] at h2; cases h2
        | some v =>
          obtain ⟨p, r, n⟩ := v
          rw [hcs] at h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          obtain ⟨hkn, hrec⟩ := h2
          obtain ⟨rfl, d, hd, hdl⟩ := chunkSplit_sound h hcs
          have hpl : 0 < p.length := by
            obtain ⟨l, _, _, _, rfl⟩ := recvChunk_inv h hd
            simp only [List.length_append, List.length_cons]; omega
          have hrl : r.length < f := by
            simp only [List.length_append] at hf
            omega
          obtain ⟨parts, chunks, tail, hs, he, hb, hv⟩ :=
            (extGo_iff maxExt bound f _ _ r hrl hkn).mp hrec
          refine ⟨p :: parts, d :: chunks, tail, by rw [hs]; simp [concat], Each2.cons hd he, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons, partSize_of h hd, hdl]
            omega
          · simp only [List.map_cons, List.sum_cons]
            omega
    · rintro ⟨parts, chunks, tail, hs, he, hb, hv⟩
      unfold extGo
      rw [Bool.or_eq_true]
      cases he with
      | nil =>
        left
        simp only [concat, List.foldr_nil, List.nil_append] at hs
        subst hs
        simpa using hv
      | @cons p d ps ds hd hrest =>
        right
        have hs' : s = p ++ (concat ps ++ tail) := by rw [hs]; simp [concat]
        rw [hs', chunkSplit_complete h hd]
        simp only [List.map_cons, List.sum_cons, partSize_of h hd] at hb hv
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hpl : 0 < p.length := by
          obtain ⟨l, _, _, _, rfl⟩ := recvChunk_inv h hd
          simp only [List.length_append, List.length_cons]; omega
        have hrl : (concat ps ++ tail).length < f := by
          rw [hs'] at hf
          simp only [List.length_append] at hf ⊢
          omega
        refine ⟨by omega, (extGo_iff maxExt bound f _ _ _ hrl (by omega)).mpr
          ⟨ps, ds, tail, rfl, hrest, by omega, by omega⟩⟩

/-- A chunk holds no more data than its octets. -/
theorem partSize_le {q : Bytes} {d : Chunk} (hc : RecvChunk ch q d) : partSize q ≤ q.length := by
  rw [partSize_of h hc]
  obtain ⟨l, _, _, _, rfl⟩ := recvChunk_inv h hc
  simp only [List.length_append, List.length_cons]
  omega

theorem sizes_le {parts : List Bytes} {chunks : List Chunk}
    (he : Each2 (RecvChunk ch) parts chunks) : (parts.map partSize).sum ≤ (concat parts).length := by
  induction he with
  | nil => simp
  | @cons p d ps ds hd _ ih =>
    have := partSize_le h hd
    simp only [List.map_cons, List.sum_cons, concat, List.foldr_cons, List.length_append]
    simp only [concat] at ih
    omega

/-- With the octets' own length as the bound, `chunkExtOverB` decides the spec's
count (RFC 9112 7.1.1, `ChunkExtReceived`). -/
theorem chunkExtOverB_iff (maxExt : Nat) (s : Bytes) :
    chunkExtOverB maxExt s.length s = true ↔ ∃ n, ChunkExtReceived ch s n ∧ n > maxExt := by
  unfold chunkExtOverB
  rw [extGo_iff h maxExt s.length _ 0 0 s (Nat.lt_succ_self _) (Nat.zero_le _)]
  constructor
  · rintro ⟨parts, chunks, tail, hs, he, _, hv⟩
    exact ⟨_, ⟨parts, chunks, tail, hs, he, rfl⟩, by simpa using hv⟩
  · rintro ⟨n, ⟨parts, chunks, tail, hs, he, rfl⟩, hv⟩
    refine ⟨parts, chunks, tail, hs, he, ?_, by simpa using hv⟩
    have := sizes_le h he
    have hl : (concat parts).length ≤ s.length := by rw [hs]; simp
    omega

end

/-! ## The line at the front of octets that hold a line end -/

theorem takeWhile_append_mem {p : Byte → Bool} : ∀ (X Y : Bytes), (∃ x ∈ X, p x = false) →
    (X ++ Y).takeWhile p = X.takeWhile p
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: X, Y, ⟨z, hz, hpz⟩ => by
    by_cases hx : p x = true
    · rw [List.cons_append, List.takeWhile_cons_of_pos hx, List.takeWhile_cons_of_pos hx]
      have : z ∈ X := by
        rcases List.mem_cons.mp hz with rfl | h'
        · rw [hpz] at hx; cases hx
        · exact h'
      rw [takeWhile_append_mem X Y ⟨z, this, hpz⟩]
    · have hx' : p x = false := by simpa using hx
      rw [List.cons_append, List.takeWhile_cons_of_neg (by simp [hx']),
        List.takeWhile_cons_of_neg (by simp [hx'])]

theorem lineStart_append {X : Bytes} (hX : bLF ∈ X) (Y : Bytes) :
    lineStart (X ++ Y) = lineStart X := by
  unfold lineStart
  rw [takeWhile_append_mem X Y ⟨bLF, hX, by decide⟩]

/-! ## The chunks before a given line -/

section
variable {ch : Choices} (h : StrictLines ch)
include h

/-- The value of a count that walks the first `j` of the chunks `P` and stops at
the line after them: the extension octets of their size lines, and of the line
that starts at `T`. -/
def countAt (P : List Bytes) (j : Nat) (T : Bytes) : Nat :=
  ((P.take j).map (fun p => chunkExtOctets (lineStart p))).sum +
    chunkExtOctets (lineStart (concat (P.drop j) ++ T))

omit h in
theorem concat_take_drop (P : List Bytes) (j : Nat) :
    concat (P.take j) ++ concat (P.drop j) = concat P := by
  rw [← concat_append, List.take_append_drop]

/-- The chunks at the front of `concat P ++ (raw ++ CRLF ++ Y)`, with `raw` a line:
the first `j` of `P`, or all of `P` and a chunk that starts at `raw`. -/
theorem decomp {P : List Bytes} {cs : List Chunk} (hP : Each2 (RecvChunk ch) P cs)
    {raw : Bytes} (Y : Bytes) :
    ∀ {qs : List Bytes} {ds : List Chunk} {T : Bytes}, Each2 (RecvChunk ch) qs ds →
      concat qs ++ T = concat P ++ (raw ++ bCR :: bLF :: Y) →
      (∃ j, j ≤ P.length ∧ qs = P.take j ∧ T = concat (P.drop j) ++ (raw ++ bCR :: bLF :: Y)) ∨
      (∃ q d rest, qs = P ++ q :: rest ∧ RecvChunk ch q d ∧
        ∃ T', raw ++ bCR :: bLF :: Y = q ++ T') := by
  induction hP with
  | nil =>
    intro qs ds T hq he
    cases hq with
    | nil =>
      left
      exact ⟨0, Nat.zero_le _, rfl, by simpa [concat] using he⟩
    | @cons q d qs' ds' hd _ =>
      right
      exact ⟨q, d, qs', rfl, hd, concat qs' ++ T, by
        simpa [concat, List.append_assoc] using he.symm⟩
  | @cons p c P' cs' hc _ ih =>
    intro qs ds T hq he
    cases hq with
    | nil =>
      left
      exact ⟨0, Nat.zero_le _, rfl, by simpa [concat] using he⟩
    | @cons q d qs' ds' hd hq' =>
      have e1 : q ++ (concat qs' ++ T) = p ++ (concat P' ++ (raw ++ bCR :: bLF :: Y)) := by
        simpa [concat] using he
      have a := chunkSplit_complete h hd (concat qs' ++ T)
      have b := chunkSplit_complete h hc (concat P' ++ (raw ++ bCR :: bLF :: Y))
      rw [e1, b] at a
      simp only [Option.some.injEq, Prod.mk.injEq] at a
      obtain ⟨rfl, hrest, _⟩ := a
      rcases ih hq' hrest.symm with ⟨j, hj, rfl, hT⟩ | ⟨q', d', rest, rfl, hd', T', hT'⟩
      · left
        exact ⟨j + 1, by simp; omega, by simp, by simpa using hT⟩
      · right
        exact ⟨q', d', rest, by simp, hd', T', hT'⟩

/-- A chunk that starts at a line `raw`: its size is the one `raw` gives. -/
theorem chunk_at_line {raw Y q T' : Bytes} {d : Chunk} (hraw : Clean raw)
    (hd : RecvChunk ch q d) (he : raw ++ bCR :: bLF :: Y = q ++ T') :
    ∃ e, parseChunkLine raw = some (d.data.length, e) ∧ raw.length + 2 < q.length := by
  obtain ⟨l, hl, hp, hne, rfl⟩ := recvChunk_inv h hd
  have e2 : raw ++ bCR :: bLF :: Y = l ++ bCR :: bLF :: (d.data ++ bCR :: bLF :: T') := by
    rw [he]; simp
  have := congrArg readSizeLine e2
  rw [rs_line hraw, rs_line hl] at this
  injection this with h1 _
  subst h1
  refine ⟨d.exts, hp, ?_⟩
  have : 0 < d.data.length := List.length_pos_iff.mpr hne
  simp only [List.length_append, List.length_cons]
  omega

omit h in
theorem lf_mem_line (A raw : Bytes) : bLF ∈ A ++ (raw ++ [bCR, bLF]) := by simp

omit h in
/-- The count at the `j`-th chunk does not depend on the octets after the line
that follows `P`. -/
theorem countAt_line (P : List Bytes) (j : Nat) (raw Y : Bytes) :
    chunkExtOctets (lineStart (concat (P.drop j) ++ (raw ++ bCR :: bLF :: Y))) =
      chunkExtOctets (lineStart (concat (P.drop j) ++ (raw ++ [bCR, bLF]))) := by
  have e : concat (P.drop j) ++ (raw ++ bCR :: bLF :: Y) =
      concat (P.drop j) ++ (raw ++ [bCR, bLF]) ++ Y := by simp
  rw [e, lineStart_append (lf_mem_line _ _) Y]

omit h in
/-- A count over the first `j` chunks of `P` and the line after them. -/
theorem count_prefix {P : List Bytes} {cs : List Chunk} (hP : Each2 (RecvChunk ch) P cs)
    (j : Nat) (T : Bytes) :
    ∃ chunks, Each2 (RecvChunk ch) (P.take j) chunks ∧
      concat P ++ T = concat (P.take j) ++ (concat (P.drop j) ++ T) := by
  induction hP generalizing j with
  | nil => exact ⟨[], by simp; exact Each2.nil, by simp [concat]⟩
  | @cons p c P' cs' hc _ ih =>
    cases j with
    | zero => exact ⟨[], by simp; exact Each2.nil, by simp [concat]⟩
    | succ j =>
      obtain ⟨chs, hchs, _⟩ := ih j
      refine ⟨c :: chs, by simp; exact Each2.cons hc hchs, ?_⟩
      rw [← List.append_assoc, concat_take_drop]

omit h in
theorem sizes_take (P : List Bytes) (j : Nat) :
    ((P.take j).map partSize).sum ≤ (P.map partSize).sum := by
  have e : (P.map partSize).sum =
      ((P.take j).map partSize).sum + ((P.drop j).map partSize).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

theorem data_sizes {P : List Bytes} {cs : List Chunk} (hP : Each2 (RecvChunk ch) P cs) :
    (P.map partSize).sum = (concat (cs.map (·.data))).length := by
  induction hP with
  | nil => simp [concat]
  | @cons p c P' cs' hc _ ih =>
    simp only [List.map_cons, List.sum_cons, ih, partSize_of h hc, concat, List.foldr_cons,
      List.length_append]

/-- The counts of the extension octets received in `concat P ++ (raw ++ CRLF ++ Y)`
that walk only the chunks of `P`: one for each `j`, whatever `Y` holds. -/
theorem within_iff {P : List Bytes} {cs : List Chunk} (hP : Each2 (RecvChunk ch) P cs)
    {raw : Bytes} (Y : Bytes) (maxExt : Nat)
    (hbig : ∀ q d T', RecvChunk ch q d → raw ++ bCR :: bLF :: Y = q ++ T' →
      (P.map partSize).sum + d.data.length > (P.map partSize).sum) :
    ExtWithin ch maxExt (P.map partSize).sum 0 0 (concat P ++ (raw ++ bCR :: bLF :: Y)) ↔
      ∃ j, j ≤ P.length ∧ countAt P j (raw ++ [bCR, bLF]) > maxExt := by
  constructor
  · rintro ⟨qs, ds, T, hs, hq, hb, hv⟩
    rcases decomp h hP Y hq hs.symm with ⟨j, hj, rfl, rfl⟩ | ⟨q, d, rest, rfl, hd, T', hT'⟩
    · refine ⟨j, hj, ?_⟩
      unfold countAt
      rw [← countAt_line P j raw Y]
      simpa using hv
    · exfalso
      have := hbig q d T' hd hT'
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        partSize_of h hd] at hb
      omega
  · rintro ⟨j, hj, hv⟩
    obtain ⟨chs, hchs, he⟩ := count_prefix hP j (raw ++ bCR :: bLF :: Y)
    refine ⟨P.take j, chs, concat (P.drop j) ++ (raw ++ bCR :: bLF :: Y), he, hchs,
      by simpa using sizes_take P j, ?_⟩
    unfold countAt at hv
    rw [countAt_line P j raw Y]
    simpa using hv

/-- The spec's counts on `concat P ++ (raw ++ CRLF ++ Y)` when no chunk can start at
`raw` (the last-chunk line, or a line with nothing after it). -/
theorem received_iff {P : List Bytes} {cs : List Chunk} (hP : Each2 (RecvChunk ch) P cs)
    {raw : Bytes} (Y : Bytes) (maxExt : Nat)
    (hnone : ∀ q d T', RecvChunk ch q d → raw ++ bCR :: bLF :: Y = q ++ T' → False) :
    (∃ n, ChunkExtReceived ch (concat P ++ (raw ++ bCR :: bLF :: Y)) n ∧ n > maxExt) ↔
      ∃ j, j ≤ P.length ∧ countAt P j (raw ++ [bCR, bLF]) > maxExt := by
  constructor
  · rintro ⟨n, ⟨qs, ds, T, hs, hq, rfl⟩, hv⟩
    rcases decomp h hP Y hq hs.symm with ⟨j, hj, rfl, rfl⟩ | ⟨q, d, rest, _, hd, T', hT'⟩
    · refine ⟨j, hj, ?_⟩
      unfold countAt
      rw [← countAt_line P j raw Y]
      exact hv
    · exact (hnone q d T' hd hT').elim
  · rintro ⟨j, hj, hv⟩
    obtain ⟨chs, hchs, he⟩ := count_prefix hP j (raw ++ bCR :: bLF :: Y)
    refine ⟨_, ⟨P.take j, chs, concat (P.drop j) ++ (raw ++ bCR :: bLF :: Y), he, hchs, rfl⟩, ?_⟩
    unfold countAt at hv
    rw [countAt_line P j raw Y]
    exact hv

/-! ## A body that ended -/

/-- No chunk starts at the last-chunk line. -/
theorem no_chunk_at_last {raw Y : Bytes} {e : List ChunkExt} (hraw : Clean raw)
    (hp : parseChunkLine raw = some (0, e)) :
    ∀ q d T', RecvChunk ch q d → raw ++ bCR :: bLF :: Y = q ++ T' → False := by
  intro q d T' hd he
  obtain ⟨e', hp', _⟩ := chunk_at_line h hraw hd he
  rw [hp] at hp'
  injection hp' with hp'
  injection hp' with h0
  obtain ⟨l, _, _, hne, _⟩ := recvChunk_inv h hd
  exact hne (List.eq_nil_of_length_eq_zero h0.symm)

/-- After a chunked body ends, the count of its chunk extensions does not change
with what follows. -/
theorem received_framed {s d t : Bytes} (hf : Framed ch s d t) (maxExt : Nat) (more : Bytes) :
    (∃ n, ChunkExtReceived ch (s ++ more) n ∧ n > maxExt) ↔
      ∃ n, ChunkExtReceived ch s n ∧ n > maxExt := by
  obtain ⟨P, cs, lastRaw, lastLine, exts, rfl, hP, hlf, hn, hlast, _⟩ := hf
  obtain ⟨hcr, hll⟩ := (normCR_strict h).mp hn
  rw [hll] at hlast
  have hraw : Clean lastRaw := clean_iff.mpr ⟨hcr, hlf⟩
  have hp : parseChunkLine lastRaw = some (0, exts) := by
    have := (lastChunkLine_iff lastRaw exts).mp hlast
    exact (parseChunkLine_iff _ _ _).mpr this
  have e1 : concat P ++ lastRaw ++ CRLF ++ t ++ more =
      concat P ++ (lastRaw ++ bCR :: bLF :: (t ++ more)) := by simp [CRLF]
  have e2 : concat P ++ lastRaw ++ CRLF ++ t = concat P ++ (lastRaw ++ bCR :: bLF :: t) := by
    simp [CRLF]
  rw [e1, e2, received_iff h hP _ maxExt (no_chunk_at_last h hraw hp),
    received_iff h hP _ maxExt (no_chunk_at_last h hraw hp)]

/-- The decision on a body that ended does not change with what follows. -/
theorem chunkExtOverB_framed {s d t : Bytes} (hf : Framed ch s d t) (maxExt : Nat) (more : Bytes) :
    chunkExtOverB maxExt (s ++ more).length (s ++ more) = chunkExtOverB maxExt s.length s := by
  apply Bool.eq_iff_iff.mpr
  rw [chunkExtOverB_iff h, chunkExtOverB_iff h]
  exact received_framed h hf maxExt more

/-! ## A body over the content limit -/

/-- A body whose chunks pass the content limit at the size line `raw`: walking the
chunks before it, with their data as the bound, decides the count of the octets
up to the end of that line, whatever follows. -/
theorem chunkExtOverB_trip {P : List Bytes} {cs : List Chunk} (hP : Each2 (RecvChunk ch) P cs)
    {raw : Bytes} (hraw : Clean raw) (Y : Bytes) (maxExt : Nat) :
    chunkExtOverB maxExt (concat (cs.map (·.data))).length (concat P ++ (raw ++ bCR :: bLF :: Y)) =
        true ↔
      ∃ n, ChunkExtReceived ch (concat P ++ (raw ++ [bCR, bLF])) n ∧ n > maxExt := by
  unfold chunkExtOverB
  rw [← data_sizes h hP, extGo_iff h _ _ _ 0 0 _ (Nat.lt_succ_self _) (Nat.zero_le _)]
  have hbig : ∀ q d T', RecvChunk ch q d → raw ++ bCR :: bLF :: Y = q ++ T' →
      (P.map partSize).sum + d.data.length > (P.map partSize).sum := by
    intro q d T' hd _
    obtain ⟨l, _, _, hne, _⟩ := recvChunk_inv h hd
    have : 0 < d.data.length := List.length_pos_iff.mpr hne
    omega
  have hnone : ∀ q d T', RecvChunk ch q d → raw ++ bCR :: bLF :: ([] : Bytes) = q ++ T' →
      False := by
    intro q d T' hd he
    obtain ⟨_, _, hlen⟩ := chunk_at_line h hraw hd he
    have := congrArg List.length he
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  rw [within_iff h hP Y maxExt hbig]
  have e2 : concat P ++ (raw ++ [bCR, bLF]) = concat P ++ (raw ++ bCR :: bLF :: []) := rfl
  rw [e2, received_iff h hP [] maxExt hnone]

end

/-! ## What `chunkedRun` says of the chunks -/

section
variable {ch : Choices} (h : StrictLines ch)
include h

end

/-- Nothing received yet: no chunk extension. -/
theorem chunkExt_nil {ch : Choices} (maxExt : Nat) :
    ¬ ∃ n, ChunkExtReceived ch [] n ∧ n > maxExt := by
  rintro ⟨n, ⟨parts, chunks, tail, hs, he, rfl⟩, hv⟩
  have hl := congrArg List.length hs
  cases he with
  | nil =>
    simp only [concat, List.foldr_nil, List.nil_append] at hs
    subst hs
    simp [lineStart, chunkExtOctets] at hv
  | @cons p d ps ds hd _ =>
    obtain ⟨raw, line, hp, _⟩ := hd
    simp only [concat, List.foldr_cons, hp, List.length_append, List.length_nil, CRLF,
      List.length_cons] at hl
    omega

end Http1Spec.Ref
