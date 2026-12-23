import Http1TrailerScanner
import Http1TrailerRuledLine

/-! # Where the octets read of a trailer section were first ruled out

`decoder::ruled_out_at` takes the rows of the finished lines one after
another and then the unfinished line, each through `line_ruled_out`. On a
scanner that looked at the octets `W.take pos` (`Abs`), it gives the
threshold of the reference's `okq` over the prefixes of the octets: every
prefix shorter than it can still be the start of a trailer section, and every
prefix from it on cannot (`ruled_out_at_spec`), up to the octets read, or one
more when the scanner saw the octet after a last CR that turned out bare. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts Http1BridgeLinesModel Http1BridgeLines
open Http1Bridge (sb)
open Http1Rfc.TrailerOctets Http1TrailerScanner

namespace Http1TrailerRuled

set_option autoImplicit false

variable {server : Bool} {mt ml : Nat}


/-! ## The reference on the prefixes of the section -/

/-- Whole lines are read as those lines. -/
theorem split_jl : ∀ (ls : List Bytes), (∀ l ∈ ls, bLF ∉ l) → split (joinLines ls) = some (ls, [])
  | ls, h => by
    induction ls using snoc_ind with
    | h0 => rfl
    | h1 ls l ih =>
      have hl : bLF ∉ l := h l (by simp)
      have ih' := ih (fun x hx => h x (by simp [hx]))
      have hj : joinLines (ls ++ [l]) = (joinLines ls ++ (l ++ [bCR])) ++ [bLF] := by
        rw [joinLines_app]; simp [joinLines, CRLF]
      rw [hj, split_snoc, split_append_run _ _ _ _ ih' (by simp [hl]; decide),
        List.nil_append, splitStep_crlf _ _ (by simp)]
      simp

/-- Octets that start with whole lines `ms`, with no LF after them: `okq`
reads them as those lines and the unfinished line after them. -/
theorem okq_cut (q : Bytes) (ms : List Bytes) (hms : ∀ l ∈ ms, bLF ∉ l)
    (hq : q.take (joinLines ms).length = joinLines ms) (hlf : bLF ∉ q.drop (joinLines ms).length) :
    okq q = (trailerLinesOk false ms && trailerTailOk (!ms.isEmpty) (q.drop (joinLines ms).length)) := by
  have he : q = joinLines ms ++ q.drop (joinLines ms).length := by
    conv => lhs; rw [← List.take_append_drop (joinLines ms).length q]
    rw [hq]
  have hs : split q = some (ms, q.drop (joinLines ms).length) := by
    have h1 := split_append_run _ _ _ _ (split_jl ms hms) hlf
    rw [List.nil_append, ← he] at h1
    exact h1
  simp only [okq, hs]

theorem jl_split (ls : List Bytes) (X : Bytes) (m : Nat) :
    joinLines ls ++ X = joinLines (ls.take m) ++ (joinLines (ls.drop m) ++ X) := by
  conv => lhs; rw [← List.take_append_drop m ls]
  rw [Http1Spec.Ref.HeadFacts.joinLines_append, List.append_assoc]

/-- Before line `m`: the lines before it. -/
theorem jl_take (ls : List Bytes) (X : Bytes) (m : Nat) :
    (joinLines ls ++ X).take (off ls m) = joinLines (ls.take m) := by
  rw [jl_split ls X m, Http1Rfc.Lines.off_eq_join, List.take_left]

/-- From line `m` on: the line, its CRLF, and the rest. -/
theorem jl_drop (ls : List Bytes) (X : Bytes) (m : Nat) (hm : m < ls.length) :
    (joinLines ls ++ X).drop (off ls m) =
      ls[m] ++ bCR :: bLF :: (joinLines (ls.drop (m + 1)) ++ X) := by
  rw [jl_split ls X m, Http1Rfc.Lines.off_eq_join, List.drop_left,
    List.drop_eq_getElem_cons hm, Http1Spec.Ref.HeadFacts.joinLines_cons]
  simp

/-- The line `m` that a prefix of `j` octets ends in. -/
theorem locate (ls : List Bytes) (j : Nat) :
    ∃ m, m ≤ ls.length ∧ off ls m ≤ j ∧ (m < ls.length → j < off ls (m + 1)) := by
  have : ∀ k m, ls.length - m = k → m ≤ ls.length → off ls m ≤ j →
      ∃ m, m ≤ ls.length ∧ off ls m ≤ j ∧ (m < ls.length → j < off ls (m + 1)) := by
    intro k
    induction k with
    | zero => intro m hk hm ho; exact ⟨m, hm, ho, fun h => by omega⟩
    | succ k ih =>
      intro m hk hm ho
      by_cases hj : j < off ls (m + 1)
      · exact ⟨m, hm, ho, fun _ => hj⟩
      · exact ih (m + 1) (by omega) (by omega) (by omega)
  exact this _ 0 rfl (Nat.zero_le _) (by simp [off])

/-- The first `m` lines can be those of a section: each is a field line or,
after the first, a continuation. -/
theorem linesOk_take (ls : List Bytes) (m : Nat) :
    trailerLinesOk false (ls.take m) = true ↔
      ∀ i (h : i < ls.length), i < m → trailerLineOk (decide (i ≠ 0)) ls[i] = true := by
  rw [linesOk_iff]
  constructor
  · intro h i hi him
    have := h i (by simp; omega)
    simpa using this
  · intro h i hi
    have hi' : i < ls.length := by simp at hi; omega
    have := h i hi' (by simp at hi; omega)
    simpa using this

/-! ## What `line_ruled_out` can return -/

theorem okv {a b : Usize} (h : (ok a : Result Usize) = ok b) : b = a := by
  rw [Result.ok.injEq] at h; exact h.symm

/-- `line_ruled_out` gives `usize::MAX` or a position at most one past the
line's end. -/
theorem lro_bound (bytes : Slice U8) (start e : Usize) (ended prev : Bool)
    (he : e.val ≤ bytes.val.length) (hbig : bytes.val.length + 2 < Usize.max) (r : Usize)
    (h : http1.decoder.line_ruled_out bytes start e ended prev = ok r) :
    r = core.num.Usize.MAX ∨ r.val ≤ e.val + 1 := by
  have hw : ∀ (a b : Usize), a.val + b.val ≤ e.val + 2 →
      (core.num.Usize.wrapping_add a b).val = a.val + b.val :=
    fun a b hab => Http1Bridge.wadd_val a b (by omega)
  have hw12 : (1#usize : Usize).val = 1 ∧ (2#usize : Usize).val = 2 := by simp
  rw [Http1Bridge.TrailerRuled.line_ruled_out_eq] at h
  simp only [lift, bind_ok] at h
  by_cases h0 : e ≤ start
  · rw [ite_t h0] at h
    exact Or.inl (okv h)
  rw [ite_f h0] at h
  have hlt : start.val < e.val := by
    have : ¬ e.val ≤ start.val := h0
    omega
  obtain ⟨line, hline, hlv⟩ := Http1Bridge.part_spec bytes 0#usize e
  have hll : line.val.length = e.val := by
    rw [hlv]; simp [Http1Bridge.range, he]
  rw [hline, bind_ok, Http1Bridge.at_eq line, bind_ok] at h
  split at h
  · split at h
    · obtain ⟨i2, hi2, -⟩ := Http1Bridge.scan_spec http1.class.FieldByte.Insts.Fictionet_codecAsciiClass
        (fun b => Http1Bridge.fieldByte (Http1ChunkLine.specByte b)) Http1Bridge.FieldByte_has line start
      rw [hi2, bind_ok] at h
      split at h
      · exact Or.inl (okv h)
      · rename_i hb
        have hb' : (core.num.Usize.wrapping_add start i2).val < e.val := by
          have : ¬ e.val ≤ (core.num.Usize.wrapping_add start i2).val := hb
          omega
        rw [Http1Bridge.at_eq line, bind_ok] at h
        split at h <;>
        · have := okv h
          subst this
          right
          rcases hw12 with ⟨h1, h2⟩
          first
            | (rw [hw _ _ (by rw [h2]; omega), h2]; omega)
            | (rw [hw _ _ (by rw [h1]; omega), h1]; omega)
    · have := okv h
      subst this
      right
      rw [hw _ _ (by rw [hw12.1]; omega), hw12.1]; omega
  · obtain ⟨tl, htl, htlv⟩ := Http1Bridge.tail_spec line start
    rw [htl, bind_ok] at h
    obtain ⟨i2, hi2, hi2v⟩ := CodecInputProofs.leading_short_spec
      fictionet_codec.ascii.Token.Insts.Fictionet_codecAsciiClass
      (fun b => isTchar (Http1ChunkLine.specByte b)) Http1ChunkLine.token_spec tl
    rw [hi2, bind_ok] at h
    have hi2le : start.val + i2.val ≤ e.val := by
      have := CodecInputProofs.cnt_le (fun b => isTchar (Http1ChunkLine.specByte b)) tl.val
      rw [← hi2v, htlv, List.length_drop, hll] at this
      omega
    have hcol : (core.num.Usize.wrapping_add start i2).val = start.val + i2.val := hw _ _ (by omega)
    split at h
    · split at h
      · have := okv h
        subst this
        right
        rw [hw _ _ (by rw [hw12.1]; omega), hw12.1]
      · exact Or.inl (okv h)
    · rename_i hne
      have hcne : (core.num.Usize.wrapping_add start i2).val < e.val := by
        have : (core.num.Usize.wrapping_add start i2).val ≠ e.val := fun h' =>
          hne (UScalar.eq_of_val_eq h')
        omega
      rw [Http1Bridge.at_eq line, bind_ok] at h
      split at h
      · split at h <;>
        · have := okv h
          subst this
          right
          rcases hw12 with ⟨h1, h2⟩
          first
            | (rw [hw _ _ (by rw [h2]; omega), h2]; omega)
            | (rw [hw _ _ (by rw [h1]; omega), h1]; omega)
      · obtain ⟨i5, hi5, -⟩ := Http1Bridge.scan_spec
          http1.class.FieldByte.Insts.Fictionet_codecAsciiClass
          (fun b => Http1Bridge.fieldByte (Http1ChunkLine.specByte b)) Http1Bridge.FieldByte_has line
          (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add start i2) 1#usize)
        rw [hi5, bind_ok] at h
        split at h
        · exact Or.inl (okv h)
        · rename_i hb
          have hb' : (core.num.Usize.wrapping_add
              (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add start i2) 1#usize) i5).val <
              e.val := by
            have : ¬ e.val ≤ (core.num.Usize.wrapping_add
              (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add start i2) 1#usize) i5).val := hb
            omega
          rw [Http1Bridge.at_eq line, bind_ok] at h
          split at h <;>
          · have := okv h
            subst this
            right
            rcases hw12 with ⟨h1, h2⟩
            first
              | (rw [hw _ _ (by rw [h2]; omega), h2]; omega)
              | (rw [hw _ _ (by rw [h1]; omega), h1]; omega)


/-! ## The loop over the rows -/

/-- `line_ruled_out` reads the octets before the line's end only. -/
theorem lro_trunc (bytes bytesT : Slice U8) (n : Nat) (hT : bytesT.val = bytes.val.take n)
    (start e : Usize) (ended prev : Bool) (hen : e.val ≤ n) (he : e.val ≤ bytes.val.length) :
    http1.decoder.line_ruled_out bytes start e ended prev =
      http1.decoder.line_ruled_out bytesT start e ended prev := by
  rw [Http1Bridge.TrailerRuled.line_ruled_out_eq, Http1Bridge.TrailerRuled.line_ruled_out_eq]
  obtain ⟨l1, h1, v1⟩ := Http1Bridge.part_spec bytes 0#usize e
  obtain ⟨l2, h2, v2⟩ := Http1Bridge.part_spec bytesT 0#usize e
  have hl : l1 = l2 := by
    apply Slice.ext
    rw [v1, v2, hT]
    simp only [Http1Bridge.range, show (0#usize : Usize).val = 0 from rfl, Nat.zero_le,
      true_and, List.drop_zero, List.length_take]
    have : e.val ≤ min n bytes.val.length := by omega
    simp only [he, this, ↓reduceIte, List.take_take, Nat.min_eq_left hen]
  rw [h1, h2, hl]

theorem slice_take (bytes : Slice U8) (n : Nat) : ∃ bt : Slice U8, bt.val = bytes.val.take n :=
  ⟨Slice.from (bytes.val.take n) (by have := bytes.property; simp), by simp⟩

/-- `line_ruled_out_spec` with a bound on the positions read instead of on the
octets given. -/
theorem line_ruled_out_spec' (bytes : Slice U8) (start e : Usize) (ended prev : Bool) (K : Nat)
    (hse : start.val ≤ e.val) (he : e.val ≤ K) (hKb : K ≤ bytes.val.length)
    (hbigK : K + 2 < Usize.max)
    (hnolf : bLF ∉ ((sb bytes).take e.val).drop start.val)
    (hK : K = e.val ∨ (K = e.val + 1 ∧ ∃ x, (sb bytes)[e.val]? = some x ∧
      ((ended = true ∧ x = bCR) ∨
       (ended = false ∧ x ≠ bLF ∧ x ≠ bCR ∧
         (((sb bytes).take e.val).drop start.val).getLast? = some bCR)))) :
    ∃ r, http1.decoder.line_ruled_out bytes start e ended prev = ok r ∧ start.val < r.val ∧
      ∀ j, start.val ≤ j → j ≤ K →
        trailerTailOk prev (((sb bytes).take j).drop start.val) = decide (j < r.val) := by
  obtain ⟨bt, hbt⟩ := slice_take bytes K
  have hbl : bt.val.length = K := by rw [hbt, List.length_take]; omega
  have hsbt : ∀ j, j ≤ K → (sb bt).take j = (sb bytes).take j := by
    intro j hj
    simp only [sb, Http1ChunkLine.specBytes, hbt, List.map_take, List.take_take,
      Nat.min_eq_left hj]
  rw [lro_trunc bytes bt K hbt start e ended prev he (by omega)]
  obtain ⟨r, hrun, hlt, hth⟩ := Http1Bridge.TrailerRuled.line_ruled_out_spec bt start e ended
    prev K hse (by omega) (by omega) (by rw [hsbt _ he]; exact hnolf) (by
      rcases hK with h | ⟨h, x, hx, hcase⟩
      · exact Or.inl h
      · refine Or.inr ⟨h, x, ?_, by rw [hsbt _ he]; exact hcase⟩
        have : (sb bt)[e.val]? = ((sb bt).take K)[e.val]? := by
          rw [List.getElem?_take, ite_t (by omega)]
        rw [this, hsbt K le_rfl, List.getElem?_take, ite_t (by omega)]
        exact hx)
  exact ⟨r, hrun, hlt, fun j h1 h2 => by rw [← hsbt j h2]; exact hth j h1 h2⟩

/-- `lro_bound` with a bound on the line's end instead of on the octets. -/
theorem lro_bound' (bytes : Slice U8) (start e : Usize) (ended prev : Bool)
    (he : e.val ≤ bytes.val.length) (hbig : e.val + 2 < Usize.max) (r : Usize)
    (h : http1.decoder.line_ruled_out bytes start e ended prev = ok r) :
    r = core.num.Usize.MAX ∨ r.val ≤ e.val + 1 := by
  obtain ⟨bt, hbt⟩ := slice_take bytes e.val
  rw [lro_trunc bytes bt e.val hbt start e ended prev le_rfl he] at h
  exact lro_bound bt start e ended prev (by rw [hbt, List.length_take]; omega)
    (by rw [hbt, List.length_take]; omega) r h

/-- `ruled_out_at`'s loop from row `index` on, with no row ruled out yet: it
stops at the first row `k` that is ruled out, or after the last row. -/
theorem ro_loop (st : http1.lines.Scanner) (rows : Slice http1.lines.Row) (bytes : Slice U8)
    (res : Nat → Usize)
    (hres : ∀ i : Usize, i.val < st.count.val → ∃ row, http1.lines.row rows i = ok row ∧
      http1.decoder.line_ruled_out bytes (UScalar.cast .Usize row.start)
        (UScalar.cast .Usize row.end) true (i != 0#usize) = ok (res i.val)) :
    ∀ (n : Nat) (index : Usize), st.count.val - index.val ≤ n → index.val ≤ st.count.val →
      ∃ k f, http1.decoder.ruled_out_at_loop st rows bytes core.num.Usize.MAX index =
          ok (st.at, st.line, st.phase, st.dirty, st.bare, st.first_cr, st.empties, st.started,
            st.section, st.proper, st.words_at, st.spaces, st.first_sp, st.second_sp, st.start,
            st.count, f) ∧
        index.val ≤ k ∧ k ≤ st.count.val ∧
        (∀ i, index.val ≤ i → i < k → res i = core.num.Usize.MAX) ∧
        ((k < st.count.val ∧ f = res k ∧ f ≠ core.num.Usize.MAX) ∨
          (k = st.count.val ∧ f = core.num.Usize.MAX)) := by
  intro n
  induction n with
  | zero =>
    intro index hn hle
    refine ⟨index.val, core.num.Usize.MAX, ?_, le_rfl, hle, fun i h1 h2 => by omega,
      Or.inr ⟨by omega, rfl⟩⟩
    rw [http1.decoder.ruled_out_at_loop.eq_1]
    have : ¬ index < st.count := by rw [UScalar.lt_equiv]; omega
    simp [this]
  | succ n ih =>
    intro index hn hle
    by_cases hlt : index.val < st.count.val
    · have hlt' : index < st.count := by rw [UScalar.lt_equiv]; exact hlt
      obtain ⟨row, hrow, hr⟩ := hres index hlt
      rw [http1.decoder.ruled_out_at_loop.eq_1]
      simp only [decide_true, decide_eq_true hlt', Bool.and_self, ↓reduceIte, hrow, lift,
        bind_ok, hr]
      have hw : (core.num.Usize.wrapping_add index 1#usize).val = index.val + 1 := by
        rw [Http1BridgeLines.wadd _ _ (by have := Http1BridgeLines.usize_le st.count; simp; omega)]
        simp
      by_cases hm : res index.val = core.num.Usize.MAX
      · rw [hm]
        obtain ⟨k, f, h1, h2, h3, h4, h5⟩ :=
          ih (core.num.Usize.wrapping_add index 1#usize) (by omega) (by omega)
        refine ⟨k, f, h1, by omega, h3, fun i hi1 hi2 => ?_, h5⟩
        by_cases he : i = index.val
        · rw [he]; exact hm
        · exact h4 i (by omega) hi2
      · refine ⟨index.val, res index.val, ?_, le_rfl, by omega, fun i h1 h2 => by omega,
          Or.inl ⟨hlt, rfl, hm⟩⟩
        rw [http1.decoder.ruled_out_at_loop.eq_1]
        simp [hm]
    · refine ⟨index.val, core.num.Usize.MAX, ?_, le_rfl, hle, fun i h1 h2 => by omega,
        Or.inr ⟨by omega, rfl⟩⟩
      rw [http1.decoder.ruled_out_at_loop.eq_1]
      have : ¬ index < st.count := by rw [UScalar.lt_equiv]; omega
      simp [this]

/-- The octets of a prefix from `a` on: a prefix of those read from `a` on. -/
theorem pre_drop (W : Bytes) (a j P : Nat) (h : j ≤ P) :
    (W.take j).drop a = ((W.take P).drop a).take (j - a) := by
  rw [List.drop_take, List.drop_take, List.take_take]
  congr 1
  omega

theorem take_crlf (A R : Bytes) (k : Nat) (hk : k ≤ A.length + 1) :
    (A ++ bCR :: bLF :: R).take k = (A ++ [bCR]).take k := by
  rw [show A ++ bCR :: bLF :: R = (A ++ [bCR]) ++ bLF :: R by simp]
  exact List.take_append_of_le_length (by simp; omega)

/-- `ruled_out_at` on a scanner that looked at the octets `(sb bytes).take
s.pos`, whose finished lines `ls` are none of them empty: the threshold of
`okq` over the prefixes up to `K` octets, `K` the octets read, or one more when
the scanner is in the bare-CR phase right after a CR and the octet after it,
neither LF nor CR, is known; positions up to `K + 2` within `usize`. -/
theorem ruled_out_at_spec {L : Usize} (st : http1.lines.Scanner)
    (rows : Std.Array http1.lines.Row L) (s : MS) (hrel : Rel st rows s) (bytes : Slice U8)
    (h32 : s.pos < 4294967296) (hpos : s.pos ≤ bytes.val.length)
    (ls : List Bytes) (t : Bytes) (hsplit : split ((sb bytes).take s.pos) = some (ls, t))
    (hline : s.line = s.pos - t.length) (hph : PhaseOk t s)
    (hls : LsOk (trLB server mt ml) ls s) (hne : ∀ l ∈ ls, l ≠ [])
    (K : Nat) (hK : K = s.pos ∨ (K = s.pos + 1 ∧ s.phase = .bare ∧
      ((sb bytes).take s.pos).getLast? = some bCR ∧
      ∃ x, (sb bytes)[s.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR))
    (hbigK : K + 2 < Usize.max) :
    ∃ r, http1.decoder.ruled_out_at st (Array.to_slice rows) bytes = ok r ∧
      ∀ j, j ≤ K → okq ((sb bytes).take j) = decide (j < r.val) := by
  have hKb : K ≤ bytes.val.length := by
    rcases hK with h | ⟨h, -, -, x, hx, -⟩
    · omega
    · have : s.pos < (sb bytes).length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
      rw [Http1BridgeLines.sb_length] at this; omega
  have hrel' := hrel
  obtain ⟨hat, hlin, hphs, hdirty, hbare, hfcr, -, -, -, -, -, -, -, -, -, hcnt, -⟩ := hrel'
  have hrows := hls.2.2.2.2.2
  obtain ⟨hq, htlf, hlf⟩ := split_shape _ _ _ hsplit
  have hSl : (sb bytes).length = bytes.val.length := Http1BridgeLines.sb_length bytes
  have hlenq : ((sb bytes).take s.pos).length = s.pos := by rw [List.length_take]; omega
  have hcntls : st.count.val = ls.length := by
    rw [hcnt, hrows, tr_placed, List.length_map, Http1Rfc.Lines.fieldsFrom_length]; simp
  have hoffn : off ls ls.length + t.length = s.pos := by
    have := split_length _ _ _ hsplit; rw [hlenq] at this; omega
  have hlinepos : s.line = off ls ls.length := by omega
  have hmax : Usize.max = core.num.Usize.MAX.val := by simp
  have hoffle : ∀ m, m ≤ ls.length → off ls m ≤ s.pos := fun m hm => by
    have := off_mono ls m ls.length hm; omega
  -- the unfinished line
  have htd : ((sb bytes).take s.pos).drop (off ls ls.length) = t := by
    rw [hq, off_length_eq, List.drop_left]
  -- line `m` in the octets
  have hld : ∀ m (hm : m < ls.length), ((sb bytes).take s.pos).drop (off ls m) =
      ls[m] ++ bCR :: bLF :: (joinLines (ls.drop (m + 1)) ++ t) := fun m hm => by
    rw [hq, jl_drop ls t m hm]
  have hnext : ∀ m (hm : m < ls.length), off ls (m + 1) = off ls m + ls[m].length + 2 :=
    fun m hm => (Http1Rfc.Lines.line_at ls t m hm).2.2
  have hlineP : ∀ m (hm : m < ls.length), off ls m + ls[m].length + 2 ≤ s.pos := fun m hm => by
    have := hoffle (m + 1) hm; rw [hnext m hm] at this; exact this
  -- the octets of line `m` read up to `j`
  have hlj : ∀ m (hm : m < ls.length) j, off ls m ≤ j → j ≤ off ls m + ls[m].length + 1 →
      ((sb bytes).take j).drop (off ls m) = (ls[m] ++ [bCR]).take (j - off ls m) := by
    intro m hm j h1 h2
    rw [pre_drop _ _ _ s.pos (by have := hlineP m hm; omega), hld m hm,
      take_crlf _ _ _ (by omega)]
  have hlcr : ∀ m (hm : m < ls.length),
      ((sb bytes).take (off ls m + ls[m].length + 1)).drop (off ls m) = ls[m] ++ [bCR] := by
    intro m hm
    rw [hlj m hm _ (by omega) le_rfl, List.take_of_length_le (by simp; omega)]
  have hcrok : ∀ m (hm : m < ls.length) (p : Bool),
      trailerTailOk p (ls[m] ++ [bCR]) = trailerLineOk p ls[m] := by
    intro m hm p
    rw [Http1Spec.Ref.ChunkedFacts.tailOk_cr]
    have : ls[m].isEmpty = false := by
      simpa using hne ls[m] (List.getElem_mem hm)
    rw [this, Bool.false_or]
  -- the reference on a prefix that ends in line `m`
  have hokq : ∀ m j, m ≤ ls.length → off ls m ≤ j →
      bLF ∉ ((sb bytes).take j).drop (off ls m) →
      okq ((sb bytes).take j) = (trailerLinesOk false (ls.take m) &&
        trailerTailOk (decide (m ≠ 0)) (((sb bytes).take j).drop (off ls m))) := by
    intro m j hm hmj hnl
    have hlen : (joinLines (ls.take m)).length = off ls m := (Http1Rfc.Lines.off_eq_join ls m).symm
    have hne' : (!(ls.take m).isEmpty) = decide (m ≠ 0) := by
      cases m with
      | zero => simp
      | succ m =>
        cases ls with
        | nil => simp at hm
        | cons a l => simp
    rw [okq_cut _ (ls.take m) (fun l hl => hlf l (List.mem_of_mem_take hl)), hlen, hne']
    · rw [hlen, List.take_take, Nat.min_eq_left hmj]
      have : (sb bytes).take (off ls m) = ((sb bytes).take s.pos).take (off ls m) := by
        rw [List.take_take, Nat.min_eq_left (hoffle m hm)]
      rw [this, hq, jl_take]
    · rw [hlen]; exact hnl
  -- no LF in a prefix of line `m`
  have hnl_line : ∀ m (hm : m < ls.length) j, off ls m ≤ j → j < off ls (m + 1) →
      bLF ∉ ((sb bytes).take j).drop (off ls m) := by
    intro m hm j h1 h2 hmem
    rw [hnext m hm] at h2
    rw [hlj m hm j h1 (by omega)] at hmem
    rcases List.mem_append.mp (List.mem_of_mem_take hmem) with h | h
    · exact hlf _ (List.getElem_mem hm) h
    · simp at h; exact absurd h (by decide)
  -- what is known past the octets read
  have hKle : K ≤ s.pos + 1 := by rcases hK with h | ⟨h, -⟩ <;> omega
  have hnl_tail : ∀ j, off ls ls.length ≤ j → j ≤ K →
      bLF ∉ ((sb bytes).take j).drop (off ls ls.length) := by
    intro j h1 h2 hmem
    by_cases hjp : j ≤ s.pos
    · rw [pre_drop _ _ _ s.pos hjp, htd] at hmem
      exact htlf (List.mem_of_mem_take hmem)
    · rcases hK with h | ⟨h, -, -, x, hx, hxl, -⟩
      · omega
      · have hj : j = s.pos + 1 := by omega
        rw [hj, Http1BridgeLinesModel.take_succ_of _ _ _ hx,
          List.drop_append_of_le_length (by rw [hlenq]; exact hoffle _ le_rfl), htd] at hmem
        rcases List.mem_append.mp hmem with h | h
        · exact htlf h
        · simp at h; exact hxl h.symm
  -- each row
  have hex : ∀ i : Nat, ∃ r : Usize, i < ls.length →
      (∀ iu : Usize, iu.val = i → ∃ row, http1.lines.row (Array.to_slice rows) iu = ok row ∧
        http1.decoder.line_ruled_out bytes (UScalar.cast .Usize row.start)
          (UScalar.cast .Usize row.end) true (iu != 0#usize) = ok r) ∧
      off ls i < r.val ∧
      (r = core.num.Usize.MAX ∨ r.val ≤ off ls i + ls[i]!.length + 1) ∧
      ∀ j, off ls i ≤ j → j ≤ off ls i + ls[i]!.length + 1 →
        trailerTailOk (decide (i ≠ 0)) (((sb bytes).take j).drop (off ls i)) = decide (j < r.val) := by
    intro i
    by_cases hi : i < ls.length
    · obtain ⟨row, hr, h1, h2, -, -, -⟩ :=
        row_line st rows s hrel bytes h32 ls t (split_shape _ _ _ hsplit).1 hpos hls.2.2.2.2.2 i hi
      have hc1 : (UScalar.cast .Usize row.start : Usize).val = off ls i := by
        rw [Http1Bridge.Field.cast_usize_u32, h1]
      have hc2 : (UScalar.cast .Usize row.end : Usize).val = off ls i + ls[i].length := by
        rw [Http1Bridge.Field.cast_usize_u32, h2]
      have hgi : ls[i]! = ls[i] := by simp [hi]
      have hP := hlineP i hi
      have hcr : (sb bytes)[off ls i + ls[i].length]? = some bCR := by
        have h0 : (((sb bytes).take s.pos).drop (off ls i))[ls[i].length]? = some bCR := by
          rw [hld i hi]; simp
        rw [List.getElem?_drop, List.getElem?_take, ite_t (by omega)] at h0
        exact h0
      obtain ⟨r, hrun, hlt, hth⟩ := line_ruled_out_spec' bytes
        (UScalar.cast .Usize row.start) (UScalar.cast .Usize row.end) true (decide (i ≠ 0))
        (off ls i + ls[i].length + 1) (by omega) (by omega) (by omega) (by omega)
        (by
          rw [hc1, hc2, hlj i hi _ (by omega) (by omega)]
          intro hmem
          have := List.mem_of_mem_take hmem
          rw [show off ls i + ls[i].length - off ls i = ls[i].length by omega,
            List.take_left' rfl] at hmem
          exact hlf _ (List.getElem_mem hi) hmem)
        (Or.inr ⟨by rw [hc2], bCR, by rw [hc2]; exact hcr, Or.inl ⟨rfl, rfl⟩⟩)
      refine ⟨r, fun _ => ⟨fun iu hiu => ⟨row, ?_, ?_⟩, by omega, ?_, ?_⟩⟩
      · rw [Http1BridgeLines.row_spec, hiu, hr]; rfl
      · rw [Http1BridgeLines.bne_usize, hiu]; simpa using hrun
      · rw [hgi]
        rcases lro_bound' bytes _ _ _ _ (by omega) (by omega) r hrun with h | h
        · exact Or.inl h
        · rw [hc2] at h; exact Or.inr h
      · intro j hj1 hj2
        rw [← hc1]
        exact hth j (by omega) (by rw [hgi] at hj2; omega)
    · exact ⟨0#usize, fun h => absurd h hi⟩
  choose res hres using hex
  obtain ⟨k, f, hloop, -, hkn, hbefore, hcase⟩ :=
    ro_loop st (Array.to_slice rows) bytes res
      (fun iu hiu => ((hres iu.val (by omega)).1 iu rfl)) _ 0#usize le_rfl (by simp)
  rw [hcntls] at hkn hcase
  -- the rows before `k` are lines of a section
  have hokrow : ∀ i (hi : i < ls.length), res i = core.num.Usize.MAX →
      trailerLineOk (decide (i ≠ 0)) ls[i] = true := by
    intro i hi hm
    obtain ⟨-, -, -, hth⟩ := hres i hi
    have hgi : ls[i]! = ls[i] := by simp [hi]
    have := hth (off ls i + ls[i].length + 1) (by omega) (by rw [hgi])
    rw [hlcr i hi, hcrok i hi, hm] at this
    rw [this]
    simp only [decide_eq_true_eq]
    have := hlineP i hi
    rw [← hmax]; omega
  have hA : ∀ m, m ≤ k → trailerLinesOk false (ls.take m) = true := by
    intro m hm
    rw [linesOk_take]
    intro i hi him
    exact hokrow i hi (hbefore i (by simp) (by omega))
  -- a row whose prefixes all pass
  have hpass : ∀ m (hm : m < ls.length) j, m < k → off ls m ≤ j → j < off ls (m + 1) →
      okq ((sb bytes).take j) = true := by
    intro m hm j hmk h1 h2
    rw [hokq m j hm.le h1 (hnl_line m hm j h1 h2), hA m (by omega), Bool.true_and]
    obtain ⟨-, -, -, hth⟩ := hres m hm
    have hgi : ls[m]! = ls[m] := by simp [hm]
    rw [hth j h1 (by rw [hgi]; rw [hnext m hm] at h2; omega), hbefore m (by simp) hmk]
    simp only [decide_eq_true_eq]
    have := hlineP m hm
    have := hnext m hm
    rw [← hmax]; omega
  unfold http1.decoder.ruled_out_at
  rw [hloop]
  simp only [bind_ok]
  rcases hcase with ⟨hk, hf, hfm⟩ | ⟨hk, hf⟩
  · -- row `k` is ruled out
    have hfne : (f != core.num.Usize.MAX) = true := by simpa using hfm
    simp only [Std.uncurry_apply_pair, hfne, ↓reduceIte]
    refine ⟨f, rfl, fun j hj => ?_⟩
    obtain ⟨-, hlt, hbd, hth⟩ := hres k hk
    have hgk : ls[k]! = ls[k] := by simp [hk]
    rw [← hf, hgk] at hbd
    rw [← hf] at hlt hth
    have hbd' : f.val ≤ off ls k + ls[k].length + 1 := by
      rcases hbd with h | h
      · exact absurd h hfm
      · exact h
    obtain ⟨m, hm, hmj, hmn⟩ := locate ls j
    by_cases hmk : m < k
    · rw [hpass m (by omega) j hmk hmj (hmn (by omega))]
      have := off_mono ls (m + 1) k hmk
      have := hmn (by omega)
      rw [eq_comm, decide_eq_true_iff]; omega
    · by_cases hmk' : m = k
      · subst hmk'
        rw [hokq m j hm hmj (hnl_line m hk j hmj (hmn hk)), hA m le_rfl, Bool.true_and]
        rw [hgk] at hth
        exact hth j hmj (by have := hmn hk; rw [hnext m hk] at this; omega)
      · have hno : trailerLinesOk false (ls.take m) = false := by
          cases h : trailerLinesOk false (ls.take m) with
          | false => rfl
          | true =>
            have h1 := (linesOk_take ls m).mp h k hk (by omega)
            have h2 := hth (off ls k + ls[k].length + 1) (by omega) (by rw [hgk])
            rw [hlcr k hk, hcrok k hk, h1] at h2
            have : f.val ≤ off ls k + ls[k].length + 1 := hbd'
            have := of_decide_eq_true h2.symm
            omega
        have hnl : bLF ∉ ((sb bytes).take j).drop (off ls m) := by
          by_cases hmn' : m < ls.length
          · exact hnl_line m hmn' j hmj (hmn hmn')
          · have : m = ls.length := by omega
            subst this
            exact hnl_tail j hmj hj
        rw [hokq m j hm hmj hnl, hno, Bool.false_and]
        have := off_mono ls (k + 1) m (by omega)
        rw [hnext k hk] at this
        simp only [Bool.false_eq, decide_eq_false_iff_not, not_lt]
        omega
  · -- every row passes: the unfinished line
    subst hk
    have hfe : (f != core.num.Usize.MAX) = false := by rw [hf]; simp
    simp only [Std.uncurry_apply_pair, hfe, Bool.false_eq_true, ↓reduceIte]
    have heta : (⟨st.«at», st.line, st.phase, st.dirty, st.bare, st.first_cr, st.empties,
        st.started, st.section, st.proper, st.words_at, st.spaces, st.first_sp, st.second_sp,
        st.start, st.count⟩ : http1.lines.Scanner) = st := rfl
    rw [heta]
    have htle : t.length ≤ s.pos := by omega
    obtain ⟨tl, htl, hts, htp, hte, -⟩ := tail_spec st rows s hrel (fun hp => by
      have hfc : s.firstCr < t.length := by
        unfold PhaseOk at hph
        rw [hp] at hph
        rw [hph.2.1]
        exact Http1BridgeLinesModel.beforeCr_length_lt t (List.mem_of_getLast? hph.1)
      have := Http1BridgeLines.usize_le st.at
      omega)
    rw [htl, bind_ok]
    have hcz : (st.count != 0#usize) = decide (ls.length ≠ 0) := by
      rw [Http1BridgeLines.bne_usize, hcntls]; rfl
    rw [hcz]
    have hstart : tl.start.val = off ls ls.length := by rw [hts]; exact hlinepos
    -- where the unfinished line ends, and what is known after it
    obtain ⟨hse, hee, hnolf, hK'⟩ : off ls ls.length ≤ tl.end.val ∧ tl.end.val ≤ bytes.val.length ∧
        bLF ∉ ((sb bytes).take tl.end.val).drop tl.start.val ∧
        (K = tl.end.val ∨ (K = tl.end.val + 1 ∧ ∃ x, (sb bytes)[tl.end.val]? = some x ∧
          ((tl.pending = true ∧ x = bCR) ∨
           (tl.pending = false ∧ x ≠ bLF ∧ x ≠ bCR ∧
             (((sb bytes).take tl.end.val).drop tl.start.val).getLast? = some bCR)))) := by
      by_cases hpd : s.phase = .cr ∧ s.bare = false
      · -- a CR that can begin the line's CRLF
        have hpe : tl.pending = true := by rw [htp]; exact decide_eq_true hpd
        have hph' := hph
        unfold PhaseOk at hph'
        rw [hpd.1] at hph'
        obtain ⟨hl, hfc, -, hba⟩ := hph'
        obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp hl
        have hnu : bCR ∉ u := by
          have : t.dropLast.contains bCR = false := by rw [← hba, hpd.2]
          rw [hu, List.dropLast_concat] at this
          simpa using this
        have hbc : beforeCr t = u := by rw [hu]; exact beforeCr_cr u hnu
        have hev : tl.end.val = off ls ls.length + u.length := by
          rw [hte, ite_t hpd, hfc, hbc, hlinepos]
        have htl' : t.length = u.length + 1 := by rw [hu]; simp
        have hKp : K = s.pos := by
          rcases hK with h | ⟨-, hb, -⟩
          · exact h
          · rw [hpd.1] at hb; cases hb
        refine ⟨by omega, by omega, ?_, Or.inr ⟨by omega, bCR, ?_, Or.inl ⟨hpe, rfl⟩⟩⟩
        · rw [hstart, pre_drop _ _ _ s.pos (by omega), htd]
          intro hm
          exact htlf (List.mem_of_mem_take hm)
        · have h0 : ((sb bytes).take s.pos)[off ls ls.length + u.length]? = some bCR := by
            rw [hq, off_length_eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
              hu]
            simp
          rw [List.getElem?_take, ite_t (by omega)] at h0
          rw [hev]; exact h0
      · -- the line read to the octets' end
        have hpe : tl.pending = false := by rw [htp]; exact decide_eq_false hpd
        have hev : tl.end.val = s.pos := by rw [hte, ite_f hpd]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [hstart, hev, htd]; exact htlf
        · rcases hK with h | ⟨h, hb, hgl, x, hx, hxl, hxc⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨by omega, x, by rw [hev]; exact hx, Or.inr ⟨hpe, hxl, hxc, ?_⟩⟩
            rw [hstart, hev, htd]
            have hph' := hph
            unfold PhaseOk at hph'
            rw [hb] at hph'
            have htne : t ≠ [] := List.ne_nil_of_mem hph'.2.1
            rw [hq, List.getLast?_append_of_ne_nil _ htne] at hgl
            exact hgl
    obtain ⟨r, hrun, hlt, hth⟩ := line_ruled_out_spec' bytes tl.start
      tl.end tl.pending (decide (ls.length ≠ 0)) K (by omega)
      (by rcases hK' with h | ⟨h, -⟩ <;> omega) hKb hbigK hnolf hK'
    refine ⟨r, hrun, fun j hj => ?_⟩
    obtain ⟨m, hm, hmj, hmn⟩ := locate ls j
    by_cases hmk : m < ls.length
    · rw [hpass m hmk j hmk hmj (hmn hmk)]
      have := off_mono ls (m + 1) ls.length hmk
      have := hmn hmk
      rw [eq_comm, decide_eq_true_iff]; omega
    · have : m = ls.length := by omega
      subst this
      rw [hokq _ j hm hmj (hnl_tail j hmj hj), hA _ le_rfl, Bool.true_and, ← hstart]
      exact hth j (by omega) hj

#print axioms Http1TrailerRuled.ruled_out_at_spec

end Http1TrailerRuled
