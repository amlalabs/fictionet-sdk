import Http1DecoderHead
import Http1DecoderBody

/-! # The head of a message, fed in segments cut anywhere

`decoder.rs` reads a head where it lies while it may still lie inside the
segment, and copies it into its buffer once it does not (`Decoder::scan`).
What it needs of the lines scanner (`Scanner::scan`, lines.rs) is `ScanSpec`:
a scanner that looked at octets and settled nothing, resumed on octets that
extend them, answers `More` until `ref` of `Http1BridgeLinesFacts` settles
them, and then gives `ref`'s verdict and lines. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ServerOkFacts Http1Spec.Ref.HeadFacts Http1Spec.Ref.ServerFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

/-- What the head decoder needs of `Scanner::scan` with the bounds `bd`, read as
`B`: an invariant `Inv q st rows` of a scanner that looked at the octets `q`
and settled nothing yet, which a new scanner has; and a scan, resumed on
octets that extend `q`, that answers `More` while `ref B` settles nothing and
otherwise gives `ref B`'s verdict and lines, having read up to where it
settled. -/
structure ScanSpec (LINES : Usize) (B : LB) (bd : http1.lines.Bounds) where
  Inv : Bytes → http1.lines.Scanner → Std.Array http1.lines.Row LINES → Prop
  /-- What else holds of a scan that settled the octets, with the scanner and
  rows it left (a trailer section's reader needs where the scanner stopped). -/
  Stop : Bytes → Bytes → http1.lines.Found → http1.lines.Scanner →
    Std.Array http1.lines.Row LINES → Prop
  fresh : ∀ st rows, http1.lines.Scanner.new B.startLine = ok st → Inv [] st rows
  scan : ∀ q st rows (bytes : Slice U8), Inv q st rows → q <+: sb bytes →
    ∃ found st' rows', http1.lines.Scanner.scan st bytes rows bd = ok (found, st', rows') ∧
      ((ref B (sb bytes)).out = .more → found = .More ∧ Inv (sb bytes) st' rows') ∧
      ((ref B (sb bytes)).out ≠ .more → outOf found = (ref B (sb bytes)).out ∧
        HeadScanned B (sb bytes) st' (Array.to_slice rows') ∧
        (∀ m, (outOf found = .done m ∨ outOf found = .doneOver m) → st'.at.val = m) ∧
        Stop q (sb bytes) found st' rows')

/-! ## The reference on prefixes -/

theorem verdictAt_ne_more (B : LB) (s : Bytes) : verdictAt B s ≠ some .more := by
  unfold verdictAt
  split
  · split
    · unfold bareVerdict
      split_ifs <;> simp
      split <;> simp
    · simp
  · split
    · unfold closeVerdict
      split_ifs <;> simp [Option.map_eq_some_iff] <;> split <;> simp
    · unfold openVerdict
      split_ifs <;> simp [Option.map_eq_some_iff]

theorem verdictAt_done_len (B : LB) (s : Bytes) (n : Nat)
    (h : verdictAt B s = some (.done n) ∨ verdictAt B s = some (.doneOver n)) : n = s.length := by
  unfold verdictAt at h
  split at h
  · split at h
    · unfold bareVerdict at h
      revert h
      split_ifs <;> simp
      split <;> simp
    · simp at h
  · split at h
    · unfold closeVerdict at h
      revert h
      split_ifs <;> simp [Option.map_eq_some_iff] <;> split <;> simp
      all_goals (intro h; omega)
    · unfold openVerdict at h
      revert h
      split_ifs <;> simp [Option.map_eq_some_iff]

theorem ref_more_noDec (B : LB) (w : Bytes) (h : (ref B w).out = .more) :
    NoDec B w w.length := by
  cases hf : first B w with
  | none => exact (first_none_iff B w).mp hf
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some hf] at h
    simp only at h
    obtain ⟨-, -, h3, -⟩ := (first_some_iff B w k v).mp hf
    rw [h] at h3
    exact absurd h3 (verdictAt_ne_more B _)

/-! ## `Decoder::scan` -/

theorem taken_eq (st : http1.lines.Scanner) : http1.lines.Scanner.taken st = ok st.at := rfl

theorem range_full (l : List U8) : Http1Bridge.range l 0 l.length = l := by
  simp [Http1Bridge.range]

theorem from_slice_val' {n : Usize} (a : Std.Array U8 n) (s : Slice U8) (h : s.val.length = a.val.length) :
    (Array.from_slice a s).val = s.val := by
  apply Array.from_slice_val
  rw [h]; exact a.property

theorem sb_eq {x y : Slice U8} (h : x.val = y.val) : sb x = sb y := by
  simp [Http1Bridge.sb, h]

theorem sb_length (x : Slice U8) : (sb x).length = x.val.length := by
  simp [Http1Bridge.sb, Http1ChunkLine.specBytes]

/-- `Decoder::scan` with nothing kept yet: the scanner reads the octets where
they are. While `ref B` settles nothing, they are copied into the buffer and
the scanner goes on there; otherwise the scan's verdict and lines stand. -/
theorem scan_in_place {HEAD LINES : Usize} {B : LB} {bd : http1.lines.Bounds}
    (S : ScanSpec LINES B bd) (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (hbuf : d.buffered = false) (hinv : S.Inv [] d.scanner d.rows)
    (hHEAD : ∀ w n, n ≤ w.length → NoDec B w n → n < HEAD.val) :
    ∃ found taken d', http1.decoder.Decoder.scan d rest bd = ok ((found, taken), d') ∧
      (taken.val ≤ rest.val.length ∨ taken = d'.scanner.at) ∧
      (∃ sc rows buffer filled buffered, d' =
        { d with scanner := sc, rows := rows, buffer := buffer, filled := filled,
                 buffered := buffered }) ∧
      ((ref B (sb rest)).out = .more → found = .More ∧ taken.val = rest.val.length ∧
        d'.buffered = true ∧ d'.filled.val = rest.val.length ∧
        d'.buffer.val.take rest.val.length = rest.val ∧ S.Inv (sb rest) d'.scanner d'.rows) ∧
      ((ref B (sb rest)).out ≠ .more → outOf found = (ref B (sb rest)).out ∧
        HeadScanned B (sb rest) d'.scanner (Array.to_slice d'.rows) ∧ d'.buffered = false ∧
        (∀ m, (outOf found = .done m ∨ outOf found = .doneOver m) → taken.val = m) ∧
        S.Stop [] (sb rest) found d'.scanner d'.rows) := by
  obtain ⟨found, st, rows, hscan, hmore, hset⟩ :=
    S.scan [] d.scanner d.rows rest hinv (List.nil_prefix)
  rw [Http1DecoderBody.scan_eq]
  simp only [hbuf, Bool.false_eq_true, ↓reduceIte, hscan, Std.bind_ok, uncurry_eq]
  by_cases hm : (ref B (sb rest)).out = .more
  · obtain ⟨rfl, hinv'⟩ := hmore hm
    have hlen : rest.val.length < HEAD.val := by
      have := hHEAD (sb rest) (sb rest).length (Nat.le_refl _) (ref_more_noDec B _ hm)
      rwa [sb_length] at this
    simp only [lift, Std.bind_ok, ↓reduceIte, Http1DecoderBody.usize_wsub_zero,
      Http1DecoderBody.usize_wadd_zero]
    have hlt : rest.len < HEAD := by
      rw [UScalar.lt_equiv, Slice.len_val]; exact hlen
    simp only [hlt, ↓reduceIte, Std.bind_ok, Array.to_slice_mut]
    obtain ⟨r1, hr1, hr1v⟩ := Http1Bridge.part_spec rest 0#usize rest.len
    rw [Slice.len_val] at hr1v
    simp only [show (0#usize : Usize).val = 0 from rfl] at hr1v
    rw [range_full] at hr1v
    have hbl : d.buffer.val.length = HEAD.val := d.buffer.property
    obtain ⟨s3, hs3, hs3v⟩ := Http1Bridge.keep_spec (Array.to_slice d.buffer) 0#usize r1
    have hbs : (Array.to_slice d.buffer).val = d.buffer.val := by simp [Array.to_slice]
    have hs3v' : s3.val = rest.val ++ d.buffer.val.drop rest.val.length := by
      rw [hs3v, Http1Bridge.overwrite, hr1v, hbs]
      simp only [show (0#usize : Usize).val = 0 from rfl]
      simp
      omega
    have hs3l : s3.val.length = d.buffer.val.length := by
      rw [hs3v']; simp; omega
    have ha1 := from_slice_val' d.buffer s3 hs3l
    obtain ⟨s5, hs5, hs5v⟩ := Http1Bridge.part_spec (Array.to_slice (Array.from_slice d.buffer s3))
      0#usize rest.len
    have hs5v' : s5.val = rest.val := by
      have h1 : (Array.to_slice (Array.from_slice d.buffer s3)).val = s3.val := by
        simp [Array.to_slice, ha1]
      rw [hs5v, h1, hs3v', Slice.len_val]
      simp [Http1Bridge.range]
    have hsb : sb s5 = sb rest := sb_eq hs5v'
    obtain ⟨found1, s6, a2, hscan2, hmore2, -⟩ :=
      S.scan (sb rest) st rows s5 hinv' (by rw [hsb])
    rw [hsb] at hmore2
    obtain ⟨rfl, hinv2⟩ := hmore2 hm
    simp only [hr1, hs3, hs5, hscan2, Std.bind_ok, uncurry_eq, taken_eq]
    refine ⟨_, _, _, rfl, .inl (by rw [Slice.len_val]), ⟨_, _, _, _, _, rfl⟩, fun _ => ⟨rfl, by rw [Slice.len_val], rfl,
      by rw [Slice.len_val], ?_, hinv2⟩, fun h => absurd hm h⟩
    show (Array.from_slice d.buffer s3).val.take rest.val.length = rest.val
    rw [ha1, hs3v']
    simp
  · obtain ⟨hout, hhs, hat, hstop⟩ := hset hm
    have hne : found ≠ .More := by
      rintro rfl
      exact hm (by rw [← hout]; rfl)
    refine ⟨found, st.at, { d with scanner := st, rows := rows }, ?_, .inr rfl, ⟨_, _, _, _, _, rfl⟩,
      fun h => absurd h hm, fun _ => ⟨hout, hhs, hbuf, hat, hstop⟩⟩
    cases found <;> first | exact absurd rfl hne | simp [taken_eq, hbuf]

theorem ref_take_ge (B : LB) (w : Bytes) (k m : Nat) (v : Out) (h : first B w = some (k, v))
    (hkm : k ≤ m) : ref B (w.take m) = ref B w ∧ settledAt B (w.take m) = settledAt B w := by
  obtain ⟨h1, h2, h3, h4⟩ := (first_some_iff B w k v).mp h
  have h' : first B (w.take m) = some (k, v) := by
    apply (first_some_iff B _ k v).mpr
    refine ⟨h1, by simp; omega, by rw [List.take_take, Nat.min_eq_left hkm]; exact h3, ?_⟩
    intro i hi1 hi2
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact h4 i hi1 hi2
  rw [ref_some h, ref_some h', List.take_take, Nat.min_eq_left hkm, settledAt_some h,
    settledAt_some h']
  exact ⟨rfl, rfl⟩

/-- Cut where the decoder's buffer runs out, octets the reference settles (or
settles nothing in) read the same: with no more than `HEAD` octets unsettled,
the first `HEAD` octets hold the octet that settles them, or all of them. -/
theorem ref_room (B : LB) (HEAD : Nat) (hHEAD : ∀ w n, n ≤ w.length → NoDec B w n → n < HEAD)
    (w : Bytes) (m : Nat) (hm : min w.length HEAD ≤ m) :
    ref B (w.take m) = ref B w ∧ settledAt B (w.take m) = settledAt B w := by
  cases hf : first B w with
  | none =>
    have := hHEAD w w.length (Nat.le_refl _) ((first_none_iff B w).mp hf)
    rw [List.take_of_length_le (by omega)]
    exact ⟨rfl, rfl⟩
  | some kv =>
    obtain ⟨k, v⟩ := kv
    obtain ⟨h1, h2, -, h4⟩ := (first_some_iff B w k v).mp hf
    have := hHEAD w (k - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega))
    exact ref_take_ge B w k m v hf (by omega)

theorem first_of_done (B : LB) (w : Bytes) (n : Nat)
    (h : (ref B w).out = .done n ∨ (ref B w).out = .doneOver n) :
    ∃ k v, first B w = some (k, v) := by
  cases hf : first B w with
  | none =>
    rw [ref_none hf] at h
    rcases endVerdict_cases B w with e | e <;> rw [e] at h <;> simp at h
  | some kv => exact ⟨kv.1, kv.2, rfl⟩

/-- Octets no prefix of which settles anything settle, when more follow, past
their end. -/
theorem settled_after (B : LB) (q P : Bytes) (hq : NoDec B q q.length) (hpre : q <+: P)
    {k : Nat} {v : Out} (h : first B P = some (k, v)) : q.length < k := by
  obtain ⟨h1, -, h3, -⟩ := (first_some_iff B P k v).mp h
  apply Nat.lt_of_not_le
  intro hk
  obtain ⟨t, rfl⟩ := hpre
  rw [List.take_append_of_le_length hk] at h3
  rw [hq k h1 hk] at h3
  cases h3

/-- `Decoder::scan` with the head's first octets `q` kept in the buffer: the
new octets are copied after them and the scanner goes on over all of them. -/
theorem scan_buffered {HEAD LINES : Usize} {B : LB} {bd : http1.lines.Bounds}
    (S : ScanSpec LINES B bd) (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (q : Bytes) (hbuf : d.buffered = true) (hfill : d.filled.val = q.length)
    (hq : Http1ChunkLine.specBytes (d.buffer.val.take q.length) = q)
    (hinv : S.Inv q d.scanner d.rows) (hqd : NoDec B q q.length)
    (hHEAD : ∀ w n, n ≤ w.length → NoDec B w n → n < HEAD.val) (hqH : q.length ≤ HEAD.val) :
    ∃ found taken d', http1.decoder.Decoder.scan d rest bd = ok ((found, taken), d') ∧
      taken.val ≤ rest.val.length ∧
      (∃ sc rows buffer filled, d' =
        { d with scanner := sc, rows := rows, buffer := buffer, filled := filled }) ∧
      ((ref B (q ++ sb rest)).out = .more → found = .More ∧ taken.val = rest.val.length ∧
        d'.filled.val = q.length + rest.val.length ∧
        Http1ChunkLine.specBytes (d'.buffer.val.take (q.length + rest.val.length)) =
          q ++ sb rest ∧
        S.Inv (q ++ sb rest) d'.scanner d'.rows) ∧
      ((ref B (q ++ sb rest)).out ≠ .more → outOf found = (ref B (q ++ sb rest)).out ∧
        (∃ bytes, http1.class.part (Array.to_slice d'.buffer) 0#usize d'.filled = ok bytes ∧
          outOf found = (ref B (sb bytes)).out ∧
          HeadScanned B (sb bytes) d'.scanner (Array.to_slice d'.rows)) ∧
        ((∃ n, found = .End n ∨ found = .EndOver n) →
          taken.val + q.length = settledAt B (q ++ sb rest) ∧
          d'.filled.val = settledAt B (q ++ sb rest) ∧
          Http1ChunkLine.specBytes (d'.buffer.val.take d'.filled.val) =
            (q ++ sb rest).take (settledAt B (q ++ sb rest)) ∧
          HeadScanned B ((q ++ sb rest).take (settledAt B (q ++ sb rest))) d'.scanner
            (Array.to_slice d'.rows)) ∧
        S.Stop q ((q ++ sb rest).take (q.length + min rest.val.length (HEAD.val - q.length)))
          found d'.scanner d'.rows ∧
        ((∀ n, found ≠ .End n ∧ found ≠ .EndOver n) →
          d'.filled.val = q.length + min rest.val.length (HEAD.val - q.length) ∧
          Http1ChunkLine.specBytes (d'.buffer.val.take d'.filled.val) =
            (q ++ sb rest).take (q.length + min rest.val.length (HEAD.val - q.length)))) := by
  have hbl : d.buffer.val.length = HEAD.val := d.buffer.property
  have hmax : HEAD.val ≤ Usize.max := by scalar_tac
  generalize hP : q ++ sb rest = P
  have hPl : P.length = q.length + rest.val.length := by rw [← hP, List.length_append, sb_length]
  -- the room left, and how many new octets fit
  have hroom : (core.num.Usize.wrapping_sub HEAD d.filled).val = HEAD.val - q.length := by
    rw [Http1Bridge.wsub_val _ _ (by omega), hfill]
  obtain ⟨count, hcount, hcv⟩ : ∃ count : Usize,
      (if rest.len < core.num.Usize.wrapping_sub HEAD d.filled then ok rest.len
        else ok (core.num.Usize.wrapping_sub HEAD d.filled)) = ok count ∧
      count.val = min rest.val.length (HEAD.val - q.length) := by
    have hrl : (Slice.len rest).val = rest.val.length := by simp
    by_cases hlt : rest.len < core.num.Usize.wrapping_sub HEAD d.filled
    · refine ⟨rest.len, by simp [hlt], ?_⟩
      rw [UScalar.lt_equiv, hrl, hroom] at hlt
      rw [hrl]; omega
    · refine ⟨core.num.Usize.wrapping_sub HEAD d.filled, by simp [hlt], ?_⟩
      rw [UScalar.lt_equiv, hrl, hroom] at hlt
      rw [hroom]; omega
  have hend : (core.num.Usize.wrapping_add d.filled count).val = q.length + count.val := by
    rw [Http1Bridge.wadd_val _ _ (by omega), hfill]
  obtain ⟨r1, hr1, hr1v⟩ := Http1Bridge.part_spec rest 0#usize count
  have hr1v' : r1.val = rest.val.take count.val := by
    rw [hr1v]; simp [Http1Bridge.range]; omega
  have hbs : (Array.to_slice d.buffer).val = d.buffer.val := by simp [Array.to_slice]
  obtain ⟨s2, hs2, hs2v⟩ := Http1Bridge.keep_spec (Array.to_slice d.buffer) d.filled r1
  have hs2v' : s2.val = d.buffer.val.take q.length ++ rest.val.take count.val ++
      d.buffer.val.drop (q.length + count.val) := by
    rw [hs2v, Http1Bridge.overwrite, hr1v', hbs, hfill]
    have : (rest.val.take count.val).length = count.val := by simp; omega
    rw [this]
    simp only [show q.length + count.val ≤ d.buffer.val.length by omega, ↓reduceIte]
  have hs2l : s2.val.length = d.buffer.val.length := by
    rw [hs2v']; simp; omega
  have ha := from_slice_val' d.buffer s2 hs2l
  obtain ⟨s4, hs4, hs4v⟩ := Http1Bridge.part_spec (Array.to_slice (Array.from_slice d.buffer s2))
    0#usize (core.num.Usize.wrapping_add d.filled count)
  have hs4v' : s4.val = d.buffer.val.take q.length ++ rest.val.take count.val := by
    have h1 : (Array.to_slice (Array.from_slice d.buffer s2)).val = s2.val := by
      simp [Array.to_slice, ha]
    have hl : (d.buffer.val.take q.length ++ rest.val.take count.val).length =
        q.length + count.val := by simp; omega
    have e : s2.val = (d.buffer.val.take q.length ++ rest.val.take count.val) ++
        d.buffer.val.drop (q.length + count.val) := by rw [hs2v', List.append_assoc]
    have hc : 0 ≤ q.length + count.val ∧ q.length + count.val ≤ s2.val.length :=
      ⟨Nat.zero_le _, by rw [hs2l]; omega⟩
    rw [hs4v, h1, hend]
    unfold Http1Bridge.range
    simp only [show (0#usize : Usize).val = 0 from rfl, hc, and_self, ↓reduceIte, List.drop_zero]
    rw [e, List.take_left' hl]
  have hsb4 : sb s4 = P.take (q.length + count.val) := by
    rw [← hP]
    simp only [Http1Bridge.sb, hs4v', Http1ChunkLine.specBytes, List.map_append] at hq ⊢
    rw [hq, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.map_take]
  have hm : min P.length HEAD.val ≤ q.length + count.val := by omega
  obtain ⟨hrefm, hsetm⟩ := ref_room B HEAD.val hHEAD P (q.length + count.val) hm
  have hpre : q <+: sb s4 := by
    rw [hsb4, ← hP, List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
    exact List.prefix_append _ _
  obtain ⟨found, s5, a1, hscan, hmore, hset⟩ := S.scan q d.scanner d.rows s4 hinv hpre
  rw [hsb4, hrefm] at hmore
  rw [Http1DecoderBody.scan_eq]
  simp only [hbuf, ↓reduceIte, lift, Std.bind_ok, hcount, Array.to_slice_mut, hr1, hs2, hs4,
    hscan, uncurry_eq, taken_eq]
  by_cases hmo : (ref B P).out = .more
  · obtain ⟨rfl, hinv'⟩ := hmore hmo
    have hPH := hHEAD P P.length (Nat.le_refl _) (ref_more_noDec B P hmo)
    have hcr : count.val = rest.val.length := by omega
    have hfull : P.take (q.length + count.val) = P := List.take_of_length_le (by omega)
    rw [hfull] at hinv'
    refine ⟨_, _, _, rfl, hcr.le, ⟨_, _, _, _, rfl⟩, fun _ => ⟨rfl, hcr, by rw [hend, hcr], ?_, hinv'⟩,
      fun h => absurd hmo h⟩
    show Http1ChunkLine.specBytes ((Array.from_slice d.buffer s2).val.take
      (q.length + rest.val.length)) = P
    have hl : (d.buffer.val.take q.length ++ rest.val.take count.val).length =
        q.length + count.val := by simp; omega
    rw [ha, hs2v', ← hcr, List.take_left' hl,
      List.take_of_length_le (by omega : rest.val.length ≤ count.val), ← hP]
    simp only [Http1ChunkLine.specBytes, List.map_append] at hq ⊢
    rw [hq]
  · obtain ⟨hout, hhs, hat', hstop⟩ := hset (by rw [hsb4, hrefm]; exact hmo)
    have hout0 := hout
    rw [hsb4, hrefm] at hout
    have hP' : q.length + count.val = q.length + min rest.val.length (HEAD.val - q.length) := by
      rw [hcv]
    rw [hsb4, hP'] at hstop
    have hbuf' : Http1ChunkLine.specBytes ((Array.from_slice d.buffer s2).val.take
        (q.length + count.val)) = P.take (q.length + count.val) := by
      have hl : (d.buffer.val.take q.length ++ rest.val.take count.val).length =
          q.length + count.val := by simp; omega
      rw [ha, hs2v', List.take_left' hl, ← hsb4]
      simp only [Http1Bridge.sb, hs4v', Http1ChunkLine.specBytes]
    have hne : found ≠ .More := fun h => by subst h; exact hmo (by rw [← hout]; rfl)
    have hdone : ∀ n, (found = .End n ∨ found = .EndOver n) →
        (core.num.Usize.wrapping_sub s5.at d.filled).val + q.length = settledAt B P ∧
        s5.at.val = settledAt B P ∧
        Http1ChunkLine.specBytes ((Array.from_slice d.buffer s2).val.take s5.at.val) =
          P.take (settledAt B P) ∧
        HeadScanned B (P.take (settledAt B P)) s5 (Array.to_slice a1) := by
      intro n hn
      have hr : (ref B P).out = .done n.val ∨ (ref B P).out = .doneOver n.val := by
        rcases hn with rfl | rfl
        · exact Or.inl hout.symm
        · exact Or.inr hout.symm
      obtain ⟨k, v, hf⟩ := first_of_done B P n.val hr
      have hk := settled_after B q P hqd (by rw [← hP]; exact List.prefix_append _ _) hf
      have hkset : settledAt B P = k := settledAt_some hf
      have hnk : n.val = k := by
        obtain ⟨h1, h2, h3, -⟩ := (first_some_iff B P k v).mp hf
        rw [ref_some hf] at hr
        simp only at hr
        rcases hr with e | e <;> rw [e] at h3
        · have := verdictAt_done_len B _ _ (Or.inl h3); simp at this; omega
        · have := verdictAt_done_len B _ _ (Or.inr h3); simp at this; omega
      have hat : s5.at.val = settledAt B P := by
        rw [hkset, ← hnk]
        exact hat' n.val (by rcases hn with rfl | rfl <;> simp [outOf])
      have hkm : k ≤ q.length + count.val := by
        obtain ⟨h1, h2, -, h4⟩ := (first_some_iff B P k v).mp hf
        have := hHEAD P (k - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega))
        omega
      obtain ⟨hreft, -⟩ := ref_take_ge B P k k v hf (Nat.le_refl _)
      refine ⟨?_, hat, ?_, ?_⟩
      · rw [Http1Bridge.wsub_val _ _ (by omega), hfill]; omega
      · have hl : (d.buffer.val.take q.length ++ rest.val.take count.val).length =
            q.length + count.val := by simp; omega
        rw [hat, hkset, ha, hs2v', List.take_append_of_le_length (by omega)]
        have h4 := congrArg (List.take k) hsb4
        rw [List.take_take, Nat.min_eq_left hkm] at h4
        rw [← h4]
        simp only [Http1Bridge.sb, hs4v', Http1ChunkLine.specBytes, List.map_take]
      · show RowsOf (ref B (P.take (settledAt B P))) s5 (Array.to_slice a1)
        rw [hkset, hreft, ← hrefm, ← hsb4]
        exact hhs
    -- the octets of a head read to its end, kept in the buffer
    have hwhole : ∀ n, (found = .End n ∨ found = .EndOver n) →
        ∃ bytes, http1.class.part (Array.to_slice (Array.from_slice d.buffer s2)) 0#usize s5.at =
          ok bytes ∧ outOf found = (ref B (sb bytes)).out ∧
          HeadScanned B (sb bytes) s5 (Array.to_slice a1) := by
      intro n hn
      obtain ⟨-, hat, hsp, hsc⟩ := hdone n hn
      obtain ⟨b, hb, hbv⟩ := Http1Bridge.part_spec (Array.to_slice (Array.from_slice d.buffer s2))
        0#usize s5.at
      have h1 : (Array.to_slice (Array.from_slice d.buffer s2)).val = s2.val := by
        simp [Array.to_slice, ha]
      have hle : s5.at.val ≤ s2.val.length := by
        rw [hs2l, hbl, hat]
        have hr : (ref B P).out = .done n.val ∨ (ref B P).out = .doneOver n.val := by
          rcases hn with rfl | rfl
          · exact Or.inl hout.symm
          · exact Or.inr hout.symm
        obtain ⟨k, v, hf⟩ := first_of_done B P n.val hr
        rw [settledAt_some hf]
        obtain ⟨h1, h2, -, h4⟩ := (first_some_iff B P k v).mp hf
        have := hHEAD P (k - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega))
        omega
      have hsbb : sb b = P.take (settledAt B P) := by
        rw [← hsp]
        simp only [Http1Bridge.sb, hbv, h1, Http1Bridge.range,
          show (0#usize : Usize).val = 0 from rfl, Nat.zero_le, hle, and_self, ↓reduceIte,
          List.drop_zero, ha]
      refine ⟨b, hb, ?_, by rw [hsbb]; exact hsc⟩
      rw [hsbb, hout]
      have hr : (ref B P).out = .done n.val ∨ (ref B P).out = .doneOver n.val := by
        rcases hn with rfl | rfl
        · exact Or.inl hout.symm
        · exact Or.inr hout.symm
      obtain ⟨k, v, hf⟩ := first_of_done B P n.val hr
      rw [settledAt_some hf, (ref_take_ge B P k k v hf (Nat.le_refl _)).1]
    have within (n : Usize) (hn : found = .End n ∨ found = .EndOver n) :
        (core.num.Usize.wrapping_sub s5.at d.filled).val ≤ rest.val.length := by
      have eq := (hdone n hn).1
      have limit := Http1Rfc.Lines.srv_settledAt_le B P
      omega
    cases found with
    | More => exact absurd rfl hne
    | End n =>
      exact ⟨_, _, _, rfl, within n (Or.inl rfl), ⟨_, _, _, _, rfl⟩, fun h => absurd h hmo,
        fun _ => ⟨hout, hwhole n (Or.inl rfl), fun _ => hdone n (Or.inl rfl), hstop,
          fun h => absurd rfl (h n).1⟩⟩
    | EndOver n =>
      exact ⟨_, _, _, rfl, within n (Or.inr rfl), ⟨_, _, _, _, rfl⟩, fun h => absurd h hmo,
        fun _ => ⟨hout, hwhole n (Or.inr rfl), fun _ => hdone n (Or.inr rfl), hstop,
          fun h => absurd rfl (h n).2⟩⟩
    | _ =>
      by_cases hc : core.num.Usize.wrapping_sub s5.at d.filled < count <;>
        simp only [hc, ↓reduceIte] <;>
        exact ⟨_, _, _, rfl, (by scalar_tac), ⟨_, _, _, _, rfl⟩, fun h => absurd h hmo,
          fun _ => ⟨hout, ⟨s4, hs4, hout0, hhs⟩,
            (fun ⟨n, h⟩ => by rcases h with h | h <;> cases h), hstop,
            fun _ => ⟨by rw [hend, hcv], by rw [hend, hbuf', hP']⟩⟩⟩

/-! ## A head the server accepts, and more octets after it -/

theorem serverAccepts_append {lim : Limits} {ch : Choices} (hS : StrictServer ch) {p start : Bytes}
    {fls : List Bytes} {ah : Bytes} {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (X : Bytes) (h : ServerAccepts lim ch p start fls ah rl fs kind) :
    ServerAccepts lim ch (p ++ X) start fls (ah ++ X) rl fs kind := by
  have hc := h.1
  have hc' := headOf_complete_append ch true p X start fls ah hc
  have e := headerTooLargeB_complete lim ch p start fls ah hc X
  apply (headVerdict_accepts_iff hS hc' rl fs kind).mp
  rw [e]
  exact (headVerdict_accepts_iff hS hc rl fs kind).mpr h

theorem serverAccepts_of_append {lim : Limits} {ch : Choices} (hS : StrictServer ch)
    {p start : Bytes} {fls : List Bytes} {ah : Bytes} {rl : RequestLine} {fs : List Field}
    {kind : BodyKind} (X : Bytes) (hc : headOf ch true p = .complete start fls ah)
    (h : ServerAccepts lim ch (p ++ X) start fls (ah ++ X) rl fs kind) :
    ServerAccepts lim ch p start fls ah rl fs kind := by
  have hc' := headOf_complete_append ch true p X start fls ah hc
  have e := headerTooLargeB_complete lim ch p start fls ah hc X
  apply (headVerdict_accepts_iff hS hc rl fs kind).mp
  rw [← e]
  exact (headVerdict_accepts_iff hS hc' rl fs kind).mpr h

/-- A head the strict server accepts is one the reference of the lines ends,
within the limits, where it ends. -/
theorem accepts_done {lim : Limits} {ch : Choices} (hS : StrictServer ch) {P start : Bytes}
    {fls : List Bytes} {ah : Bytes} {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (h : ServerAccepts lim ch P start fls ah rl fs kind) :
    (ref (srvLB lim) P).out = .done (P.length - ah.length) := by
  obtain ⟨hc, hP, hopt⟩ := h
  have hpass := hP trustedContext (trusted_not_misdirected rl fs)
  have hsa := headSplitAny_of_complete hS hc
  have hd := hpass.decode
  have hw := words_of_decode hS hd
  have hne := start_ne_nil hS hw
  have hlarge : headerTooLargeB lim ch P = false := hpass.large
  -- `P` is its settled prefix and the rest
  have hsplit : ∀ ext, P.take (settledAt (srvLB lim) P) ++ ext = P →
      HeadSplit ch true (P.take (settledAt (srvLB lim) P) ++ ext) start fls ah := by
    intro ext he
    rw [he]
    exact ⟨hsa, hne⟩
  have hPd : P.take (settledAt (srvLB lim) P) ++ P.drop (settledAt (srvLB lim) P) = P :=
    List.take_append_drop _ _
  rcases srv_complete lim ch hS P start fls ah hsa with h1 | h1 | ⟨h1, h2⟩ | ⟨f, h1⟩
  · exact h1
  · exfalso
    obtain ⟨-, hset, -, -, -, -, hov⟩ := srv_done lim ch hS P _ (Or.inr h1)
    have hT := hov.mp h1
    have hb := (headerTooLargeB_iff lim ch hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl _).mpr hT
    have := headerTooLargeB_append lim ch _ (P.drop (P.length - ah.length)) hb
    rw [List.take_append_drop] at this
    rw [this] at hlarge
    cases hlarge
  · exfalso
    have hb := (headerTooLargeB_iff lim ch hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl _).mpr h2
    have := headerTooLargeB_append lim ch _ (P.drop (P.length - ah.length - 1)) hb
    rw [List.take_append_drop] at this
    rw [this] at hlarge
    cases hlarge
  · exfalso
    cases f with
    | target =>
      have := (srv_target lim ch hS P h1).2 _ start fls ah _ _ _ (hsplit _ hPd) hw
      have ht := hpass.target
      rw [show targetLongB lim.maxTarget start = true from
        (targetLongB_iff _ _).mpr ⟨_, _, _, (recvWords_iff ch hS _ _ _ _).mp hw, this⟩] at ht
      cases ht
    | method =>
      have := (srv_method lim ch hS P h1).1.2 _ start fls ah _ _ _ (hsplit _ hPd) hw
      apply (hopt trustedContext .open).1
      rw [method_complete hS hc]
      exact (methodLongB_iff _ _).mpr ⟨_, _, _, (recvWords_iff ch hS _ _ _ _).mp hw, this⟩
    | bad =>
      exact srv_bad_words lim ch hS P h1 _ start fls ah _ _ _ (by rw [hPd]; exact hsa) hw

end Http1Rfc
