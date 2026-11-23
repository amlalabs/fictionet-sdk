import Http1DecoderHeadStep

/-! # Every call of the server's decoder in a head returns

`step_head` says what a call of `Decoder::step` in a request head answers when
it returns. This file shows that it returns: on every segment, whatever the
head's octets so far (`step_head_total`). The scanner's rows name lines of
the octets it read, within the limits (`rows_within`), so every field line
reads (`field_section_total`) and `request_head` returns on every extent the
scanner can end with (`request_head_total`), and so does `request_done`
(`request_done_total`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ServerOkFacts Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

/-- Lines at least two octets apart, from `m` on and none past `N`: at most
`(N + 2 - m) / 2` of them. -/
theorem pairwise_len : ∀ (l : List (Nat × Bytes)) (m N : Nat),
    l.Pairwise (fun a b => a.1 + a.2.length + 2 ≤ b.1) → (∀ a ∈ l, m ≤ a.1 ∧ a.1 ≤ N) →
    l.length * 2 ≤ N + 2 - m
  | [], _, _, _, _ => by simp
  | a :: t, m, N, hp, hb => by
    rw [List.pairwise_cons] at hp
    have ha := hb a (List.mem_cons_self ..)
    have ih := pairwise_len t (a.1 + 2) N hp.2 (fun b hb' =>
      ⟨by have := hp.1 b hb'; omega, (hb b (List.mem_cons_of_mem _ hb')).2⟩)
    simp only [List.length_cons]
    omega

/-- The lines the reference keeps lie in the octets, within the head's
limits. -/
theorem fields_within (lim : Limits) (w : Bytes) :
    ∀ a ∈ (ref (srvLB lim) w).fields, a.1 + a.2.length ≤ w.length ∧
      a.1 + a.2.length ≤ lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 := by
  intro a ha
  obtain ⟨-, hW2, -⟩ := srv_lines (srvLB lim) w
  refine ⟨(hW2 a.1 a.2 ha).1, ?_⟩
  cases hf : first (srvLB lim) w with
  | none =>
    have := unsettled_le lim w w.length (Nat.le_refl _) ((first_none_iff _ w).mp hf)
    have := (hW2 a.1 a.2 ha).1
    omega
  | some kv =>
    obtain ⟨k, v⟩ := kv
    have ht := ref_take (srvLB lim) w k v hf
    obtain ⟨-, hT2, -⟩ := srv_lines (srvLB lim) (w.take k)
    rw [ht] at hT2
    have h1 := (hT2 a.1 a.2 ha).1
    have h2 := settled_le lim w
    rw [settledAt_some hf] at h2
    simp only [List.length_take] at h1
    omega

/-- The scanner's rows, as `HeadScanned` has them: no more than the table
holds, fewer than `2 ^ 32`, each a range of the octets. -/
theorem rows_within (lim : Limits) (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (hscan : HeadScanned (srvLB lim) (sb bytes) lines rows)
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296) :
    lines.count.val ≤ rows.val.length ∧ lines.count.val < 2 ^ 32 ∧
      ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
        row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length := by
  have hcount := hscan.count
  have hw := fields_within lim (sb bytes)
  obtain ⟨-, -, -, -, -, hpw⟩ := srv_lines (srvLB lim) (sb bytes)
  have hlen := pairwise_len _ 0 (lim.maxMethod + lim.maxTarget + lim.maxHeader + 15) hpw
    (fun a ha => ⟨Nat.zero_le _, by have := (hw a ha).2; omega⟩)
  refine ⟨?_, by rw [hcount]; omega, fun k hk => ?_⟩
  · rw [hcount]
    by_cases e : (ref (srvLB lim) (sb bytes)).fields.length = 0
    · omega
    · obtain ⟨hi, -⟩ := hscan.rows ((ref (srvLB lim) (sb bytes)).fields.length - 1) (by omega)
      omega
  · rw [hcount] at hk
    obtain ⟨hi, hR⟩ := hscan.rows k hk
    obtain ⟨r1, r2, -⟩ := hR
    have hm := hw _ (List.getElem_mem hk)
    obtain ⟨e1, e2⟩ := rowM_start (ref (srvLB lim) (sb bytes)).fields[k].1
      (ref (srvLB lim) (sb bytes)).fields[k].2 (by omega)
    have hbl : (sb bytes).length = bytes.val.length := sb_length bytes
    refine ⟨rows.val[k], List.getElem?_eq_getElem hi, ?_, ?_⟩
    · rw [r1, r2, e1, e2]; omega
    · rw [r2, e2]; omega

/-- `field_section` returns on rows that are ranges of the section. -/
theorem field_section_total (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hb : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length) :
    ∃ r, http1.head.field_section sec rows count = ok r := by
  have hex : ∀ k, ∃ p : http1.field.Shape × http1.lines.Row, k < count.val →
      http1.field.field_line sec (rows.val[k]?.getD http1.lines.Row.EMPTY) = ok p := by
    intro k
    by_cases hk : k < count.val
    · obtain ⟨row, hr, h1, h2⟩ := hb k hk
      obtain ⟨row', hfl, -⟩ := Http1Bridge.Field.field_line_spec sec row h1 h2
      exact ⟨_, fun _ => by rw [hr]; exact hfl⟩
    · exact ⟨(.Bad, http1.lines.Row.EMPTY), fun h => absurd h hk⟩
  choose p hp using hex
  obtain ⟨out, rows', h, -⟩ := Http1Bridge.Head.field_section_spec sec rows count
    (fun k => (p k).1) (fun k => (p k).2) hlen hsmall (fun k hk => hp k hk)
  exact ⟨_, h⟩

theorem settled_total (line : http1.start.RequestLine) («section» : http1.head.Section)
    (limits : http1.head.Limits) (started whole : Bool) :
    ∃ r, http1.head.settled line «section» limits started whole = ok r := by
  unfold http1.head.settled
  simp only [lift, Std.bind_ok]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

/-- `request_head` returns on a head the scanner could not split
(`Unsplittable`, `UnsplittableOver`) and on one over the limits (`Over`), when
the rows are ranges of the octets. -/
theorem request_head_total (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead)
    (hext : extent = .Unsplittable ∨ extent = .UnsplittableOver ∨ extent = .Over)
    (hlen : lines.count.val ≤ rows.val.length) (hsmall : lines.count.val < 2 ^ 32)
    (hb : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length) :
    ∃ r, http1.head.request_head bytes lines rows config extent read = ok r := by
  obtain ⟨first, hfirst, -⟩ := Http1Bridge.part_spec bytes (UScalar.cast .Usize lines.start.start)
    (UScalar.cast .Usize lines.start.end)
  obtain ⟨line, hline, -⟩ := Http1Bridge.request_line_spec first
    (decide ¬ lines.start.bare_cr = true)
  have hread : ∃ read1, (if lines.started then http1.head.request_words
      http1.head.RequestHead.EMPTY line (UScalar.cast .Usize lines.start.start)
      else ok http1.head.RequestHead.EMPTY) = ok read1 := by
    split
    · obtain ⟨r, hr, -⟩ := Http1Bridge.Head.request_words_spec http1.head.RequestHead.EMPTY line
        (UScalar.cast .Usize lines.start.start)
      exact ⟨r, hr⟩
    · exact ⟨_, rfl⟩
  obtain ⟨read1, hr1⟩ := hread
  obtain ⟨sec, hsec⟩ := field_section_total bytes rows lines.count hlen hsmall hb
  unfold http1.head.request_head
  simp only [http1.lines.Scanner.impl.started, lift, Std.bind_ok, hfirst, hline, hr1]
  rcases hext with rfl | rfl | rfl
  · simp only [Std.bind_ok, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [Std.bind_ok, ↓reduceIte, Bool.false_eq_true]
    exact ⟨_, rfl⟩
  · simp only [Std.bind_ok, hsec, uncurry_eq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨o, ho⟩ := settled_total line sec.1 config.limits
      (lines.started && (lines.start.end != lines.start.start)) false
    rw [ho]
    simp only [Std.bind_ok]
    cases o <;> exact ⟨_, rfl⟩

/-- After `request_head` returned, `request_done` returns. -/
theorem request_done_of_head {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (rest bytes : Slice U8) (found : http1.lines.Found) (out : http1.decoder.Step)
    (extent : http1.head.Extent)
    (hext : extent = match found with
      | .More => .Cut | .End _ => .Whole | .EndOver _ => .WholeOver | .BareLf => .Unsplittable
      | .Start _ => .Cut | .TooLarge => .Over | .BareLfOver => .UnsplittableOver)
    (hns : ∀ f, found ≠ .Start f)
    (hbytes : (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
      else ok rest) = ok bytes)
    (hrh : ∃ r, http1.head.request_head bytes d.scanner (Array.to_slice d.rows) d.config extent
      d.request = ok r) :
    ∃ d1 o1, http1.decoder.Decoder.request_done d rest found out = ok (d1, o1) := by
  obtain ⟨⟨v, rows', read'⟩, hr⟩ := hrh
  unfold http1.decoder.Decoder.request_done
  cases found with
  | Start f => exact absurd rfl (hns f)
  | _ =>
    simp only at hext
    subst hext
    simp only [Std.bind_ok, Array.to_slice_mut, lift, uncurry_eq]
    rw [hbytes, Std.bind_ok, hr, Std.bind_ok]
    cases v with
    | Head =>
      obtain ⟨d1, o1, h, -⟩ := enter_intro _ _ _ (fun _ _ => True)
        (fun _ _ _ _ _ _ _ _ _ _ => trivial)
      exact ⟨d1, o1, by rw [Http1DecoderBody.bind_eq_ok]; exact ⟨_, rfl, h⟩⟩
    | Rejected e => exact ⟨_, _, by rw [Http1DecoderBody.bind_eq_ok]; exact ⟨_, rfl, rfl⟩⟩
    | Unfinished => exact ⟨_, _, by rw [Http1DecoderBody.bind_eq_ok]; exact ⟨_, rfl, rfl⟩⟩

/-- `request_done` returns on whatever the scanner found that settles the head,
over the octets it read (`HeadScanned`). -/
theorem request_done_total {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true) (d : http1.decoder.Decoder HEAD LINES)
    (rest bytes : Slice U8) (found : http1.lines.Found) (out : http1.decoder.Step)
    (hne : found ≠ .More)
    (hbytes : (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
      else ok rest) = ok bytes)
    (hout : outOf found = (ref (srvLB lim) (sb bytes)).out)
    (hscan : HeadScanned (srvLB lim) (sb bytes) d.scanner (Array.to_slice d.rows))
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hT : d.config.limits.max_target.val = lim.maxTarget)
    (hM : d.config.limits.max_method.val = lim.maxMethod)
    (hmc : d.config.max_content.val = ch.maxContent) :
    ∃ d1 o1, http1.decoder.Decoder.request_done d rest found out = ok (d1, o1) := by
  obtain ⟨hlen, hsmall, hb⟩ := rows_within lim bytes d.scanner (Array.to_slice d.rows) hscan hfit32
  have hrows : (Array.to_slice d.rows).val = d.rows.val := by simp [Array.to_slice]
  cases found with
  | More => exact absurd rfl hne
  | End nn =>
    obtain ⟨d1, o1, h, -⟩ := request_done_accepts lim ch hS hinv hka d rest bytes out nn.val false nn
      hbytes (by rw [← hout]; rfl) hscan hfit32 hT hM hmc
    exact ⟨d1, o1, h⟩
  | EndOver nn =>
    obtain ⟨d1, o1, h, -⟩ := request_done_accepts lim ch hS hinv hka d rest bytes out nn.val true nn
      hbytes (by rw [← hout]; rfl) hscan hfit32 hT hM hmc
    exact ⟨d1, o1, h⟩
  | Start f =>
    unfold http1.decoder.Decoder.request_done
    cases f <;> simp [http1.decoder.Decoder.stop]
  | BareLf =>
    exact request_done_of_head d rest bytes _ out .Unsplittable rfl (fun _ h => by cases h) hbytes
      (request_head_total bytes d.scanner _ d.config _ d.request (Or.inl rfl) hlen hsmall hb)
  | BareLfOver =>
    exact request_done_of_head d rest bytes _ out .UnsplittableOver rfl (fun _ h => by cases h)
      hbytes (request_head_total bytes d.scanner _ d.config _ d.request (Or.inr (Or.inl rfl)) hlen
        hsmall hb)
  | TooLarge =>
    exact request_done_of_head d rest bytes _ out .Over rfl (fun _ h => by cases h) hbytes
      (request_head_total bytes d.scanner _ d.config _ d.request (Or.inr (Or.inr rfl)) hlen
        hsmall hb)

/-- In a head, a call is one move of `head`, which ends the call. -/
theorem step_of_head {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (hs : d.state = .Head) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.head d seg ⟨0#usize, none, none⟩ = ok (g, d1, o1)) :
    http1.decoder.Decoder.step d seg = ok (o1, d1) := by
  obtain ⟨rfl, -⟩ := Http1DecoderBody.head_ok _ _ _ rfl rfl h
  unfold http1.decoder.Decoder.step
  rw [http1.decoder.Decoder.step_loop.eq_1]
  simp only [↓reduceIte, http1.decoder.Decoder.advance, hs, h, Std.bind_ok]
  show http1.decoder.Decoder.step_loop d1 seg o1 false = ok (o1, d1)
  rw [http1.decoder.Decoder.step_loop.eq_1]
  simp

/-- What `head` does after `scan`: it returns when `request_done` does on a
settled head. -/
theorem head_after_scan {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (seg rest : Slice U8) (found : http1.lines.Found) (taken : Usize)
    (d1 : http1.decoder.Decoder HEAD LINES)
    (hrest : http1.class.tail seg 0#usize = ok rest) (hne : core.slice.Slice.is_empty rest = ok false)
    (hscan : http1.decoder.Decoder.scan d rest d.head_bounds = ok ((found, taken), d1))
    (hsrv : d1.server = true)
    (hdone : found ≠ .More → ∀ d2 : http1.decoder.Decoder HEAD LINES,
      d2 = (if d.buffered then d1 else { d1 with origin := 0#usize }) →
      ∃ d3 o3, http1.decoder.Decoder.request_done d2 rest found
        ⟨core.num.Usize.wrapping_add 0#usize taken, none, none⟩ = ok (d3, o3)) :
    ∃ r, http1.decoder.Decoder.head d seg ⟨0#usize, none, none⟩ = ok r := by
  unfold http1.decoder.Decoder.head
  simp only [hrest, Std.bind_ok, hne, Bool.false_eq_true, ↓reduceIte, hscan, uncurry_eq, lift]
  by_cases hm : found = .More
  · subst hm
    cases d.buffered <;> simp
  · obtain ⟨d3, o3, h3⟩ := hdone hm _ rfl
    cases hb : d.buffered
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
      cases found with
      | More => exact absurd rfl hm
      | _ =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hsrv] at h3 ⊢
        rw [h3, Std.bind_ok]
        exact ⟨_, rfl⟩
    · simp only [hb, ↓reduceIte] at h3 ⊢
      cases found with
      | More => exact absurd rfl hm
      | _ =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hsrv] at h3 ⊢
        rw [h3, Std.bind_ok]
        exact ⟨_, rfl⟩

/-- Every call of the server's decoder in a request head returns, on every
segment, whatever octets of the head came before (`HeadAt`). -/
theorem step_head_total {HEAD LINES : Usize} (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (srvLB lim) bd)
    (hHEAD : ∀ w n, n ≤ w.length → NoDec (srvLB lim) w n → n < HEAD.val)
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hHu : HEAD.val < Usize.max)
    (d : http1.decoder.Decoder HEAD LINES) (q : Bytes) (hd : HeadAt S d q)
    (hsrv : d.server = true)
    (hT : d.config.limits.max_target.val = lim.maxTarget)
    (hM : d.config.limits.max_method.val = lim.maxMethod)
    (hmc : d.config.max_content.val = ch.maxContent)
    (seg : Slice U8) (hseg : seg.val ≠ []) (hmaxlen : seg.val.length < Usize.max) :
    ∃ o d', http1.decoder.Decoder.step d seg = ok (o, d') := by
  obtain ⟨rest, hrest, hrv⟩ := Http1Bridge.tail_spec seg 0#usize
  have hrs : rest = seg := slice_eq (by rw [hrv]; rfl)
  subst hrs
  have hne : core.slice.Slice.is_empty rest = ok false := by
    simp [core.slice.Slice.is_empty]
    exact hseg
  suffices h : ∃ r, http1.decoder.Decoder.head d rest ⟨0#usize, none, none⟩ = ok r by
    obtain ⟨⟨g, d1, o1⟩, h⟩ := h
    exact ⟨o1, d1, step_of_head d rest hd.state h⟩
  rcases hd.store with ⟨hbuf, rfl, hsi⟩ | ⟨hbuf, hfill, hq, hsi, hqH⟩
  · obtain ⟨found, taken, d1, hscan, ⟨sc, rows, buffer, filled, buffered, rfl⟩, hmore, hset⟩ :=
      scan_in_place S d rest hbuf hsi hHEAD hmaxlen
    refine head_after_scan d rest rest found taken
      { d with scanner := sc, rows := rows, buffer := buffer, filled := filled, buffered := buffered }
      hrest hne (by rw [← hd.bounds] at hscan; exact hscan)
      hsrv (fun hm d2 hd2 => ?_)
    have hnm : (ref (srvLB lim) (sb rest)).out ≠ .more := fun h => hm (hmore h).1
    obtain ⟨hout, hhs, hb1, -⟩ := hset hnm
    simp only [hbuf, Bool.false_eq_true, ↓reduceIte] at hd2
    subst hd2
    exact request_done_total lim ch hS hinv hka _ rest rest found _ hm
      (by simp only at hb1 ⊢; simp [hb1]) hout hhs hfit32 hT hM hmc
  · obtain ⟨found, taken, d1, hscan, ⟨sc, rows, buffer, filled, rfl⟩, hmore, hset⟩ :=
      scan_buffered S d rest q hbuf hfill hq hsi hd.nodec hHEAD hqH hHu
    refine head_after_scan d rest rest found taken
      { d with scanner := sc, rows := rows, buffer := buffer, filled := filled }
      hrest hne (by rw [← hd.bounds] at hscan; exact hscan)
      hsrv (fun hm d2 hd2 => ?_)
    have hnm : (ref (srvLB lim) (q ++ sb rest)).out ≠ .more := fun h => hm (hmore h).1
    obtain ⟨-, ⟨bytes, hpart, hout, hsc⟩, -⟩ := hset hnm
    simp only [hbuf, ↓reduceIte] at hd2
    subst hd2
    exact request_done_total lim ch hS hinv hka _ rest bytes found _ hm
      (by simp only [↓reduceIte]; exact hpart) hout hsc hfit32 hT hM hmc

end Http1Rfc

#print axioms Http1Rfc.step_head_total
