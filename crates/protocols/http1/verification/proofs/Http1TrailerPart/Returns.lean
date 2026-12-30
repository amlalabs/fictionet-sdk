import Http1TrailerPart.BreakAt

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts Http1BridgeLinesModel Http1BridgeLines
open Http1Bridge (sb)
open Http1TrailerScanner

namespace Http1TrailerPart

set_option autoImplicit false

theorem over_returns (st : http1.lines.Scanner) (bytes : Slice U8)
    (bd : http1.lines.Bounds) : ∃ v, st.over_at bytes bd = ok v := by
  have len : ∃ i, st.length = ok i := by
    unfold http1.lines.Scanner.length
    cases st.phase <;> exact ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := len
  have line : ∃ b, st.line_over bd i (Http1Bridge.at16 bytes.val st.line.val) = ok b := by
    unfold http1.lines.Scanner.line_over
    simp only [lift, bind_ok]
    repeat' first | exact ⟨_, rfl⟩ | split
  obtain ⟨b, hb⟩ := line
  unfold http1.lines.Scanner.over_at
  simp only [lift, bind_ok, Http1Bridge.at_eq, hi, hb]
  repeat' first | exact ⟨_, rfl⟩ | split | simp only [bind_ok]

private theorem tail_returns (st : http1.lines.Scanner) : ∃ t, st.tail = ok t := by
  unfold http1.lines.Scanner.tail
  cases st.phase <;> simp only [bind_ok] <;> split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

private theorem field_scan (line : Slice U8) (i : Usize) :
    ∃ v, http1.class.scan http1.class.FieldByte.Insts.Fictionet_codecAsciiClass line i = ok v := by
  obtain ⟨v, eq, _⟩ := Http1Bridge.scan_spec http1.class.FieldByte.Insts.Fictionet_codecAsciiClass
    (fun b => Http1Bridge.fieldByte (Http1ChunkLine.specByte b)) Http1Bridge.FieldByte_has line i
  exact ⟨v, eq⟩

private theorem token_scan (line : Slice U8) :
    ∃ v, fictionet_codec.ascii.leading_short
      fictionet_codec.ascii.Token.Insts.Fictionet_codecAsciiClass line = ok v := by
  obtain ⟨v, eq, _⟩ := CodecInputProofs.leading_short_spec
    fictionet_codec.ascii.Token.Insts.Fictionet_codecAsciiClass
    (fun b => isTchar (Http1ChunkLine.specByte b)) Http1ChunkLine.token_spec line
  exact ⟨v, eq⟩

private theorem line_returns (bytes : Slice U8) (start e : Usize) (ended prev : Bool) :
    ∃ v, http1.decoder.line_ruled_out bytes start e ended prev = ok v := by
  obtain ⟨line, part, _⟩ := Http1Bridge.part_spec bytes 0#usize e
  obtain ⟨rest, tail, _⟩ := Http1Bridge.tail_spec line start
  obtain ⟨n, hname⟩ := token_scan rest
  obtain ⟨i, first⟩ := field_scan line start
  obtain ⟨j, after⟩ := field_scan line
    (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add start n) 1#usize)
  unfold http1.decoder.line_ruled_out
  simp only [part, tail, hname, first, after, Http1Bridge.at_eq, lift, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | split

private theorem ruled_loop (st : http1.lines.Scanner) (rows : Slice http1.lines.Row)
    (bytes : Slice U8) (first i : Usize) :
    ∃ r, http1.decoder.ruled_out_at_loop st rows bytes first i = ok r := by
  rw [http1.decoder.ruled_out_at_loop.eq_1]
  split
  · rename_i more
    have lt : i.val < st.count.val := by simpa using (Bool.and_eq_true _ _ |>.mp more).2
    have bound := usize_le st.count
    simp only [row_spec, bind_ok, lift]
    generalize (rows.val[i.val]?.getD http1.lines.Row.EMPTY) = line
    obtain ⟨_, read⟩ := line_returns bytes (UScalar.cast .Usize line.start)
      (UScalar.cast .Usize line.end) true (i != 0#usize)
    rw [read, bind_ok]
    exact ruled_loop st rows bytes _ _
  · exact ⟨_, rfl⟩
termination_by st.count.val - i.val
decreasing_by rw [wadd _ _ (by simp; omega)]; simp; omega

private theorem through_tail {α : Type} {st : http1.lines.Scanner} {f : http1.lines.Tail → Result α}
    (h : ∀ t, ∃ v, f t = ok v) : ∃ v, (Std.bind st.tail f) = ok v := by
  obtain ⟨t, eq⟩ := tail_returns st
  rw [eq, bind_ok]
  exact h t

theorem ruled_returns (st : http1.lines.Scanner) (rows : Slice http1.lines.Row)
    (bytes : Slice U8) : ∃ v, http1.decoder.ruled_out_at st rows bytes = ok v := by
  obtain ⟨r, eq⟩ := ruled_loop st rows bytes core.num.Usize.MAX 0#usize
  unfold http1.decoder.ruled_out_at
  rw [eq]
  rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp only [bind_ok, Std.uncurry_apply_pair]
  split
  · exact ⟨_, rfl⟩
  · apply through_tail
    intro t
    exact line_returns _ _ _ _ _

theorem flaw_returns {L : Usize} {server : Bool} {mt ml : Nat}
    (check : http1.decoder.TrailerCheck) (st : http1.lines.Scanner)
    (rows : Std.Array http1.lines.Row L) (s : MS)
    (hrel : Rel st rows s) (bytes : Slice U8) (h32 : s.pos < 4294967296)
    (hpos : s.pos ≤ bytes.val.length) (ls : List Bytes) (t : Bytes)
    (hsplit : split ((sb bytes).take s.pos) = some (ls, t))
    (hls : LsOk (trLB server mt ml) ls s) :
    ∃ f c, http1.decoder.trailer_flaw check st (Array.to_slice rows) bytes = ok (f, c) := by
  obtain ⟨_, lines⟩ := trailer_rows st rows s hrel bytes h32 hpos ls t hsplit hls
  have loop : ∃ r f, http1.decoder.trailer_flaw_loop check st (Array.to_slice rows) bytes false =
      ok (r, check.line, check.name_at, check.named, st.at, st.line, st.phase, st.dirty,
        st.bare, st.first_cr, st.empties, st.started, st.section, st.proper, st.words_at,
        st.spaces, st.first_sp, st.second_sp, st.start, st.count, f) := by
    by_cases le : check.rows.val ≤ st.count.val
    · obtain ⟨r, f, eq, _⟩ := flaw_loop st (Array.to_slice rows) bytes _ lines _ check le_rfl le
      exact ⟨r, f, eq⟩
    · rw [http1.decoder.trailer_flaw_loop.eq_1]
      have done : ¬ check.rows < st.count := by change ¬ check.rows.val < st.count.val; omega
      simp [done]
  obtain ⟨_, _, read⟩ := loop
  rw [trailer_flaw_eq, read]
  simp only [bind_ok, Std.uncurry_apply_pair]
  obtain ⟨tl, tail⟩ := tail_returns st
  rw [tail, bind_ok]
  obtain ⟨start, atStart, _⟩ := Http1Bridge.part_spec bytes tl.start tl.end
  obtain ⟨prev, atPrev, _⟩ := Http1Bridge.part_spec bytes check.name_at tl.end
  obtain ⟨_, first⟩ := token_scan start
  obtain ⟨_, more⟩ := token_scan prev
  repeat' first
    | exact ⟨_, _, rfl⟩
    | simp only [Http1Bridge.at_eq, lift, bind_ok, Std.uncurry_apply_pair,
        atStart, atPrev, first, more]
    | split

end Http1TrailerPart
