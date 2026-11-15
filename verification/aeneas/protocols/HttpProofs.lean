import HttpProtocols
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result
open http_protocols

namespace HttpProofs

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_sat_val (x y : Usize) :
    (core.num.Usize.saturating_add x y).val = min Usize.max (x.val + y.val) := by
  have hmax : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [UScalar.max]
  have hpos := Nat.two_pow_pos UScalarTy.Usize.numBits
  rw [← UScalar.max_USize_eq]
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

/-- RFC 9112 section 5: field content accepts HTAB, space, visible and high octets. -/
theorem field_octet (byte : U8) :
    http1.syntax.field_byte byte =
      ok (decide (byte.val = 9 ∨ (32 ≤ byte.val ∧ byte.val ≠ 127))) := by
  unfold http1.syntax.field_byte
  split_ifs <;> simp_all
  have he : byte = 127#u8 ↔ byte.val = 127 := by scalar_tac
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, he]

/-- RFC 7541 section 5.2: a literal ending inside its length or body is truncated. -/
theorem literal_truncated (s : hpack.LiteralParser)
    (h : s.state = .Length ∨ s.state = .Body) :
    hpack.LiteralParser.Insts.Fictionet_codecParseParseLiteralError.end s =
      ok (.Err .Cut, s) := by
  rcases h with h | h <;>
    simp [hpack.LiteralParser.Insts.Fictionet_codecParseParseLiteralError.end, h]

/-- RFC 7541 section 6: a block cannot end in an integer, name or value. -/
theorem representation_truncated (s : hpack.Representations)
    (h : s.state = .Index ∨ s.state = .Name ∨ s.state = .Value) :
    hpack.Representations.Insts.Fictionet_codecParseParseRepresentationError.end s =
      ok (.Err .Cut, s) := by
  rcases h with h | h | h <;>
    simp [hpack.Representations.Insts.Fictionet_codecParseParseRepresentationError.end,
      hpack.State.Insts.CoreCmpPartialEqState.eq, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, hpack.State.read_discriminant, h]

/-- RFC 9113 section 4.1: ending within the nine header octets is truncated. -/
theorem header_truncated (s : http2.HeaderParser)
    (hn : s.read ≠ 0#u8) (hg : s.given = false) :
    http2.HeaderParser.Insts.Fictionet_codecParseParseFrameHeaderError.end s =
      ok (.Err .Cut, s) := by
  simp [http2.HeaderParser.Insts.Fictionet_codecParseParseFrameHeaderError.end, hn, hg]

/-- RFC 9112 section 2.3: only the supported minor version digits are accepted. -/
theorem minor_version {cap : Usize} (s : http1.Message cap) (b : U8)
    (h : s.version_read = 7#usize) :
    http1.Message.version_byte s b = ok (
      if b = 48#u8 then (.Ok (), {s with version := .Http10, version_read := 8#usize})
      else if b = 49#u8 then (.Ok (), {s with version := .Http11, version_read := 8#usize})
      else (.Err .Version, s)) := by
  have hadd : core.num.Usize.saturating_add 7#usize 1#usize = 8#usize := by
    have hv := usize_sat_val 7#usize 1#usize
    scalar_tac
  simp only [http1.Message.version_byte, h]
  have hn : ¬(7#usize) < 7#usize := by decide
  simp only [hn, ↓reduceIte, lift, bind_ok, hadd]
  split <;> simp_all [UScalar.ofNatCore]

/-- RFC 9112 section 2.3: extra version octets are refused. -/
theorem version_too_long {cap : Usize} (s : http1.Message cap) (b : U8)
    (h : 8 ≤ s.version_read.val) :
    http1.Message.version_byte s b = ok (.Err .Version, s) := by
  have hn : ¬s.version_read < 7#usize := by scalar_tac
  have he : s.version_read ≠ 7#usize := by scalar_tac
  simp [http1.Message.version_byte, hn, he]

/-- RFC 9113 section 6.5.2 and RFC 8441 section 3: boolean settings use zero or one. -/
theorem setting_boolean (id : U16) (value : U32) (hi : id = 2#u16 ∨ id = 8#u16) :
    http2.valid_setting id value = ok (decide (value.val ≤ 1)) := by
  rcases hi with rfl | rfl <;>
    dsimp only [http2.valid_setting, UScalar.ofNatCore] <;>
    congr 1

/-- RFC 9113 section 6.5.2: the initial window is at most the signed 31 bit limit. -/
theorem setting_window (value : U32) :
    http2.valid_setting 4#u16 value = ok (decide (value.val < 2 ^ 31)) := by
  dsimp only [http2.valid_setting, UScalar.ofNatCore]
  change ok (decide (value.val ≤ http2.MAX_WINDOW.val)) = ok (decide (value.val < 2 ^ 31))
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hm : http2.MAX_WINDOW.val = 2147483647 := by simp [http2.MAX_WINDOW]
  rw [hm]
  omega

/-- RFC 9113 section 6.5.2: unknown settings pass validation. -/
theorem setting_unknown (id : U16) (value : U32)
    (h2 : id ≠ 2#u16) (h4 : id ≠ 4#u16) (h5 : id ≠ 5#u16) (h8 : id ≠ 8#u16) :
    http2.valid_setting id value = ok true := by
  unfold http2.valid_setting
  split <;> simp_all [UScalar.ofNatCore]

/-- RFC 7541 section 5.2: a prior Huffman code failure remains a failure at end. -/
theorem huffman_failed (s : huffman.Decode) (h : s.failed = true) :
    huffman.Decode.end s = ok (.Err .Code, s) := by
  simp [huffman.Decode.end, h]

/-- Ending a Huffman string with buffered bits or unread output is refused. -/
theorem huffman_undrained (s : huffman.Decode) (hf : s.failed = false)
    (h : s.bits ≠ 0#u8 ∨ s.out.isSome = true) :
    huffman.Decode.end s = ok (.Err .Padding, s) := by
  rcases h with h | h <;>
    simp [huffman.Decode.end, hf, h, core.option.Option.is_some]

private theorem sat_one (x : U8) :
    (core.num.U8.saturating_add x 1#u8).val = min 255 (x.val + 1) := by
  simp only [core.num.U8.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  have hm : UScalar.max .U8 = 255 := by simp [U8.max, U8.numBits]
  rw [hm]
  change min 255 (x.val + 1) % 256 = min 255 (x.val + 1)
  omega

private theorem ninth (x : U8) :
    core.num.U8.saturating_add x 1#u8 = UScalar.cast .U8 9#usize ↔ x = 8#u8 := by
  constructor
  · intro h
    have hv := congrArg UScalar.val h
    rw [sat_one] at hv
    scalar_tac
  · intro h
    rw [h]
    have hs := sat_one 8#u8
    scalar_tac

/-- RFC 9113 section 4.1: each byte advances the header position once, and
the ninth completes it. The transition has no loop and uses at most one shift. -/
theorem header_byte_progress (s : http2.HeaderParser) (b : U8) :
    http2.HeaderParser.byte s b ⦃ fun s1 =>
      s1.read = core.num.U8.saturating_add s.read 1#u8 ∧
      (s1.given = true ↔ s.given = true ∨ s.read = 8#u8) ⦄ := by
  unfold http2.HeaderParser.byte
  have hz : 0#u8 ≤ s.read := by scalar_tac
  simp only [hz, ↓reduceIte]
  split
  · step as ⟨v, _, _⟩
    simp only [lift, bind_ok]
    split <;> simp_all [http2.HEADER_LEN, ninth]
  · split
    · simp only [lift, bind_ok]
      split <;> simp_all [http2.HEADER_LEN, ninth]
    · simp only [lift, bind_ok]
      split <;> simp_all [http2.HEADER_LEN, ninth]
    · step as ⟨v, _, _⟩
      simp only [lift, bind_ok]
      split <;> simp_all [http2.HEADER_LEN, ninth]

/-- Every HTTP/2 header byte transition returns without a Rust panic. -/
theorem header_byte_total (s : http2.HeaderParser) (b : U8) :
    ∃ s1, http2.HeaderParser.byte s b = ok s1 := by
  obtain ⟨s1, h, _⟩ := ok_of_spec (header_byte_progress s b)
  exact ⟨s1, h⟩

/-- RFC 9113 section 4.1: the byte budget is one through nine, and every
header byte decreases it by exactly one, including the completing byte. -/
theorem header_work (s : http2.HeaderParser) (b : U8) (hr : s.read.val < 9) :
    ∃ s1, http2.HeaderParser.byte s b = ok s1 ∧
      1 ≤ 9 - s.read.val ∧ 9 - s.read.val ≤ 9 ∧
      9 - s1.read.val + 1 = 9 - s.read.val := by
  obtain ⟨s1, hb, hread, _⟩ := ok_of_spec (header_byte_progress s b)
  have hv : s1.read.val = s.read.val + 1 := by
    rw [hread, sat_one]
    omega
  exact ⟨s1, hb, by omega, by omega, by omega⟩

private theorem header_loop_total {I : Type} (src : fictionet_core.Source I U8)
    (hsrc : ∀ i, ∃ byte i1, src.next i = ok (byte, i1))
    (s : http2.HeaderParser) (i : I) (did : Bool)
    (hr : s.read.val < 9) (hg : s.given = false) :
    http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop src i
      s.header s.read s.given s.out did ⦃ fun _ => True ⦄ := by
  unfold http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop
  apply loop.spec_decr_nat
    (fun (_, _, n, _, _, _) => 9 - n.val)
    (fun (_, _, n, g, _, _) => n.val < 9 ∧ g = false) (fun _ => True)
  · rintro ⟨i, fh, n, g, out, did⟩ ⟨hn, hg⟩
    obtain ⟨byte, i1, hi⟩ := hsrc i
    unfold http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop.body
    dsimp only
    rw [hi]
    simp only [bind_ok]
    cases byte with
    | none => simp
    | some b =>
      apply WP.spec_bind (header_byte_progress ⟨fh, n, g, out⟩ b)
      rintro s1 ⟨hread, hgiven⟩
      split
      · simp
      · rename_i hg1
        have hv : s1.read.val = n.val + 1 := by
          rw [hread, sat_one]
          simp only
          omega
        have hg1 : s1.given = false := by simpa using hg1
        have hne : n ≠ 8#u8 := by
          intro he
          have := hgiven.mpr (Or.inr he)
          simp [hg1] at this
        simp only [WP.spec_ok]
        exact ⟨⟨by scalar_tac, hg1⟩, by omega⟩
  · exact ⟨hr, hg⟩

/-- The real header step returns for any returning source in every reachable
state. Its loop measure starts at at most nine, and drops once per byte. -/
theorem header_step_total {I : Type} (src : fictionet_core.Source I U8)
    (hsrc : ∀ i, ∃ byte i1, src.next i = ok (byte, i1))
    (s : http2.HeaderParser) (now : fictionet_core.Time) (i : I)
    (hr : s.given = true ∨ s.read.val < 9) :
    ∃ wake s1 i1, http2.HeaderParser.Insts.Fictionet_coreSMU8.step src s now i =
      ok (wake, s1, i1) := by
  by_cases hg : s.given = true
  · exact ⟨none, s, i, by simp [http2.HeaderParser.Insts.Fictionet_coreSMU8.step, hg]⟩
  · have hg : s.given = false := by simpa using hg
    obtain ⟨⟨fh, n, g, out, i1, did⟩, hl, _⟩ :=
      ok_of_spec (header_loop_total src hsrc s i false (by rcases hr with h | h; simp_all; exact h) hg)
    rw [hg] at hl
    refine ⟨if did then some now else none, ⟨fh, n, g, out⟩, i1, ?_⟩
    simp [http2.HeaderParser.Insts.Fictionet_coreSMU8.step, hg, hl]
    split <;> rfl

/-- RFC 9113 section 4.1: the reserved stream bit is ignored, with all
other already parsed header fields preserved at completion. -/
theorem header_reserved_bit (s : http2.HeaderParser) (b : U8) (hr : s.read = 8#u8) :
    ∃ s1, http2.HeaderParser.byte s b = ok s1 ∧ s1.given = true ∧
      s1.header.stream.val < 2 ^ 31 ∧ s1.header.length = s.header.length ∧
      s1.header.kind = s.header.kind ∧ s1.header.flags = s.header.flags ∧
      s1.out = some (.Ok (.Last s1.header)) := by
  unfold http2.HeaderParser.byte
  split
  · split
    · exfalso; scalar_tac
    · split
      · rename_i _ he
        change s.read = 3#u8 at he
        exfalso; scalar_tac
      · rename_i _ he
        change s.read = 4#u8 at he
        exfalso; scalar_tac
      · obtain ⟨v, hv, _, _⟩ := ok_of_spec
          (U32.ShiftLeft_IScalar_spec s.header.stream 8#i32 (by simp) (by simp))
        simp only [hv, lift, bind_ok]
        have hn : core.num.U8.saturating_add s.read 1#u8 = UScalar.cast .U8 http2.HEADER_LEN := by
          simp only [http2.HEADER_LEN]
          exact (ninth s.read).mpr hr
        simp only [hn, ↓reduceIte]
        let header : http2.FrameHeader :=
          {s.header with stream := (v ||| core.convert.num.FromU32U8.from b) &&& http2.MAX_WINDOW}
        refine ⟨⟨header, core.num.U8.saturating_add s.read 1#u8, true, some (.Ok (.Last header))⟩,
          ?_, rfl, ?_, rfl, rfl, rfl, rfl⟩
        · simp [hn, header]
        rw [UScalar.val_and]
        have hm : http2.MAX_WINDOW.val = 2 ^ 31 - 1 := by simp [http2.MAX_WINDOW]
        rw [hm, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exfalso; scalar_tac

namespace Header

private def octet (word : U32) (shift : Nat) : U8 :=
  ⟨(word.bv >>> shift).setWidth 8⟩

private theorem be_bytes (word : U32) :
    (core.num.U32.to_be_bytes word).val =
      [octet word 24, octet word 16, octet word 8, octet word 0] := by
  simp [core.num.U32.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes.eq_1, octet]
  constructor <;> apply BitVec.eq_of_getLsbD_eq_iff.mpr <;>
    intro i hi <;> interval_cases i <;> simp

private theorem shift_eight (word : U32) :
    word <<< 8#i32 = ok (⟨word.bv <<< 8⟩ : U32) := by
  change UScalar.shiftLeft_IScalar word 8#i32 = _
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, IScalar.toNat]

private theorem emitter_bytes (h : http2.FrameHeader)
    (p : fictionet_codec.emit.PutArray 9#usize)
    (hp : http2.FrameHeader.emitter h = ok (.Ok p)) :
    h.length.val < 2 ^ 24 ∧ h.stream.val < 2 ^ 31 ∧
      p.bytes.val = [octet h.length 16, octet h.length 8, octet h.length 0,
        h.kind, h.flags, octet h.stream 24, octet h.stream 16, octet h.stream 8, octet h.stream 0] := by
  have ⟨mask, hm⟩ : ∃ mask, http2.defined_flags h.kind = ok mask := by
    unfold http2.defined_flags
    split <;> exact ⟨_, rfl⟩
  unfold http2.FrameHeader.emitter at hp
  simp only [lift, bind_ok] at hp
  split at hp
  · simp at hp
  · rename_i hl
    split at hp
    · simp at hp
    · rename_i hs
      rw [hm] at hp
      simp only [bind_ok] at hp
      split at hp
      · simp at hp
      · simp [Array.index_usize, be_bytes, fictionet_codec.emit.PutArray.new] at hp
        subst hp
        refine ⟨?_, ?_, by simp⟩
        · have hm : (UScalar.cast .U32 http2.MAX_FRAME_SIZE).val = 16777215 := by
            simp [http2.MAX_FRAME_SIZE]
          scalar_tac
        · have hm : http2.MAX_WINDOW.val = 2147483647 := by simp [http2.MAX_WINDOW]
          scalar_tac

private def bytes : fictionet_core.Source (List U8) U8 := {
  next := fun l => match l with
    | [] => ok (none, [])
    | b :: rest => ok (some b, rest)
}

private def walk : List U8 → http2.HeaderParser → Result (http2.HeaderParser × List U8)
  | [], s => ok (s, [])
  | b :: tail, s => do
    let s1 ← http2.HeaderParser.byte s b
    if s1.given then ok (s1, tail) else walk tail s1

private theorem byte_model (s : http2.HeaderParser) (b : U8) :
    http2.HeaderParser.byte s b =
      (let header : http2.FrameHeader :=
        if s.read.val < 3 then
          {s.header with length := (⟨s.header.length.bv <<< 8⟩ : U32) ||| core.convert.num.FromU32U8.from b}
        else if s.read.val = 3 then {s.header with kind := b}
        else if s.read.val = 4 then {s.header with flags := b}
        else {s.header with stream := (⟨s.header.stream.bv <<< 8⟩ : U32) ||| core.convert.num.FromU32U8.from b}
      let read := core.num.U8.saturating_add s.read 1#u8
      if s.read.val = 8 then
        let header := {header with stream := header.stream &&& http2.MAX_WINDOW}
        ok ⟨header, read, true, some (.Ok (.Last header))⟩
      else ok {s with header, read}) := by
  have hz : 0#u8 ≤ s.read := by scalar_tac
  have h3 : s.read ≤ 2#u8 ↔ s.read.val < 3 := by scalar_tac
  have h8 : s.read = 8#u8 ↔ s.read.val = 8 := by scalar_tac
  unfold http2.HeaderParser.byte
  simp only [hz, ↓reduceIte, shift_eight, lift, bind_ok, http2.HEADER_LEN, ninth, h3, h8]
  split
  · split <;> simp_all
  · split
    · rename_i _ he
      change s.read = 3#u8 at he
      have hn : s.read.val = 3 := by rw [he]; simp
      simp [hn]
    · rename_i _ he
      change s.read = 4#u8 at he
      have hn : s.read.val = 4 := by rw [he]; simp
      simp [hn]
    · rename_i _ he3 he4
      have hn3 : s.read.val ≠ 3 := by
        intro h
        have he : s.read = (3#8#uscalar : U8) := by change s.read = 3#u8; scalar_tac
        exact he3 he
      have hn4 : s.read.val ≠ 4 := by
        intro h
        have he : s.read = (4#8#uscalar : U8) := by change s.read = 4#u8; scalar_tac
        exact he4 he
      simp only [hn3, hn4, ↓reduceIte, bind_ok]
      split <;> simp

/-- RFC 9113 section 4.1: every flag octet is accepted and preserved. -/
theorem flags_accepted (s : http2.HeaderParser) (b : U8) (hr : s.read = 4#u8) :
    ∃ s1, http2.HeaderParser.byte s b = ok s1 ∧ s1.header.flags = b := by
  refine ⟨{s with header := {s.header with flags := b}, read := core.num.U8.saturating_add s.read 1#u8}, ?_, rfl⟩
  rw [byte_model]
  simp [hr]

private theorem loop_bytes (l : List U8) (s : http2.HeaderParser) (did : Bool) :
    ∃ s1 rest,
      http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop bytes l
        s.header s.read s.given s.out did =
        ok (s1.header, s1.read, s1.given, s1.out, rest, if l = [] then did else true) ∧
      walk l s = ok (s1, rest) := by
  induction l generalizing s did with
  | nil =>
    refine ⟨s, [], ?_, rfl⟩
    unfold http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop
    rw [loop]
    simp [http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop.body, bytes]
  | cons b tail ih =>
    obtain ⟨s1, ht⟩ := header_byte_total s b
    by_cases hg : s1.given = true
    · refine ⟨s1, tail, ?_, by simp [walk, ht, hg]⟩
      unfold http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop
      rw [loop]
      simp [http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop.body, bytes, ht, hg]
    · obtain ⟨s2, rest, hl, hw⟩ := ih s1 true
      refine ⟨s2, rest, ?_, by simp [walk, ht, hg, hw]⟩
      unfold http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop at hl ⊢
      conv_lhs => rw [loop]
      simpa [http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop.body, bytes, ht, hg] using hl

private def feed (s : http2.HeaderParser) (l : List U8) :
    Result (http2.HeaderParser × List U8) := do
  let (_, s1, rest) ← http2.HeaderParser.Insts.Fictionet_coreSMU8.step bytes s ⟨0#u64⟩ l
  ok (s1, rest)

private theorem feed_eq (s : http2.HeaderParser) (l : List U8) :
    feed s l = if s.given then ok (s, l) else walk l s := by
  unfold feed http2.HeaderParser.Insts.Fictionet_coreSMU8.step
  split
  · simp
  · obtain ⟨s1, rest, hl, hw⟩ := loop_bytes l s false
    rw [hl, hw]
    simp only [bind_ok]
    split <;> simp

private theorem loop_refines {I : Type} (src : fictionet_core.Source I U8)
    (held : I → List U8) (valid : I → Prop)
    (law : ∀ i, valid i → match held i with
      | [] => ∃ i1, src.next i = ok (none, i1) ∧ valid i1 ∧ held i1 = []
      | b :: tail => ∃ i1, src.next i = ok (some b, i1) ∧ valid i1 ∧ held i1 = tail)
    (s : http2.HeaderParser) (i : I) (hi : valid i) (did : Bool) :
    ∃ s1 i1 did1, http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop src i
      s.header s.read s.given s.out did =
        ok (s1.header, s1.read, s1.given, s1.out, i1, did1) ∧
      valid i1 ∧ walk (held i) s = ok (s1, held i1) := by
  generalize hk : (held i).length = k
  induction k using Nat.strong_induction_on generalizing s i did with
  | _ k ih =>
    have hl := law i hi
    cases he : held i with
    | nil =>
      rw [he] at hl
      obtain ⟨i1, hn, hv, hr⟩ := hl
      refine ⟨s, i1, did, ?_, hv, by simp [hr, walk]⟩
      unfold http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop
      rw [loop]
      simp [http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop.body, hn]
    | cons b tail =>
      rw [he] at hl
      obtain ⟨i1, hn, hv, hr⟩ := hl
      obtain ⟨s1, ht⟩ := header_byte_total s b
      by_cases hg : s1.given = true
      · refine ⟨s1, i1, true, ?_, hv, by simp [walk, ht, hg, hr]⟩
        unfold http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop
        rw [loop]
        simp [http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop.body, hn, ht, hg]
      · obtain ⟨s2, i2, did2, hloop, hv2, hwalk⟩ :=
          ih (held i1).length (by rw [he, List.length_cons] at hk; rw [hr]; omega)
            s1 i1 hv true rfl
        refine ⟨s2, i2, did2, ?_, hv2, ?_⟩
        · unfold http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop at hloop ⊢
          conv_lhs => rw [loop]
          simpa [http2.HeaderParser.Insts.Fictionet_coreSMU8.step_loop.body, hn, ht, hg] using hloop
        · simpa [he, walk, ht, hr, hg] using hwalk

/-- Any implementation keeping the FIFO source law agrees with the list
semantics in the header cut and encoder round-trip theorems. -/
theorem source_independent {I : Type} (src : fictionet_core.Source I U8)
    (held : I → List U8) (valid : I → Prop)
    (law : ∀ i, valid i → match held i with
      | [] => ∃ i1, src.next i = ok (none, i1) ∧ valid i1 ∧ held i1 = []
      | b :: tail => ∃ i1, src.next i = ok (some b, i1) ∧ valid i1 ∧ held i1 = tail)
    (s : http2.HeaderParser) (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ wake s1 i1, http2.HeaderParser.Insts.Fictionet_coreSMU8.step src s now i =
      ok (wake, s1, i1) ∧ valid i1 ∧ feed s (held i) = ok (s1, held i1) := by
  rw [feed_eq]
  by_cases hg : s.given = true
  · exact ⟨none, s, i, by simp [http2.HeaderParser.Insts.Fictionet_coreSMU8.step, hg], hi,
      by simp [hg]⟩
  · have hg : s.given = false := by simpa using hg
    obtain ⟨s1, i1, did, hl, hv, hw⟩ := loop_refines src held valid law s i hi false
    rw [hg] at hl
    refine ⟨if did then some now else none, s1, i1, ?_, hv, by simp [hg, hw]⟩
    simp [http2.HeaderParser.Insts.Fictionet_coreSMU8.step, hg, hl]
    split <;> rfl

private theorem walk_append (first second : List U8) (s : http2.HeaderParser)
    (hs : s.given = false) :
    walk (first ++ second) s = (do
      let (s1, rest) ← walk first s
      if s1.given then ok (s1, rest ++ second) else walk second s1) := by
  induction first generalizing s with
  | nil => simp [walk, hs]
  | cons b tail ih =>
    obtain ⟨s1, ht⟩ := header_byte_total s b
    by_cases hg : s1.given = true
    · simp [walk, ht, hg]
    · have hg : s1.given = false := by simpa using hg
      simpa [walk, ht, hg] using ih s1 hg

/-- RFC 9113 section 4.1: cutting the nine header octets anywhere preserves
every parsed field, output and unread suffix of the real state machine. -/
theorem split_input (s : http2.HeaderParser) (first second : List U8) :
    feed s (first ++ second) = (do
      let (s1, rest) ← feed s first
      if s1.given then ok (s1, rest ++ second) else feed s1 second) := by
  rw [feed_eq, feed_eq]
  by_cases hs : s.given = true
  · simp [hs]
  · have hs : s.given = false := by simpa using hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rw [walk_append first second s hs]
    obtain ⟨s1, rest, _, hw⟩ := loop_bytes first s false
    rw [hw]
    simp only [bind_ok]
    by_cases hg : s1.given = true
    · simp [hg]
    · simp [hg, feed_eq]

/-- RFC 9113 section 4.1: parsing the octets held by the real header encoder
recovers all fields and leaves every following byte untouched. -/
theorem round_trip (h : http2.FrameHeader) (p : fictionet_codec.emit.PutArray 9#usize)
    (hp : http2.FrameHeader.emitter h = ok (.Ok p)) :
    ∃ s0 s1, http2.FrameHeader.parser = ok s0 ∧
      ∀ tail, feed s0 (p.bytes.val ++ tail) = ok (s1, tail) ∧
        s1.header = h ∧ s1.out = some (.Ok (.Last h)) := by
  obtain ⟨hl, hs, hpbytes⟩ := emitter_bytes h p hp
  have hltop : h.length.bv >>> 24 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hl
  have hstop : h.stream.bv >>> 31 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hs
  have hltopbits (i : Nat) (hi : 24 ≤ i) (hi32 : i < 32) : h.length.bv[i] = false := by
    have he := congrArg (fun word : BitVec 32 => word.getLsbD (i - 24)) hltop
    simpa [BitVec.getLsbD_ushiftRight, Nat.add_sub_of_le hi,
      BitVec.getLsbD_eq_getElem hi32] using he
  have hstopbits (i : Nat) (hi : 31 ≤ i) (hi32 : i < 32) : h.stream.bv[i] = false := by
    have he := congrArg (fun word : BitVec 32 => word.getLsbD (i - 31)) hstop
    simpa [BitVec.getLsbD_ushiftRight, Nat.add_sub_of_le hi,
      BitVec.getLsbD_eq_getElem hi32] using he
  let s0 : http2.HeaderParser := ⟨⟨0#u32, 0#u8, 0#u8, 0#u32⟩, 0#u8, false, none⟩
  let s1 : http2.HeaderParser := ⟨h, 9#u8, true, some (.Ok (.Last h))⟩
  refine ⟨s0, s1, rfl, ?_⟩
  intro tail
  refine ⟨?_, rfl, rfl⟩
  rw [feed_eq, hpbytes]
  norm_num only [s0, s1, walk, byte_model, core.num.U8.saturating_add,
    UScalar.saturating_add, UScalar.val, UScalar.max, UScalarTy.numBits,
    UScalar.ofNatCore, BitVec.toNat, BitVec.ofNat, UScalarTy.U8_numBits_eq,
    Fin.Internal.ofNat, Nat.min_def, List.cons_append, List.nil_append,
    lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
  apply congrArg (fun header : http2.FrameHeader =>
    ok ((⟨header, 9#u8, true, some (.Ok (.Last header))⟩ : http2.HeaderParser), tail))
  cases h with
  | mk length kind flags stream =>
    simp only at hl hs hltopbits hstopbits ⊢
    congr 1 <;> apply U32.bv_eq_imp_eq <;>
      simp only [octet, core.convert.num.FromU32U8.from, U32.bv,
        UScalar.bv_or, UScalar.bv_and, http2.MAX_WINDOW, UScalar.val,
        UScalar.ofNatCore_bv, UScalarTy.U32_numBits_eq] at hl hs ⊢ <;>
      apply BitVec.eq_of_getLsbD_eq_iff.mpr <;> intro i hi <;> interval_cases i <;> simp
    all_goals first
      | exact hltopbits _ (by omega) (by omega)
      | exact hstopbits _ (by omega) (by omega)

end Header

end HttpProofs
