module

public import CodecMeaning.Choice
public import CodecMeaning.Uint
public import CodecMeaning.Array
public import CodecMeaning.Counted
public import FictionetProtoSsh

@[expose] public section

/-! # The SSH disconnect reason

`protocols/ssh/src/ssh.rs` declares the reason code of an
`SSH_MSG_DISCONNECT` (RFC 4253 section 11.1) with `layout!`:

```
pub enum DisconnectReason: u32 be {
    HostNotAllowedToConnect([u8; 0]) = 1,
    ProtocolError([u8; 0]) = 2,
    KeyExchangeFailed([u8; 0]) = 3,
    MacError([u8; 0]) = 5,
    CompressionError([u8; 0]) = 6,
    ServiceNotAvailable([u8; 0]) = 7,
    ProtocolVersionNotSupported([u8; 0]) = 8,
    HostKeyNotVerifiable([u8; 0]) = 9,
    ConnectionLost([u8; 0]) = 10,
    ByApplication([u8; 0]) = 11,
    TooManyConnections([u8; 0]) = 12,
    AuthCancelledByUser([u8; 0]) = 13,
    NoMoreAuthMethodsAvailable([u8; 0]) = 14,
    IllegalUserName([u8; 0]) = 15,
    _ => Other([u8; 0]),
}
```

`disconnect_reason_reads` says its translated parser reads
`choiceReads` of the code (`Int<u32, Be>`, by `u32_be_reads`) and the
reasons: each code names its reason, any other code `Other`, which keeps
the code, and each reason's part is `[u8; 0]`, which `array_reads` reads.
`layout!` writes this parser for this enum, so the proof follows its
translation: the tag's parser takes each byte until it gives the code,
and the settle that follows places the code and reads the named part. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_ssh CodecInputProofs Wire

namespace CodecMeaning.DisconnectReason

abbrev DRP := ssh.DisconnectReason.CODEC.Parser

local notation "TagL" =>
  layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
    parse.Be.Insts.Fictionet_codecParseEndian
local notation "ArrL" =>
  ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut 0#usize
local notation "DRL" =>
  ssh.DisconnectReason.Insts.Fictionet_codecLayoutLayoutADisconnectReasonFlawParserEmitterFlaw

/-- The reason code `t` names, then no bytes. -/
def reason (t : U32) (v : Array U8 0#usize) : ssh.DisconnectReason :=
  if t.val = 1 then .HostNotAllowedToConnect v
  else if t.val = 2 then .ProtocolError v
  else if t.val = 3 then .KeyExchangeFailed v
  else if t.val = 5 then .MacError v
  else if t.val = 6 then .CompressionError v
  else if t.val = 7 then .ServiceNotAvailable v
  else if t.val = 8 then .ProtocolVersionNotSupported v
  else if t.val = 9 then .HostKeyNotVerifiable v
  else if t.val = 10 then .ConnectionLost v
  else if t.val = 11 then .ByApplication v
  else if t.val = 12 then .TooManyConnections v
  else if t.val = 13 then .AuthCancelledByUser v
  else if t.val = 14 then .NoMoreAuthMethodsAvailable v
  else if t.val = 15 then .IllegalUserName v
  else .Other t v

/-- A `[u8; 0]` part at its start. -/
def arr0 : parse.ReadArray 0#usize :=
  { held := Array.repeat 0#usize 0#u8, «have» := 0#usize, given := false, out := none }

/-- No bytes. -/
def none0 : Array U8 0#usize := Array.repeat 0#usize 0#u8

theorem array0_eq (a b : Array U8 0#usize) : a = b := by
  apply Std.Array.ext
  have ha : a.val.length = 0 := by simp
  have hb : b.val.length = 0 := by simp
  rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]

/-- A `[u8; 0]` part gives its value at once, by `array_reads`. -/
theorem arr0_next : ∃ a1, (arrayParser 0#usize).next arr0 =
    ok (some (core.result.Result.Ok (parse.Fed.Last none0)), a1) := by
  have hm := (array_reads 0#usize arr0 rfl).meets []
  simp only [arrayReads] at hm
  obtain ⟨_, s1, s2, hf, _, hn⟩ := hm
  have : s1 = arr0 := by
    simp [Parser.feed, CodecInputProofs.feed] at hf
    exact hf.symm
  subst this
  refine ⟨s2, ?_⟩
  rw [hn]
  congr 4

theorem field_arr0 (base : Usize) : ∃ a1,
    layout.field ArrL (core.convert.FromSame error.Flaw) (core.convert.FromSame error.Flaw) arr0
      false false false base = ok (core.result.Result.Ok (some none0), a1) := by
  obtain ⟨a1, hn⟩ := arr0_next
  simp only [arrayParser] at hn
  exact ⟨a1, by simp [layout.field, layout.take, hn,
    ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut.shifted]⟩

theorem take_last (p p' : parse.Uint parse.Be U32 4#usize) (v : U32)
    (h : (layoutParser TagL).next p = ok (some (.Ok (.Last v)), p')) :
    layout.take TagL p false false true = ok (.Ok (some v), p') := by
  simp only [layoutParser] at h
  simp [layout.take, h]

/-- The parts at their start. -/
def parts0 : ssh.DisconnectReason.CODEC.Parts :=
  { HostNotAllowedToConnect := arr0, ProtocolError := arr0, KeyExchangeFailed := arr0,
    MacError := arr0, CompressionError := arr0, ServiceNotAvailable := arr0,
    ProtocolVersionNotSupported := arr0, HostKeyNotVerifiable := arr0, ConnectionLost := arr0,
    ByApplication := arr0, TooManyConnections := arr0, AuthCancelledByUser := arr0,
    NoMoreAuthMethodsAvailable := arr0, IllegalUserName := arr0, Other := arr0 }

/-- Reading the tag: `k` bytes taken, the tag's parser at `h`. -/
def tagState (k : Usize) (h : parse.Uint parse.Be U32 4#usize) : DRP :=
  { «at» := some .Tag, base := k,
    tag := layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.EMPTY
      parse.Be.Insts.Fictionet_codecParseEndian,
    head := h, parts := parts0, out := none }

theorem val_ne {t lit : U32} {k : Nat} (hl : lit.val = k) (h : t = lit → False) : t.val ≠ k :=
  fun hv => h (UScalar.eq_of_val_eq (hv.trans hl.symm))

/-- The tag arrives: the parser gives the reason it names. -/
theorem settle_tag_last (k : Usize) (h h2 : parse.Uint parse.Be U32 4#usize) (t : U32)
    (hn : (layoutParser TagL).next h = ok (some (.Ok (.Last t)), h2)) :
    ∃ s', ssh.DisconnectReason.CODEC.Parser.settle (tagState k h) false = ok (.Ok (), s') ∧
      s'.at = none ∧ s'.out = some (.Ok (.Last (reason t none0))) := by
  obtain ⟨a1, ha1⟩ := field_arr0 k
  simp [ssh.DisconnectReason.CODEC.Parser.settle, ssh.DisconnectReason.CODEC.Parser.settle_tag,
    tagState, take_last h h2 t hn, core.option.Option.is_none]
  unfold ssh.DisconnectReason.CODEC.Parser.place
  split
  all_goals simp [core.result.Result.Insts.CoreOpsTry.branch, parts0, ha1,
    ssh.DisconnectReason.CODEC.Parser.give]
  case h_15 =>
    rename_i h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    simp [reason, val_ne (k := 1) rfl h1, val_ne (k := 2) rfl h2, val_ne (k := 3) rfl h3,
      val_ne (k := 5) rfl h5, val_ne (k := 6) rfl h6, val_ne (k := 7) rfl h7,
      val_ne (k := 8) rfl h8, val_ne (k := 9) rfl h9, val_ne (k := 10) rfl h10,
      val_ne (k := 11) rfl h11, val_ne (k := 12) rfl h12, val_ne (k := 13) rfl h13,
      val_ne (k := 14) rfl h14, val_ne (k := 15) rfl h15]
  all_goals rfl

/-! ## The tag's parser -/

local notation "settleD" => ssh.DisconnectReason.CODEC.Parser.settle

/-- The translated parser of `DisconnectReason`: its `Parse` and
`Bytewise` instances. (The enum's `Layout` instance holds its emitter as
well, whose `other` arm compares the tag through a reference, which the
translation leaves as an axiom; the parser does not use it.) -/
def drParser : Parser DRP ssh.DisconnectReason error.Flaw :=
  Parser.ofParse ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseParseDisconnectReasonFlaw
    ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise

theorem tag_from (e : parse.UintError) :
    error.Flaw.Insts.CoreConvertFromUintError.from e = ok (uintFlaw e) := by
  cases e <;> rfl

theorem take_none (p : parse.Uint parse.Be U32 4#usize) (h : (layoutParser TagL).next p = ok (none, p)) :
    layout.take TagL p false false true = ok (.Ok none, p) := by
  simp only [layoutParser] at h
  simp [layout.take, h]

theorem take_err (p p' : parse.Uint parse.Be U32 4#usize) (x : parse.UintError)
    (h : (layoutParser TagL).next p = ok (some (.Err x), p')) :
    layout.take TagL p false false true = ok (.Err (.Part (uintFlaw x)), p') := by
  simp only [layoutParser] at h
  simp [layout.take, h, tag_from]

theorem take_stop_err (p p' : parse.Uint parse.Be U32 4#usize) (x : parse.UintError)
    (h : (layoutParser TagL).stop p = ok (.Err x, p')) :
    layout.take TagL p true false true = ok (.Err (.Part (uintFlaw x)), p') := by
  simp only [layoutParser] at h
  simp [layout.take, h, tag_from]

theorem take_stop_none (p p2 p3 : parse.Uint parse.Be U32 4#usize)
    (hs : (layoutParser TagL).stop p = ok (.Ok (), p2)) (h : (layoutParser TagL).next p2 = ok (none, p3)) :
    layout.take TagL p true false true = ok (.Ok none, p3) := by
  simp only [layoutParser] at hs h
  simp [layout.take, hs, h]

theorem take_stop_next_err (p p2 p3 : parse.Uint parse.Be U32 4#usize) (x : parse.UintError)
    (hs : (layoutParser TagL).stop p = ok (.Ok (), p2)) (h : (layoutParser TagL).next p2 = ok (some (.Err x), p3)) :
    layout.take TagL p true false true = ok (.Err (.Part (uintFlaw x)), p3) := by
  simp only [layoutParser] at hs h
  simp [layout.take, hs, h, tag_from]

/-- A `u32` parser's `next` hands over what it holds: once it gives
nothing, it gives nothing again. -/
theorem uint4_next (p : parse.Uint parse.Be U32 4#usize) :
    (layoutParser TagL).next p = ok (p.out, { p with out := none }) := by
  simp only [layoutParser]
  unfold parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next
  split <;> simp [core.option.Option.take]

theorem next_none_again (p p' : parse.Uint parse.Be U32 4#usize)
    (h : (layoutParser TagL).next p = ok (none, p')) :
    (layoutParser TagL).next p' = ok (none, p') := by
  rw [uint4_next] at h ⊢
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  simp

/-! ## The parser while it reads the tag -/

/-- What settling leaves of `s`: the parser settled, or, on a refusal,
done with the refusal to give. -/
def Settles (s s' : DRP) : Prop :=
  settleD s false = ok (.Ok (), s') ∨
    ∃ e s1, settleD s false = ok (.Err e, s1) ∧ s' = { s1 with «at» := none, out := some (.Err e) }

theorem full_tag {h0 : parse.Uint parse.Be U32 4#usize} (lawH : (layoutParser TagL).LawfulFrom h0) (k : Usize)
    (h : parse.Uint parse.Be U32 4#usize) (hr : (layoutParser TagL).Reach h0 h) :
    drParser.bytes.full (tagState k h) = ok ((layoutParser TagL).full h) := by
  have := lawH.full_eq h hr
  simp only [layoutParser] at this ⊢
  simp [drParser, Parser.ofParse,
    ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full, tagState,
    core.option.Option.is_some, this]

theorem settle_tag_none (k : Usize) (h : parse.Uint parse.Be U32 4#usize)
    (hn : (layoutParser TagL).next h = ok (none, h)) :
    settleD (tagState k h) false = ok (.Ok (), tagState k h) := by
  simp [ssh.DisconnectReason.CODEC.Parser.settle, ssh.DisconnectReason.CODEC.Parser.settle_tag,
    tagState, take_none h hn, core.option.Option.is_none, core.result.Result.Insts.CoreOpsTry.branch,
    ssh.DisconnectReason.CODEC.Parser.give]

theorem settle_tag_err (k : Usize) (h h2 : parse.Uint parse.Be U32 4#usize) (x : parse.UintError)
    (hn : (layoutParser TagL).next h = ok (some (.Err x), h2)) :
    ∃ s1, settleD (tagState k h) false = ok (.Err (uintFlaw x), s1) := by
  simp [ssh.DisconnectReason.CODEC.Parser.settle, ssh.DisconnectReason.CODEC.Parser.settle_tag,
    tagState, take_err h h2 x hn, core.option.Option.is_none, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, lift]

/-- One byte while the tag's parser wants more: the tag's parser takes it,
and the parser settles. -/
theorem byte_tag {h0 : parse.Uint parse.Be U32 4#usize} (lawH : (layoutParser TagL).LawfulFrom h0) (k : Usize)
    (h : parse.Uint parse.Be U32 4#usize) (hr : (layoutParser TagL).Reach h0 h) (hf : (layoutParser TagL).full h = false) (hk : k.val < Usize.max)
    (b : U8) :
    ∃ k' : Usize, k'.val = k.val + 1 ∧ ∀ s', Settles (tagState k' ((layoutParser TagL).byte h b)) s' →
      drParser.bytes.byte (tagState k h) b = ok s' := by
  obtain ⟨k', hk', hkv⟩ := usize_add_one k hk
  refine ⟨k', hkv, fun s' hs => ?_⟩
  have hfull : ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full
      (tagState k h) = ok false := by
    have := full_tag lawH k h hr
    rw [hf] at this
    exact this
  have hbyte := lawH.byte_eq h hr b
  have hadv : ssh.DisconnectReason.CODEC.Parser.advance_byte (tagState k h) b =
      settleD (tagState k' ((layoutParser TagL).byte h b)) false := by
    simp only [layoutParser] at hbyte
    simp [ssh.DisconnectReason.CODEC.Parser.advance_byte, tagState, hbyte, lift, hk',
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  show ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.byte (tagState k h) b = _
  rw [ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.byte, hfull]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hadv]
  rcases hs with hs | ⟨e, s1, hs, rfl⟩
  · simp [hs]
  · simp [hs]

theorem next_tag (k : Usize) (h : parse.Uint parse.Be U32 4#usize) (hn : (layoutParser TagL).next h = ok (none, h)) :
    drParser.next (tagState k h) = ok (none, tagState k h) := by
  show ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_coreSourceResultFedDisconnectReasonFlaw.next
    (tagState k h) = _
  unfold ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_coreSourceResultFedDisconnectReasonFlaw.next
  have hout : (tagState k h).out = none := rfl
  simp only [hout, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
    settle_tag_none k h hn, bind_ok]
  simp [core.option.Option.take, tagState]

theorem next_done (s : DRP) (o : core.result.Result (parse.Fed ssh.DisconnectReason) error.Flaw)
    (ho : s.out = some o) : drParser.next s = ok (some o, { s with out := none }) := by
  simp only [drParser, Parser.ofParse]
  simp [ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_coreSourceResultFedDisconnectReasonFlaw.next,
    ho, core.option.Option.is_none, core.option.Option.take]

theorem full_done (s : DRP) (ho : s.out.isSome) : drParser.full s = true :=
  fullMeaning_of_eq _ _ _ (by
    simp [drParser, Parser.ofParse, ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full,
      core.option.Option.is_some, ho])

theorem byte_done (s : DRP) (ho : s.out.isSome) (b : U8) : drParser.bytes.byte s b = ok s := by
  simp [drParser, Parser.ofParse, ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.byte,
    ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full,
    core.option.Option.is_some, ho]

theorem run_tag {h0 : parse.Uint parse.Be U32 4#usize} (lawH : (layoutParser TagL).LawfulFrom h0) (k : Usize)
    (h : parse.Uint parse.Be U32 4#usize) (hr : (layoutParser TagL).Reach h0 h) (hf : (layoutParser TagL).full h = false) (r : Slice U8) :
    drParser.bytes.run (tagState k h) r = ok (0#usize, tagState k h) := by
  have hfull : ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full
      (tagState k h) = ok false := by
    have := full_tag lawH k h hr
    rw [hf] at this
    exact this
  show ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.run (tagState k h) r = _
  unfold ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.run
  rw [hfull]
  simp [tagState]

/-! ## Ending the input while the tag is read -/

theorem stop_err (k : Usize) (h h' : parse.Uint parse.Be U32 4#usize) (x : parse.UintError)
    (hs : (layoutParser TagL).stop h = ok (.Err x, h')) :
    ∃ s', drParser.stop (tagState k h) = ok (.Err (uintFlaw x), s') := by
  simp only [drParser, Parser.ofParse]
  simp [ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseParseDisconnectReasonFlaw.end,
    ssh.DisconnectReason.CODEC.Parser.settle, ssh.DisconnectReason.CODEC.Parser.settle_tag,
    tagState, take_stop_err h h' x hs, core.option.Option.is_none, lift,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem stop_none (k : Usize) (h h2 h3 : parse.Uint parse.Be U32 4#usize)
    (hs : (layoutParser TagL).stop h = ok (.Ok (), h2)) (hn : (layoutParser TagL).next h2 = ok (none, h3)) :
    drParser.stop (tagState k h) = ok (.Ok (), tagState k h3) := by
  simp only [drParser, Parser.ofParse]
  simp [ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseParseDisconnectReasonFlaw.end,
    ssh.DisconnectReason.CODEC.Parser.settle, ssh.DisconnectReason.CODEC.Parser.settle_tag,
    tagState, take_stop_none h h2 h3 hs hn, core.option.Option.is_none,
    core.result.Result.Insts.CoreOpsTry.branch, ssh.DisconnectReason.CODEC.Parser.give]

theorem stop_next_err (k : Usize) (h h2 h3 : parse.Uint parse.Be U32 4#usize) (x : parse.UintError)
    (hs : (layoutParser TagL).stop h = ok (.Ok (), h2)) (hn : (layoutParser TagL).next h2 = ok (some (.Err x), h3)) :
    ∃ s', drParser.stop (tagState k h) = ok (.Err (uintFlaw x), s') := by
  simp only [drParser, Parser.ofParse]
  simp [ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseParseDisconnectReasonFlaw.end,
    ssh.DisconnectReason.CODEC.Parser.settle, ssh.DisconnectReason.CODEC.Parser.settle_tag,
    tagState, take_stop_next_err h h2 h3 x hs hn, core.option.Option.is_none, lift,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ## What the parser reads -/

/-- What the tag's parser reads. -/
abbrev tagReads : Bytes → Verdict U32 parse.UintError := uintReads 4#usize beNat 4294967295 (uintOf .U32)

theorem tag_not_more (l : Bytes) (v : U32) (n : Nat) (rest : Verdict U32 parse.UintError) :
    tagReads l ≠ .more v n rest := by
  intro h
  have := uint_single 4#usize beNat 4294967295 (uintOf .U32) l
  simp only [tagReads] at h
  rw [h] at this
  exact this

section Reading

variable {h0 : parse.Uint parse.Be U32 4#usize} (hR : (layoutParser TagL).ReadsFrom h0 tagReads)
include hR

/-- Reading the tag: the tag's parser has taken `p` and wants more, and
the parser has counted them in `k`. -/
structure Tagging (p : Bytes) (k : Usize) (h : parse.Uint parse.Be U32 4#usize) : Prop where
  feed : (layoutParser TagL).feed h0 p = (h, [])
  open_ : (layoutParser TagL).full h = false
  count : k.val = p.length

omit hR in
theorem Tagging.reach {p : Bytes} {k : Usize} {h : parse.Uint parse.Be U32 4#usize}
    (ht : Tagging (h0 := h0) p k h) : (layoutParser TagL).Reach h0 h := by
  have := (layoutParser TagL).feed_reach (s := h0) Parser.Reach.start p
  rw [ht.feed] at this
  exact this

omit hR in
theorem Tagging.short {p : Bytes} {k : Usize} {h : parse.Uint parse.Be U32 4#usize}
    (hR : (layoutParser TagL).ReadsFrom h0 tagReads) (ht : Tagging (h0 := h0) p k h) :
    p.length < 4 := by
  have hm := hR.meets p
  by_cases hp : 4 ≤ p.length
  · exfalso
    have hv : ∃ n, (∃ t, tagReads p = .last t n) ∨ (∃ x, tagReads p = .refuse x n) := by
      simp only [tagReads, uintReads]
      by_cases hb : beNat (p.take 4) ≤ 4294967295 <;> simp [hp, hb]
    obtain ⟨n, ⟨t, hv⟩ | ⟨x, hv⟩⟩ := hv
    · rw [hv] at hm
      obtain ⟨_, s1, _, hf, hfull, _⟩ := hm
      rw [ht.feed] at hf
      rw [← (Prod.mk.inj hf).1, ht.open_] at hfull
      cases hfull
    · rw [hv] at hm
      obtain ⟨_, s1, _, hf, hfull, _⟩ := hm
      rw [ht.feed] at hf
      rw [← (Prod.mk.inj hf).1, ht.open_] at hfull
      cases hfull
  · omega

/-- A byte the tag's parser takes and still wants more. -/
theorem byte_open {p : Bytes} {k : Usize} {h : parse.Uint parse.Be U32 4#usize}
    (ht : Tagging (h0 := h0) p k h) (b : U8)
    (hw : (layoutParser TagL).full ((layoutParser TagL).byte h b) = false) :
    ∃ k', drParser.bytes.byte (tagState k h) b = ok (tagState k' ((layoutParser TagL).byte h b)) ∧
      Tagging (h0 := h0) (p ++ [b]) k' ((layoutParser TagL).byte h b) := by
  have hl := ht.short hR
  obtain ⟨k', hk', hstep⟩ := byte_tag hR.lawful k h ht.reach ht.open_ (by have := ht.count; scalar_tac) b
  have hfeed : (layoutParser TagL).feed h0 (p ++ [b]) = ((layoutParser TagL).byte h b, []) := by
    rw [Parser.feed_append_eq _ p [b] ht.feed]
    simp [Parser.feed, CodecInputProofs.feed, ht.open_]
  have hn := next_open TagL hR (p ++ [b]) _ hfeed hw
  refine ⟨k', hstep _ (Or.inl (settle_tag_none k' _ hn)), hfeed, hw, ?_⟩
  simp [hk', ht.count]

/-- The byte that completes the tag: the parser gives the reason the tag
names, or the tag's refusal. -/
theorem byte_full {p : Bytes} {k : Usize} {h : parse.Uint parse.Be U32 4#usize}
    (ht : Tagging (h0 := h0) p k h) (b : U8)
    (hw : (layoutParser TagL).full ((layoutParser TagL).byte h b) = true) :
    ∃ s', drParser.bytes.byte (tagState k h) b = ok s' ∧ s'.at = none ∧
      (∀ t h2, (layoutParser TagL).next ((layoutParser TagL).byte h b) = ok (some (.Ok (.Last t)), h2) →
        s'.out = some (.Ok (.Last (reason t none0)))) ∧
      (∀ x h2, (layoutParser TagL).next ((layoutParser TagL).byte h b) = ok (some (.Err x), h2) →
        s'.out = some (.Err (uintFlaw x))) ∧
      ((∃ t h2, (layoutParser TagL).next ((layoutParser TagL).byte h b) = ok (some (.Ok (.Last t)), h2)) ∨
        (∃ x h2, (layoutParser TagL).next ((layoutParser TagL).byte h b) = ok (some (.Err x), h2))) := by
  obtain ⟨k', _, hstep⟩ := byte_tag hR.lawful k h ht.reach ht.open_
    (by have := ht.short hR; have := ht.count; scalar_tac) b
  have hfeed : (layoutParser TagL).feed h0 (p ++ [b]) = ((layoutParser TagL).byte h b, []) := by
    rw [Parser.feed_append_eq _ p [b] ht.feed]
    simp [Parser.feed, CodecInputProofs.feed, ht.open_]
  have hm := hR.meets (p ++ [b])
  cases hv : tagReads (p ++ [b]) with
  | last t n =>
    rw [hv] at hm
    obtain ⟨_, s1, h2, hf, _, hnext⟩ := hm
    rw [hfeed] at hf
    rw [← (Prod.mk.inj hf).1] at hnext
    obtain ⟨s', hs, hat, hout⟩ := settle_tag_last k' _ h2 t hnext
    refine ⟨s', hstep _ (Or.inl hs), hat, fun t' h2' hn => ?_, fun x h2' hn => ?_,
      Or.inl ⟨t, h2, hnext⟩⟩
    · rw [hnext] at hn
      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq, core.result.Result.Ok.injEq,
        parse.Fed.Last.injEq] at hn
      rw [hout, hn.1]
    · rw [hnext] at hn
      simp at hn
  | refuse x n =>
    rw [hv] at hm
    obtain ⟨_, s1, h2, hf, _, hnext⟩ := hm
    rw [hfeed] at hf
    rw [← (Prod.mk.inj hf).1] at hnext
    obtain ⟨s1, hs⟩ := settle_tag_err k' _ h2 x hnext
    refine ⟨_, hstep _ (Or.inr ⟨_, _, hs, rfl⟩), rfl, fun t' h2' hn => ?_, fun x' h2' hn => ?_,
      Or.inr ⟨x, h2, hnext⟩⟩
    · rw [hnext] at hn
      simp at hn
    · rw [hnext] at hn
      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq, core.result.Result.Err.injEq] at hn
      simp [hn.1]
  | short e =>
    rw [hv] at hm
    obtain ⟨s1, hf, hfull, _, _⟩ := hm
    rw [hfeed] at hf
    rw [← (Prod.mk.inj hf).1, hw] at hfull
    cases hfull
  | more v n rest => exact absurd hv (tag_not_more _ v n rest)

/-- While the tag's parser takes bytes, the parser takes them with it: if
the tag is still open it has taken them all, and the byte that completes
the tag gives the reason it names, or the tag's refusal, leaving the bytes
after it. -/
theorem feed_tag (q : Bytes) : ∀ (p : Bytes) (k : Usize) (h : parse.Uint parse.Be U32 4#usize),
    Tagging (h0 := h0) p k h →
    ((layoutParser TagL).full ((layoutParser TagL).feed h q).1 = false →
      ∃ k', drParser.feed (tagState k h) q =
        (tagState k' ((layoutParser TagL).feed h q).1, []) ∧
        Tagging (h0 := h0) (p ++ q) k' ((layoutParser TagL).feed h q).1) ∧
    ((layoutParser TagL).full ((layoutParser TagL).feed h q).1 = true →
      ∃ s', drParser.feed (tagState k h) q = (s', ((layoutParser TagL).feed h q).2) ∧
        s'.at = none ∧
        (∀ t h2, (layoutParser TagL).next ((layoutParser TagL).feed h q).1 =
          ok (some (.Ok (.Last t)), h2) → s'.out = some (.Ok (.Last (reason t none0)))) ∧
        (∀ x h2, (layoutParser TagL).next ((layoutParser TagL).feed h q).1 =
          ok (some (.Err x), h2) → s'.out = some (.Err (uintFlaw x))) ∧
        s'.out.isSome) := by
  induction q with
  | nil =>
    intro p k h ht
    have hn : (layoutParser TagL).feed h [] = (h, []) := rfl
    rw [hn, List.append_nil]
    refine ⟨fun _ => ⟨k, rfl, ht⟩, fun hf => ?_⟩
    simp only at hf
    rw [ht.open_] at hf
    cases hf
  | cons b q ih =>
    intro p k h ht
    have hfD : drParser.full (tagState k h) = false :=
      fullMeaning_of_eq _ _ _ ((full_tag hR.lawful k h ht.reach).trans (by rw [ht.open_]))
    have hHf : (layoutParser TagL).feed h (b :: q) =
        (layoutParser TagL).feed ((layoutParser TagL).byte h b) q := by
      simp [Parser.feed, CodecInputProofs.feed, ht.open_]
    have hDf : drParser.feed (tagState k h) (b :: q) =
        drParser.feed (drParser.byte (tagState k h) b) q := by
      simp [Parser.feed, CodecInputProofs.feed, hfD]
    rw [hHf, hDf]
    by_cases hw : (layoutParser TagL).full ((layoutParser TagL).byte h b) = true
    · obtain ⟨s', hb, hat, hlast, herr, hone⟩ := byte_full hR ht b hw
      have hbm : drParser.byte (tagState k h) b = s' := byteMeaning_of_eq _ _ _ _ hb
      have hHq : (layoutParser TagL).feed ((layoutParser TagL).byte h b) q =
          ((layoutParser TagL).byte h b, q) := CodecInputProofs.feed_full _ _ _ _ hw
      have hout : s'.out.isSome := by
        rcases hone with ⟨t, h2, hn⟩ | ⟨x, h2, hn⟩
        · simp [hlast t h2 hn]
        · simp [herr x h2 hn]
      have hDq : drParser.feed s' q = (s', q) :=
        CodecInputProofs.feed_full _ _ _ _ (full_done s' hout)
      rw [hHq, hbm, hDq]
      exact ⟨fun hh => (by rw [hw] at hh; cases hh), fun _ => ⟨s', rfl, hat, hlast, herr, hout⟩⟩
    · have hw' : (layoutParser TagL).full ((layoutParser TagL).byte h b) = false := by simpa using hw
      obtain ⟨k', hb, ht'⟩ := byte_open hR ht b hw'
      have hbm : drParser.byte (tagState k h) b = tagState k' ((layoutParser TagL).byte h b) :=
        byteMeaning_of_eq _ _ _ _ hb
      rw [hbm]
      have := ih (p ++ [b]) k' _ ht'
      simpa using this

end Reading

/-! ## The theorem -/

/-- Each code names a reason, then no bytes: codes 1 to 3 and 5 to 15 the
reason `layout!` lists for them, and any other code `Other`, which keeps
it. -/
def reasonChoice : Choice U32 ssh.DisconnectReason error.Flaw where
  L := ArrL
  reads := arrayReads 0#usize
  into := fun _ => .Cut
  shift := fun v _ => .Ok v
  build := reason

/-- What `DisconnectReason` reads: a big-endian `u32` code, then the reason
it names, as `choiceReads` has it. -/
def disconnectReasonReads : Bytes → Verdict ssh.DisconnectReason error.Flaw :=
  choiceReads tagReads uintFlaw id (fun _ => some reasonChoice)

theorem four_val : (4#usize : Usize).val = 4 := rfl

theorem four_le_max : (4 : Nat) ≤ Usize.max := by scalar_tac

theorem tag_last_count (l : Bytes) (t : U32) (n : Nat) (h : tagReads l = .last t n) : n = 4 := by
  simp only [tagReads, uintReads, four_val] at h
  by_cases hl : 4 ≤ l.length
  · by_cases hb : beNat (l.take 4) ≤ 4294967295
    · simp [hl, hb] at h
      omega
    · simp [hl, hb] at h
  · simp [hl] at h

theorem tag_refuse_count (l : Bytes) (x : parse.UintError) (n : Nat)
    (h : tagReads l = .refuse x n) : n = 4 := by
  simp only [tagReads, uintReads, four_val] at h
  by_cases hl : 4 ≤ l.length
  · by_cases hb : beNat (l.take 4) ≤ 4294967295
    · simp [hl, hb] at h
    · simp [hl, hb] at h
      omega
  · simp [hl] at h

theorem tag_short_length (l : Bytes) (e : Ending U32 parse.UintError)
    (h : tagReads l = .short e) : l.length < 4 := by
  simp only [tagReads, uintReads, four_val] at h
  by_cases hl : 4 ≤ l.length
  · by_cases hb : beNat (l.take 4) ≤ 4294967295 <;> simp [hl, hb] at h
  · omega

theorem reads_last (l : Bytes) (t : U32) (n : Nat) (h : tagReads l = .last t n) :
    disconnectReasonReads l = .last (reason t none0) n := by
  have hn := tag_last_count l t n h
  subst hn
  simp only [disconnectReasonReads, choiceReads, h]
  simp [reasonChoice, Choice.verdict, arrayReads, after, array0_eq _ none0, four_le_max]

theorem reads_refuse (l : Bytes) (x : parse.UintError) (n : Nat) (h : tagReads l = .refuse x n) :
    disconnectReasonReads l = .refuse (uintFlaw x) n := by
  have hn := tag_refuse_count l x n h
  subst hn
  simp [disconnectReasonReads, choiceReads, h, four_le_max]

theorem reads_short (l : Bytes) (e : Ending U32 parse.UintError) (h : tagReads l = .short e) :
    disconnectReasonReads l = .short (tagEnding uintFlaw e) := by
  have hl := tag_short_length l e h
  have : l.length ≤ Usize.max := by
    have : (4 : Nat) ≤ Usize.max := by scalar_tac
    omega
  simp [disconnectReasonReads, choiceReads, h, this]

/-- What the parser reaches: reading the tag, or done, with a value or a
refusal to give. -/
def Reached (h0 : parse.Uint parse.Be U32 4#usize) (s : DRP) : Prop :=
  (∃ p k h, s = tagState k h ∧ Tagging (h0 := h0) p k h) ∨
    (s.out.isSome ∧ ∀ v, s.out ≠ some (.Ok (.More v)))

theorem full_done_eq (s : DRP) (ho : s.out.isSome) :
    ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full s = ok true := by
  simp [ssh.DisconnectReason.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full,
    core.option.Option.is_some, ho]

/-- `DisconnectReason`, from its `layout!` parser, reads
`disconnectReasonReads`: a big-endian `u32` code, then the reason the code
names (the `Other` reason, holding the code, for every code `layout!` does
not list), with no bytes after the code; ending the input inside the code
refuses `Cut`, unless no byte came. -/
theorem disconnect_reason_reads (s : DRP) (hs : ssh.DisconnectReason.Insts.Fictionet_codecLayoutLayoutADisconnectReasonFlawParserEmitterFlaw.parser = ok s) :
    drParser.ReadsFrom s disconnectReasonReads := by
  obtain ⟨h0, hh0⟩ : ∃ h0, layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.parser
      parse.Be.Insts.Fictionet_codecParseEndian = ok h0 := ⟨_, rfl⟩
  have hs0 : s = tagState 0#usize h0 := by
    simp only [ssh.DisconnectReason.Insts.Fictionet_codecLayoutLayoutADisconnectReasonFlawParserEmitterFlaw.parser,
      hh0, bind_ok] at hs
    simp only [ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut.parser,
      parse.ReadArray.new, bind_ok, ok.injEq] at hs
    rw [← hs]
    rfl
  subst hs0
  have hR : (layoutParser TagL).ReadsFrom h0 tagReads := u32_be_reads h0 hh0
  have hstart : Tagging (h0 := h0) [] 0#usize h0 := by
    have hm := hR.meets []
    have hv : tagReads [] = .short .nothing := by simp [tagReads, uintReads]
    rw [hv] at hm
    obtain ⟨s1, hf, hfull, _, _⟩ := hm
    have : s1 = h0 := by simpa [Parser.feed, CodecInputProofs.feed] using hf.symm
    subst this
    exact ⟨rfl, hfull, rfl⟩
  -- Every state the parser reaches takes a byte to a state it reaches.
  have step : ∀ t b, Reached h0 t → ∃ t', drParser.bytes.byte t b = ok t' ∧ Reached h0 t' := by
    intro t b ht
    rcases ht with ⟨p, k, h, rfl, hT⟩ | ⟨hout, hmore⟩
    · by_cases hw : (layoutParser TagL).full ((layoutParser TagL).byte h b) = true
      · obtain ⟨s', hb, _, hlast, herr, hone⟩ := byte_full hR hT b hw
        refine ⟨s', hb, Or.inr ?_⟩
        rcases hone with ⟨t, h2, hn⟩ | ⟨x, h2, hn⟩
        · rw [hlast t h2 hn]; simp
        · rw [herr x h2 hn]; simp
      · obtain ⟨k', hb, hT'⟩ := byte_open hR hT b (by simpa using hw)
        exact ⟨_, hb, Or.inl ⟨_, _, _, rfl, hT'⟩⟩
    · exact ⟨t, byte_done t hout b, Or.inr ⟨hout, hmore⟩⟩
  refine ⟨?_, fun l => ?_⟩
  · apply Parser.lawfulFrom_of_inv _ (Reached h0) (Or.inl ⟨[], 0#usize, h0, rfl, hstart⟩)
    · intro t b ht
      obtain ⟨t', hb, ht'⟩ := step t b ht
      change Reached h0 (byteMeaning drParser.bytes t b)
      rw [byteMeaning_of_eq _ _ _ _ hb]
      exact ht'
    · intro t t' v ht hn
      exfalso
      rcases ht with ⟨p, k, h, rfl, hT⟩ | ⟨hout, hmore⟩
      · rw [next_tag k h (next_open TagL hR p h hT.feed hT.open_)] at hn
        simp at hn
      · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hout
        rw [next_done t o ho] at hn
        simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at hn
        exact hmore v (hn.1 ▸ ho)
    · intro t ht
      rcases ht with ⟨p, k, h, rfl, hT⟩ | ⟨hout, _⟩
      · change _ = ok (fullMeaning drParser.bytes (tagState k h))
        rw [fullMeaning_of_eq _ _ _ (full_tag hR.lawful k h hT.reach)]
        exact full_tag hR.lawful k h hT.reach
      · change _ = ok (fullMeaning drParser.bytes t)
        rw [fullMeaning_of_eq _ _ _ (full_done_eq t hout)]
        exact full_done_eq t hout
    · intro t ht b
      obtain ⟨t', hb, _⟩ := step t b ht
      change _ = ok (byteMeaning drParser.bytes t b)
      rw [byteMeaning_of_eq _ _ _ _ hb]
      exact hb
    · intro t ht hf r
      rcases ht with ⟨p, k, h, rfl, hT⟩ | ⟨hout, _⟩
      · exact ⟨0#usize, tagState k h, run_tag hR.lawful k h hT.reach hT.open_ r, by simp,
          by simp [Parser.feed, CodecInputProofs.feed]⟩
      · rw [full_done t hout] at hf
        cases hf
  · have hm := hR.meets l
    cases hv : tagReads l with
    | last t n =>
      rw [hv] at hm
      obtain ⟨hnl, h1, h2, hf, hfull, hnext⟩ := hm
      obtain ⟨-, hfeed⟩ := feed_tag hR l [] 0#usize h0 hstart
      rw [hf] at hfeed
      obtain ⟨s', hD, _, hlast, _, hout⟩ := hfeed hfull
      rw [reads_last l t n hv]
      exact ⟨hnl, s', _, hD, full_done s' hout, next_done s' _ (hlast t h2 hnext)⟩
    | refuse x n =>
      rw [hv] at hm
      obtain ⟨hnl, h1, h2, hf, hfull, hnext⟩ := hm
      obtain ⟨-, hfeed⟩ := feed_tag hR l [] 0#usize h0 hstart
      rw [hf] at hfeed
      obtain ⟨s', hD, _, _, herr, hout⟩ := hfeed hfull
      rw [reads_refuse l x n hv]
      exact ⟨hnl, s', _, hD, full_done s' hout, next_done s' _ (herr x h2 hnext)⟩
    | short e =>
      rw [hv] at hm
      obtain ⟨h1, hf, hfull, hnext, hends⟩ := hm
      obtain ⟨hfeed, -⟩ := feed_tag hR l [] 0#usize h0 hstart
      rw [hf] at hfeed
      obtain ⟨k', hD, hT1⟩ := hfeed hfull
      rw [reads_short l e hv]
      refine ⟨tagState k' h1, hD, fullMeaning_of_eq _ _ _ ((full_tag hR.lawful k' h1 hT1.reach).trans
        (by rw [hfull])), next_tag k' h1 hnext, ?_⟩
      have hnv : (tagReads l).NoEndValue := uint_no_end_value 4#usize beNat 4294967295 (uintOf .U32) l
      rw [hv] at hnv
      cases e with
      | value t => exact absurd hnv (by simp [Verdict.NoEndValue])
      | refuse x =>
        obtain ⟨h', hs⟩ := hends
        obtain ⟨s', hD'⟩ := stop_err k' h1 h' x hs
        exact ⟨s', hD'⟩
      | refuseAfter x =>
        obtain ⟨h2, h3, hs, hn⟩ := hends
        obtain ⟨s', hD'⟩ := stop_next_err k' h1 h2 h3 x hs hn
        exact ⟨s', hD'⟩
      | nothing =>
        obtain ⟨h2, h3, hs, hn⟩ := hends
        exact ⟨tagState k' h3, tagState k' h3, stop_none k' h1 h2 h3 hs hn,
          next_tag k' h3 (next_none_again h2 h3 hn)⟩
    | more v n rest => exact absurd hv (tag_not_more l v n rest)

#print axioms disconnect_reason_reads

end CodecMeaning.DisconnectReason
