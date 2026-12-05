module

public import QpackProofs.Top.Refines

@[expose] public section

set_option autoImplicit false

/-! # RFC 9204 Appendix B on the translated decoder

Each witness runs the translated decoder from `Decoder::new`, on any memory
of the lengths `layout` and `lines_layout` give, on the octets of an
Appendix B example and states what it gives: the outcome, the
decoded field lines, and the dynamic table after it (through
`DecoderHolds`, which ties the ring's contents to the spec's table). The
values are those the decode law forces: the law's spec side is computed by
the kernel on the same octets. Rejected examples follow. Nothing imports
this module, so the kernel evaluations run once. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackWitnesses

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]
set_option linter.unusedSectionVars false

open QpackRefines

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by
  cases System.Platform.numBits_eq <;> simp [Usize.max, Usize.numBits, *]

/-- The decoder's limits in the examples: nine continuation octets, strings
up to 4096 octets. -/
def lim : decoder.Limits := decoder.Limits.mk 9#usize 4096#u64

theorem lim_valid : Valid lim := by
  refine ⟨by decide, ?_⟩
  have := usize_big
  show 9 + 2 ≤ Usize.max
  omega

/-- A slice of the given octets. -/
def wire (l : List U8) (h : l.length ≤ 2 ^ 32 - 1) : Slice U8 :=
  Slice.from l (by have := usize_big; omega)

/-! ## From the law to outcomes -/

/-- First representation that parses and resolves during an `Exceeds` witness. -/
structure ExceedsFirst (lim : Qpack.Limits) (t : Qpack.DynTable) (ric base : Nat)
    (bytes : Qpack.Bytes) where
  rep : Qpack.Rep
  rest : Qpack.Bytes
  line : Qpack.FieldLine
  abs : Option Nat
  parses : Qpack.parseRep lim bytes = .ok (rep, rest)
  resolves : Qpack.resolveRep t ric base rep = .ok (line, abs)

theorem exceeds_first {lim : Qpack.Limits} {t : Qpack.DynTable} {ric base budget : Nat}
    {bytes : Qpack.Bytes} (h : Exceeds lim t ric base budget bytes) :
    Nonempty (ExceedsFirst lim t ric base bytes) := by
  cases h with
  | here hp hr _ => exact ⟨{ rep := _, rest := _, line := _, abs := _, parses := hp, resolves := hr }⟩
  | next hp hr _ _ => exact ⟨{ rep := _, rest := _, line := _, abs := _, parses := hp, resolves := hr }⟩

theorem decodeBody_lines {lim : Qpack.Limits} {pol : Qpack.DecoderPolicy} {t : Qpack.DynTable}
    {ric base : Nat} {bytes : Qpack.Bytes} {req : Bool} {r : Nat} {L : List Qpack.FieldLine}
    (h : Qpack.decodeBody lim pol t ric base bytes req = .decoded r L) :
    ∃ need, Qpack.decodeLines lim t ric base bytes req = .ok (L, need) := by
  simp only [Qpack.decodeBody] at h
  split at h
  · cases h
  · rename_i lines need hl
    split at h
    · cases h
    · cases h; exact ⟨need, hl⟩

/-- Result of decoding a section the spec decodes. -/
structure DecodedStep (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (stream : U64) (sec : Slice U8) (out : decoder.Lines LO LL)
    (ric : Nat) (L : List Qpack.FieldLine) where
  r : U64
  d' : decoder.Decoder O R S H
  out' : decoder.Lines LO LL
  eq : decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m
    d stream sec out = ok (.Decoded r, d', out')
  limits : d'.limits = d.limits
  excess : d'.excess = d.excess
  budget : out'.budget = out.budget
  ricEq : r.val = ric
  lines : LinesHolds out' L
  holds : DecoderHolds d' (st.afterSection stream.val (.decoded ric L))

/-- A section the spec decodes, into lines that fit the arena, the
translated decoder decodes into the same lines, ending in the spec's state. -/
theorem decoded_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) (sec : Slice U8) (hb : 2 * sec.val.length ≤ Usize.max) (out : decoder.Lines LO LL)
    (hs : Storage out) (ric : Nat) (L : List Qpack.FieldLine)
    (hspec : Qpack.decodeSection (limitsOf d.limits) (policyOf d.excess) st stream.val (octs sec.val) =
      .decoded ric L)
    (fits : linesSize L ≤ out.budget.val) :
    Nonempty (DecodedStep d st stream sec out ric L) := by
  obtain ⟨o, d', out', hrest⟩ := decode_law d st hd stream sec hb out hs
  have h := hrest.1
  have hl' := hrest.2.1.1
  have hx' := hrest.2.1.2
  have htail := hrest.2.2
  have hbud := htail.1
  obtain ⟨ls, hls, hso, hst⟩ := htail.2
  cases o with
  | Blocked a b c => simp only [SectionOutcome] at hso; rw [hspec] at hso; cases hso
  | Decoded r =>
    obtain ⟨hso, -⟩ := hso
    rw [hspec] at hso
    injection hso with h1 h2
    subst h2
    exact ⟨{
      r := r, d' := d', out' := out', eq := h, limits := hl', excess := hx',
      budget := hbud, ricEq := h1.symm, lines := hls, holds := by rw [h1]; exact hst }⟩
  | Failed s => simp only [SectionOutcome] at hso; rw [hspec] at hso; cases hso
  | TooLarge =>
    obtain ⟨tl⟩ := hso
    have hdb := tl.decodeEq
    rw [hspec] at hdb
    obtain ⟨need, hl⟩ := decodeBody_lines hdb.symm
    have := exceeds_size hl tl.exceeds
    omega
  | Full => obtain ⟨⟨b, hb2⟩, -⟩ := hso; rw [hspec] at hb2; cases hb2

/-- Result of decoding a section the spec holds as blocked. -/
structure BlockedStep (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (stream : U64) (sec : Slice U8) (out : decoder.Lines LO LL)
    (b : Qpack.BlockedSection) where
  r : U64
  base : U64
  here : Usize
  d' : decoder.Decoder O R S H
  out' : decoder.Lines LO LL
  eq : decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m
    d stream sec out = ok (.Blocked r base here, d', out')
  limits : d'.limits = d.limits
  excess : d'.excess = d.excess
  blockedEq : b = ⟨stream.val, r.val, base.val, (octs sec.val).drop here.val⟩
  holds : DecoderHolds d' (st.afterSection stream.val (.blocked b))

/-- A section the spec holds, the translated decoder holds, when it has room. -/
theorem blocked_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) (sec : Slice U8) (hb : 2 * sec.val.length ≤ Usize.max) (out : decoder.Lines LO LL)
    (hs : Storage out) (b : Qpack.BlockedSection)
    (hspec : Qpack.decodeSection (limitsOf d.limits) (policyOf d.excess) st stream.val (octs sec.val) =
      .blocked b)
    (room : st.blocked.length < (sh.view d.held).length) :
    Nonempty (BlockedStep d st stream sec out b) := by
  obtain ⟨o, d', out', hrest⟩ := decode_law d st hd stream sec hb out hs
  have h := hrest.1
  have hl' := hrest.2.1.1
  have hx' := hrest.2.1.2
  obtain ⟨_, _, hso, hst⟩ := hrest.2.2.2
  cases o with
  | Blocked r base here =>
    simp only [SectionOutcome] at hso; rw [hspec] at hso
    injection hso with h1
    subst h1
    exact ⟨{
      r := r, base := base, here := here, d' := d', out' := out', eq := h,
      limits := hl', excess := hx', blockedEq := rfl, holds := hst }⟩
  | Decoded r => obtain ⟨hso, -⟩ := hso; rw [hspec] at hso; cases hso
  | Failed s => simp only [SectionOutcome] at hso; rw [hspec] at hso; cases hso
  | TooLarge =>
    obtain ⟨tl⟩ := hso
    have hdb := tl.decodeEq
    rw [hspec] at hdb
    simp only [Qpack.decodeBody] at hdb
    split at hdb
    · cases hdb
    · split at hdb <;> cases hdb
  | Full => obtain ⟨-, hfull⟩ := hso; omega

/-- Result of decoding a section the spec rejects. -/
structure FailedStep (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (stream : U64) (sec : Slice U8) (out : decoder.Lines LO LL) (e : Qpack.QpackError) where
  s : decoder.Scope
  d' : decoder.Decoder O R S H
  out' : decoder.Lines LO LL
  eq : decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m
    d stream sec out = ok (.Failed s, d', out')
  limits : d'.limits = d.limits
  excess : d'.excess = d.excess
  scope : scopeError s = e
  holds : DecoderHolds d' st

/-- A section the spec rejects with a fault the representations cannot
overrun first, the translated decoder rejects with the same error. -/
theorem failed_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) (sec : Slice U8) (hb : 2 * sec.val.length ≤ Usize.max) (out : decoder.Lines LO LL)
    (hs : Storage out) (e : Qpack.QpackError)
    (hspec : Qpack.decodeSection (limitsOf d.limits) (policyOf d.excess) st stream.val (octs sec.val) =
      .error e)
    (first : ∀ ric base here, PrefixRead (limitsOf d.limits) st (octs sec.val) ric base here →
      ∀ rep rest, Qpack.parseRep (limitsOf d.limits) ((octs sec.val).drop here) = .ok (rep, rest) →
        ∀ line a, Qpack.resolveRep st.table ric base rep ≠ .ok (line, a)) :
    Nonempty (FailedStep d st stream sec out e) := by
  obtain ⟨o, d', out', hrest⟩ := decode_law d st hd stream sec hb out hs
  have h := hrest.1
  have hl' := hrest.2.1.1
  have hx' := hrest.2.1.2
  obtain ⟨_, _, hso, hst⟩ := hrest.2.2.2
  cases o with
  | Blocked r base here => simp only [SectionOutcome] at hso; rw [hspec] at hso; cases hso
  | Decoded r => obtain ⟨hso, -⟩ := hso; rw [hspec] at hso; cases hso
  | Failed s =>
    simp only [SectionOutcome] at hso; rw [hspec] at hso
    injection hso with h1
    exact ⟨{
      s := s, d' := d', out' := out', eq := h, limits := hl', excess := hx',
      scope := h1.symm, holds := hst }⟩
  | TooLarge =>
    obtain ⟨tl⟩ := hso
    obtain ⟨ef⟩ := exceeds_first tl.exceeds
    exact absurd ef.resolves (first tl.ric tl.base tl.here tl.prefixRead ef.rep ef.rest ef.parses ef.line ef.abs)
  | Full => obtain ⟨⟨b, hb2⟩, -⟩ := hso; rw [hspec] at hb2; cases hb2

/-- Result of applying a complete encoder stream chunk. -/
structure StreamStep (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (bytes : Slice U8) (t : Qpack.DynTable) where
  n : Usize
  d' : decoder.Decoder O R S H
  eq : decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes = ok (.Ok n, d')
  limits : d'.limits = d.limits
  excess : d'.excess = d.excess
  consumed : bytes.val.length ≤ n.val
  holds : DecoderHolds d' (withTable st t)

/-- The encoder stream the spec applies whole, the translated decoder
applies whole, into the spec's table. -/
theorem stream_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (bytes : Slice U8) (hb : 2 * bytes.val.length ≤ Usize.max)
    (hcount : st.table.insertCount + bytes.val.length < insertedMax)
    (t : Qpack.DynTable) (applied : List Qpack.EncoderInstr)
    (hspec : Qpack.processEncoderStream (limitsOf d.limits) st.maxTableCapacity st.table
      (octs bytes.val) = .ok t applied []) :
    Nonempty (StreamStep d st bytes t) := by
  have hes := encoder_stream_spec d st hd bytes hb hcount
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i r d' h hl hx hv
  cases r with
  | Ok n =>
    obtain ⟨t', ap, hp, hh⟩ := hv
    rw [hspec] at hp
    injection hp with h1 h2 h3
    subst h1
    have : (bytes.val.drop n.val).length = 0 := by
      have := congrArg List.length h3; simpa [octs] using this.symm
    exact ⟨{
      n := n, d' := d', eq := h, limits := hl, excess := hx,
      consumed := by simp at this; omega, holds := hh }⟩
  | Err x => simp only at hv; rw [hspec] at hv; cases hv

/-- The encoder stream the spec rejects, the translated decoder rejects. -/
theorem stream_error_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (hd : DecoderHolds d st) (bytes : Slice U8) (hb : 2 * bytes.val.length ≤ Usize.max)
    (hcount : st.table.insertCount + bytes.val.length < insertedMax) (e : Qpack.QpackError)
    (hspec : Qpack.processEncoderStream (limitsOf d.limits) st.maxTableCapacity st.table
      (octs bytes.val) = .error e) :
    ∃ d' x, decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes = ok (.Err x, d') := by
  have hes := encoder_stream_spec d st hd bytes hb hcount
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i r d' h _ _ hv
  cases r with
  | Ok n => obtain ⟨t', ap, hp, -⟩ := hv; rw [hspec] at hp; cases hp
  | Err x => exact ⟨d', x, h⟩

/-! ## The decoder and the arena the examples start from -/

/-- A decoder with the examples' limits on memory of the lengths `layout`
gives: the octets of the maximum capacity, their rows, a scratch entry as
long, and eight held rows. -/
def Memory (cap : Nat) (octets : O) (ring : R) (scratch : S) (held : H) : Prop :=
  (so.view octets).length = cap ∧ (sr.view ring).length = cap / 32 + 1 ∧
    (ss.view scratch).length = cap ∧ (sh.view held).length = 8

/-- A fresh decoder constructed with the examples' limits. -/
structure StartDecoder (cap : Nat) (octets : O) (ring : R) (scratch : S) (held : H)
    (blocked : Usize) where
  d : decoder.Decoder O R S H
  eq : decoder.Decoder.new so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m octets ring scratch held
    blocked lim .Reject = ok (some d)
  limits : d.limits = lim
  excess : d.excess = .Reject
  heldLen : (sh.view d.held).length = 8
  holds : DecoderHolds d (Qpack.DecoderState.initial cap blocked.val)

theorem start (cap : Nat) (octets : O) (ring : R) (scratch : S) (held : H) (blocked : Usize)
    (hm : Memory cap octets ring scratch held) :
    Nonempty (StartDecoder cap octets ring scratch held blocked) := by
  have := usize_big
  obtain ⟨h1, h2, h3, h4⟩ := hm
  obtain ⟨r, h, hr⟩ := new_spec octets ring scratch held blocked lim .Reject (by rw [h2, h1])
    (by rw [h3, h1]) (by rw [h4]; omega)
  cases r with
  | none => exact absurd lim_valid hr
  | some d =>
    obtain ⟨hl, hx, hh, hd⟩ := hr
    rw [h1] at hd
    exact ⟨{ d := d, eq := h, limits := hl, excess := hx, heldLen := by rw [hh, h4], holds := hd }⟩

/-- An arena of 4096 octets and its 128 rows. -/
theorem lines_start (lines : LO) (rows : LL) (h1 : (lo.view lines).length = 4096)
    (h2 : (ll.view rows).length = 128) :
    ∃ o, decoder.Lines.new lo.r lo.m ll.r ll.m lines rows = ok (some o) ∧ Storage o ∧
      o.budget.val = 4096 := by
  obtain ⟨o, ho, hs, hb⟩ := lines_new_spec lines rows (by rw [h1, h2])
  exact ⟨o, ho, hs, by rw [hb, h1]⟩

theorem wire_octs (l : List U8) (h : l.length ≤ 2 ^ 32 - 1) : octs (wire l h).val = octs l := by
  simp [wire, Slice.from_val]

theorem wire_length (l : List U8) (h : l.length ≤ 2 ^ 32 - 1) : (wire l h).val.length = l.length := by
  simp [wire, Slice.from_val]

theorem small_wire (l : List U8) (h : l.length ≤ 2 ^ 32 - 1) (h2 : l.length ≤ 1000) :
    2 * (wire l h).val.length ≤ Usize.max := by
  have := usize_big; rw [wire_length]; omega

/-! ## Appendix B.1: a literal with a static name reference -/

def b1Bytes : List U8 :=
  [0x00#u8, 0x00#u8, 0x51#u8, 0x0b#u8, 0x2f#u8, 0x69#u8, 0x6e#u8, 0x64#u8, 0x65#u8, 0x78#u8,
   0x2e#u8, 0x68#u8, 0x74#u8, 0x6d#u8, 0x6c#u8]

def b1 : Slice U8 := wire b1Bytes (by decide)

theorem b1_spec : Qpack.decodeSection (limitsOf lim) (policyOf .Reject) (Qpack.DecoderState.initial 0 0)
    0 (octs b1.val) = .decoded 0 [⟨Qpack.ascii ":path", Qpack.ascii "/index.html", false⟩] := by
  rw [b1, wire_octs]; decide +kernel

/-- Appendix B.1 on the translated decoder: `:path: /index.html`, no table. -/
theorem b1_witness (octets : O) (ring : R) (scratch : S) (held : H) (lines : LO) (rows : LL)
    (hm : Memory 0 octets ring scratch held) (hl1 : (lo.view lines).length = 4096)
    (hl2 : (ll.view rows).length = 128) :
    ∃ d out, decoder.Decoder.new so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m octets ring scratch held
        0#usize lim .Reject = ok (some d) ∧
    decoder.Lines.new lo.r lo.m ll.r ll.m lines rows = ok (some out) ∧
    ∃ r d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m
        ll.r ll.m d 0#u64 b1 out = ok (.Decoded r, d', out') ∧
      r.val = 0 ∧ LinesHolds out' [⟨Qpack.ascii ":path", Qpack.ascii "/index.html", false⟩] ∧
      DecoderHolds d' ((Qpack.DecoderState.initial 0 0).afterSection 0
        (.decoded 0 [⟨Qpack.ascii ":path", Qpack.ascii "/index.html", false⟩])) := by
  obtain ⟨st⟩ := start 0 octets ring scratch held 0#usize hm
  obtain ⟨out, ho, hs, hb⟩ := lines_start lines rows hl1 hl2
  obtain ⟨s1⟩ := decoded_of_spec st.d _ st.holds 0#u64 b1
    (small_wire _ _ (by decide)) out hs 0 _ (by rw [st.limits, st.excess]; exact b1_spec)
    (by rw [hb]; decide)
  exists st.d, out
  refine ⟨st.eq, ho, ?_⟩
  exists s1.r, s1.d', s1.out'
  exact ⟨s1.eq, s1.ricEq, s1.lines, s1.holds⟩

/-! ## Appendix B.2 to B.5: the dynamic table -/

def b2EncBytes : List U8 :=
  [0x3f#u8, 0xbd#u8, 0x01#u8,
   0xc0#u8, 0x0f#u8, 0x77#u8, 0x77#u8, 0x77#u8, 0x2e#u8, 0x65#u8, 0x78#u8, 0x61#u8, 0x6d#u8,
   0x70#u8, 0x6c#u8, 0x65#u8, 0x2e#u8, 0x63#u8, 0x6f#u8, 0x6d#u8,
   0xc1#u8, 0x0c#u8, 0x2f#u8, 0x73#u8, 0x61#u8, 0x6d#u8, 0x70#u8, 0x6c#u8, 0x65#u8, 0x2f#u8,
   0x70#u8, 0x61#u8, 0x74#u8, 0x68#u8]
def b2Enc : Slice U8 := wire b2EncBytes (by decide)
def b2SecBytes : List U8 := [0x03#u8, 0x81#u8, 0x10#u8, 0x11#u8]
def b2Sec : Slice U8 := wire b2SecBytes (by decide)
def b3EncBytes : List U8 :=
  [0x4a#u8, 0x63#u8, 0x75#u8, 0x73#u8, 0x74#u8, 0x6f#u8, 0x6d#u8, 0x2d#u8, 0x6b#u8, 0x65#u8,
   0x79#u8, 0x0c#u8, 0x63#u8, 0x75#u8, 0x73#u8, 0x74#u8, 0x6f#u8, 0x6d#u8, 0x2d#u8, 0x76#u8,
   0x61#u8, 0x6c#u8, 0x75#u8, 0x65#u8]
def b3Enc : Slice U8 := wire b3EncBytes (by decide)
def b4EncBytes : List U8 := [0x02#u8]
def b4Enc : Slice U8 := wire b4EncBytes (by decide)
def b4SecBytes : List U8 := [0x05#u8, 0x00#u8, 0x80#u8, 0xc1#u8, 0x81#u8]
def b4Sec : Slice U8 := wire b4SecBytes (by decide)
def b5EncBytes : List U8 :=
  [0x81#u8, 0x0d#u8, 0x63#u8, 0x75#u8, 0x73#u8, 0x74#u8, 0x6f#u8, 0x6d#u8, 0x2d#u8, 0x76#u8,
   0x61#u8, 0x6c#u8, 0x75#u8, 0x65#u8, 0x32#u8]
def b5Enc : Slice U8 := wire b5EncBytes (by decide)

def s0 : Qpack.DecoderState := Qpack.DecoderState.initial 220 0
def b2Lines : List Qpack.FieldLine :=
  [⟨Qpack.ascii ":authority", Qpack.ascii "www.example.com", false⟩,
   ⟨Qpack.ascii ":path", Qpack.ascii "/sample/path", false⟩]
def s2 : Qpack.DecoderState := (withTable s0 Qpack.b2Table).afterSection 4 (.decoded 2 b2Lines)
def b4Lines : List Qpack.FieldLine :=
  [⟨Qpack.ascii ":authority", Qpack.ascii "www.example.com", false⟩,
   ⟨Qpack.ascii ":path", Qpack.ascii "/", false⟩,
   ⟨Qpack.ascii "custom-key", Qpack.ascii "custom-value", false⟩]
def s5 : Qpack.DecoderState :=
  (withTable (withTable s2 Qpack.b3Table) Qpack.b4Table).afterSection 8 (.decoded 4 b4Lines)

theorem b2_enc_spec : Qpack.processEncoderStream (limitsOf lim) 220 {} (octs b2Enc.val) =
    .ok Qpack.b2Table [.setCapacity 220, .insertNameRef (.static 0) (Qpack.ascii "www.example.com"),
      .insertNameRef (.static 1) (Qpack.ascii "/sample/path")] [] := by
  rw [b2Enc, wire_octs]; decide +kernel

theorem b2_sec_spec : Qpack.decodeSection (limitsOf lim) (policyOf .Reject) (withTable s0 Qpack.b2Table)
    4 (octs b2Sec.val) = .decoded 2 b2Lines := by
  rw [b2Sec, wire_octs]; decide +kernel

theorem b3_enc_spec : Qpack.processEncoderStream (limitsOf lim) 220 Qpack.b2Table (octs b3Enc.val) =
    .ok Qpack.b3Table [.insertLiteral (Qpack.ascii "custom-key") (Qpack.ascii "custom-value")] [] := by
  rw [b3Enc, wire_octs]; decide +kernel

theorem b4_enc_spec : Qpack.processEncoderStream (limitsOf lim) 220 Qpack.b3Table (octs b4Enc.val) =
    .ok Qpack.b4Table [.duplicate 2] [] := by
  rw [b4Enc, wire_octs]; decide +kernel

theorem b4_sec_spec : Qpack.decodeSection (limitsOf lim) (policyOf .Reject)
    (withTable (withTable s2 Qpack.b3Table) Qpack.b4Table) 8 (octs b4Sec.val) = .decoded 4 b4Lines := by
  rw [b4Sec, wire_octs]; decide +kernel

theorem b5_enc_spec : Qpack.processEncoderStream (limitsOf lim) 220 Qpack.b4Table (octs b5Enc.val) =
    .ok Qpack.b5Table [.insertNameRef (.dynamic 1) (Qpack.ascii "custom-value2")] [] := by
  rw [b5Enc, wire_octs]; decide +kernel

/-- Appendix B.2 to B.5 on the translated decoder, from `Decoder::new` with a
maximum table capacity of 220: each encoder stream chunk is applied whole and
leaves the dynamic table of the RFC's figure (`b2Table` to `b5Table`, the
ring holding exactly those entries newest first, through `DecoderHolds`),
and each field section decodes into the RFC's field lines. -/
theorem appendix_b_witness (octets : O) (ring : R) (scratch : S) (held : H) (lines : LO)
    (rows : LL) (hm : Memory 220 octets ring scratch held) (hl1 : (lo.view lines).length = 4096)
    (hl2 : (ll.view rows).length = 128) :
    ∃ d0 out, decoder.Decoder.new so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m octets ring scratch held
        0#usize lim .Reject = ok (some d0) ∧
      decoder.Lines.new lo.r lo.m ll.r ll.m lines rows = ok (some out) ∧
    ∃ n1 d1, decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d0 b2Enc = ok (.Ok n1, d1) ∧
      b2EncBytes.length ≤ n1.val ∧ DecoderHolds d1 (withTable s0 Qpack.b2Table) ∧
    ∃ r2 d2 out2, decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d1 4#u64 b2Sec out = ok (.Decoded r2, d2, out2) ∧
      r2.val = 2 ∧ LinesHolds out2 b2Lines ∧ DecoderHolds d2 s2 ∧
    ∃ n3 d3, decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d2 b3Enc = ok (.Ok n3, d3) ∧
      b3EncBytes.length ≤ n3.val ∧ DecoderHolds d3 (withTable s2 Qpack.b3Table) ∧
    ∃ n4 d4, decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d3 b4Enc = ok (.Ok n4, d4) ∧
      b4EncBytes.length ≤ n4.val ∧
      DecoderHolds d4 (withTable (withTable s2 Qpack.b3Table) Qpack.b4Table) ∧
    ∃ r5 d5 out5, decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d4 8#u64 b4Sec out2 =
        ok (.Decoded r5, d5, out5) ∧ r5.val = 4 ∧ LinesHolds out5 b4Lines ∧ DecoderHolds d5 s5 ∧
    ∃ n6 d6, decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d5 b5Enc = ok (.Ok n6, d6) ∧
      b5EncBytes.length ≤ n6.val ∧ DecoderHolds d6 (withTable s5 Qpack.b5Table) := by
  obtain ⟨st0⟩ := start 220 octets ring scratch held 0#usize hm
  obtain ⟨out, ho, hs, hb⟩ := lines_start lines rows hl1 hl2
  obtain ⟨e1⟩ := stream_of_spec st0.d _ st0.holds b2Enc
    (small_wire _ _ (by decide)) (by simp only [b2Enc, wire_length]; decide) Qpack.b2Table _
    (by rw [st0.limits]; exact b2_enc_spec)
  have hn1 := e1.consumed; simp only [b2Enc, wire_length] at hn1
  obtain ⟨d2s⟩ := decoded_of_spec e1.d' _ e1.holds 4#u64 b2Sec
    (small_wire _ _ (by decide)) out hs 2 b2Lines
    (by rw [e1.limits, st0.limits, e1.excess, st0.excess]; exact b2_sec_spec) (by rw [hb]; decide)
  obtain ⟨e3⟩ := stream_of_spec d2s.d' _ d2s.holds b3Enc
    (small_wire _ _ (by decide)) (by simp only [b3Enc, wire_length]; decide) Qpack.b3Table _
    (by rw [d2s.limits, e1.limits, st0.limits]; exact b3_enc_spec)
  have hn3 := e3.consumed; simp only [b3Enc, wire_length] at hn3
  obtain ⟨e4⟩ := stream_of_spec e3.d' _ e3.holds b4Enc
    (small_wire _ _ (by decide)) (by simp only [b4Enc, wire_length]; decide) Qpack.b4Table _
    (by rw [e3.limits, d2s.limits, e1.limits, st0.limits]; exact b4_enc_spec)
  have hn4 := e4.consumed; simp only [b4Enc, wire_length] at hn4
  obtain ⟨d5s⟩ := decoded_of_spec e4.d' _ e4.holds 8#u64 b4Sec
    (small_wire _ _ (by decide)) d2s.out' d2s.lines.storage 4 b4Lines
    (by rw [e4.limits, e3.limits, d2s.limits, e1.limits, st0.limits, e4.excess, e3.excess, d2s.excess, e1.excess, st0.excess]; exact b4_sec_spec)
    (by rw [d2s.budget, hb]; decide)
  obtain ⟨e6⟩ := stream_of_spec d5s.d' _ d5s.holds b5Enc
    (small_wire _ _ (by decide)) (by simp only [b5Enc, wire_length]; decide) Qpack.b5Table _
    (by rw [d5s.limits, e4.limits, e3.limits, d2s.limits, e1.limits, st0.limits]; exact b5_enc_spec)
  have hn6 := e6.consumed; simp only [b5Enc, wire_length] at hn6
  exists st0.d, out
  refine ⟨st0.eq, ho, ?_⟩
  exists e1.n, e1.d'
  refine ⟨e1.eq, hn1, e1.holds, ?_⟩
  exists d2s.r, d2s.d', d2s.out'
  refine ⟨d2s.eq, d2s.ricEq, d2s.lines, ?_⟩
  refine ⟨d2s.holds, ?_⟩
  exists e3.n, e3.d'
  refine ⟨e3.eq, hn3, e3.holds, ?_⟩
  exists e4.n, e4.d'
  refine ⟨e4.eq, hn4, e4.holds, ?_⟩
  exists d5s.r, d5s.d', d5s.out'
  refine ⟨d5s.eq, d5s.ricEq, d5s.lines, ?_⟩
  refine ⟨d5s.holds, ?_⟩
  exists e6.n, e6.d'
  exact ⟨e6.eq, hn6, e6.holds⟩

/-! ## Rejected sections and instructions -/

/-- The prefix a section reads to, as a function. -/
def prefixOf (lim : Qpack.Limits) (st : Qpack.DecoderState) : Qpack.Bytes → Option (Nat × Nat × Qpack.Bytes)
  | [] => none
  | b0 :: r0 =>
    match Qpack.readInt lim .requiredInsertCount 8 b0 r0 with
    | .ok (enc, b1 :: r2) =>
      match Qpack.decodeRequiredInsertCount st.maxTableCapacity st.table.insertCount enc with
      | some ric =>
        match Qpack.readInt lim .deltaBase 7 b1 r2 with
        | .ok (delta, rest) => (Qpack.decodeBase ric (b1.toNat ≥ 0x80) delta).map (ric, ·, rest)
        | .error _ => none
      | none => none
    | _ => none

theorem prefixOf_of {lim : Qpack.Limits} {st : Qpack.DecoderState} {bytes : Qpack.Bytes}
    {ric base here : Nat} (h : PrefixRead lim st bytes ric base here) :
    prefixOf lim st bytes = some (ric, base, bytes.drop here) := by
  conv_lhs => rw [h.split]
  simp only [prefixOf, h.readRic, h.decRic, h.readDelta, h.decBase, Option.map_some]

/-- The first representation after a prefix fails to parse or to resolve. -/
theorem first_of (lim : Qpack.Limits) (st : Qpack.DecoderState) (bytes : Qpack.Bytes)
    (h : ∀ ric base rest, prefixOf lim st bytes = some (ric, base, rest) →
      ∀ rep rest2, Qpack.parseRep lim rest = .ok (rep, rest2) →
        ∀ line a, Qpack.resolveRep st.table ric base rep ≠ .ok (line, a)) :
    ∀ ric base here, PrefixRead lim st bytes ric base here →
      ∀ rep rest, Qpack.parseRep lim (bytes.drop here) = .ok (rep, rest) →
        ∀ line a, Qpack.resolveRep st.table ric base rep ≠ .ok (line, a) :=
  fun ric base _ hp => h ric base _ (prefixOf_of hp)

/-- An index past the table: after B.2, Required Insert Count 2, Base 2,
relative index 2 names absolute index -1 (RFC 9204 3.2.5). -/
def pastBytes : List U8 := [0x03#u8, 0x00#u8, 0x82#u8]
def past : Slice U8 := wire pastBytes (by decide)

theorem past_witness (d : decoder.Decoder O R S H) (hd : DecoderHolds d (withTable s0 Qpack.b2Table))
    (hl : d.limits = lim) (hx : d.excess = .Reject) (out : decoder.Lines LO LL) (hs : Storage out) :
    ∃ s d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d 0#u64 past out = ok (.Failed s, d', out') ∧
      scopeError s = Qpack.dfEither := by
  have hspec : Qpack.decodeSection (limitsOf lim) (policyOf .Reject) (withTable s0 Qpack.b2Table) 0
      (octs past.val) = .error Qpack.dfEither := by rw [past, wire_octs]; decide +kernel
  obtain ⟨fs⟩ := failed_of_spec d (withTable s0 Qpack.b2Table) hd 0#u64 past
    (small_wire _ _ (by decide)) out hs Qpack.dfEither (by rw [hl, hx]; exact hspec)
    (by
      rw [hl]
      apply first_of
      intro ric base rest hp rep rest2 hr line a
      have hc : prefixOf (limitsOf lim) (withTable s0 Qpack.b2Table) (octs past.val) =
          some (2, 2, [0x82]) := by rw [past, wire_octs]; decide +kernel
      rw [hc] at hp
      injection hp with hp; injection hp with h1 hp; injection hp with h2 h3
      subst h1 h2 h3
      have hc2 : Qpack.parseRep (limitsOf lim) [0x82] = .ok (.indexed (.relative 2), []) := by
        rfl
      rw [hc2] at hr; injection hr with hr; injection hr with hr1 hr2; subst hr1
      have hc3 : Qpack.resolveRep (withTable s0 Qpack.b2Table).table 2 2 (.indexed (.relative 2)) =
          .error Qpack.dfEither := by rfl
      rw [hc3]; intro h; cases h)
  exists fs.s, fs.d', fs.out'
  exact ⟨fs.eq, fs.scope⟩

/-- Huffman data that decodes to EOS (RFC 7541 5.2): `:path` with a value of
four octets of ones. -/
def eosBytes : List U8 := [0x00#u8, 0x00#u8, 0x51#u8, 0x84#u8, 0xff#u8, 0xff#u8, 0xff#u8, 0xff#u8]
def eos : Slice U8 := wire eosBytes (by decide)

/-- An integer past 62 bits: a static index with ten continuation octets. -/
def bigBytes : List U8 :=
  [0x00#u8, 0x00#u8, 0xff#u8, 0x80#u8, 0x80#u8, 0x80#u8, 0x80#u8, 0x80#u8, 0x80#u8, 0x80#u8,
   0x80#u8, 0x80#u8, 0x01#u8]
def big : Slice U8 := wire bigBytes (by decide)

/-- A Required Insert Count no encoder could send: 13 is above 2 * MaxEntries
= 12 for a maximum of 220 (RFC 9204 4.5.1.1). -/
def ricBytes : List U8 := [0x0d#u8, 0x00#u8]
def ricHigh : Slice U8 := wire ricBytes (by decide)

theorem fresh_rejections (octets : O) (ring : R) (scratch : S) (held : H)
    (hm : Memory 220 octets ring scratch held) :
    ∃ d, decoder.Decoder.new so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m octets ring scratch held
        0#usize lim .Reject = ok (some d) ∧
    ∀ out, Storage out →
      (∃ s d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d 0#u64 eos out = ok (.Failed s, d', out') ∧
        scopeError s = Qpack.dfEither) ∧
      (∃ s d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d 0#u64 big out = ok (.Failed s, d', out') ∧
        scopeError s = ⟨.decompressionFailed, .stream⟩) ∧
      (∃ s d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d 0#u64 ricHigh out = ok (.Failed s, d', out') ∧
        scopeError s = Qpack.dfConnection) := by
  obtain ⟨st⟩ := start 220 octets ring scratch held 0#usize hm
  refine ⟨st.d, st.eq, fun out hs => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨fs⟩ := failed_of_spec st.d _ st.holds 0#u64 eos
      (small_wire _ _ (by decide)) out hs Qpack.dfEither
      (by rw [st.limits, st.excess, eos, wire_octs]; decide +kernel)
      (by
        rw [st.limits]
        apply first_of
        intro ric base rest hp rep rest2 hr
        have hc : prefixOf (limitsOf lim) (Qpack.DecoderState.initial 220 (0#usize).val) (octs eos.val) =
            some (0, 0, [0x51, 0x84, 0xff, 0xff, 0xff, 0xff]) := by rw [eos, wire_octs]; decide +kernel
        rw [hc] at hp
        injection hp with hp; injection hp with h1 hp; injection hp with h2 h3
        subst h3
        have hc2 : (Qpack.parseRep (limitsOf lim) [0x51, 0x84, 0xff, 0xff, 0xff, 0xff]).toOption =
            none := by decide +kernel
        rw [hr] at hc2; cases hc2)
    exists fs.s, fs.d', fs.out'
    exact ⟨fs.eq, fs.scope⟩
  · obtain ⟨fs⟩ := failed_of_spec st.d _ st.holds 0#u64 big
      (small_wire _ _ (by decide)) out hs ⟨.decompressionFailed, .stream⟩
      (by rw [st.limits, st.excess, big, wire_octs]; decide +kernel)
      (by
        rw [st.limits]
        apply first_of
        intro ric base rest hp rep rest2 hr
        have hc : prefixOf (limitsOf lim) (Qpack.DecoderState.initial 220 (0#usize).val) (octs big.val) =
            some (0, 0, [0xff, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]) := by
          rw [big, wire_octs]; decide +kernel
        rw [hc] at hp
        injection hp with hp; injection hp with h1 hp; injection hp with h2 h3
        subst h3
        have hc2 : (Qpack.parseRep (limitsOf lim)
            [0xff, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]).toOption = none := by
          decide +kernel
        rw [hr] at hc2; cases hc2)
    exists fs.s, fs.d', fs.out'
    exact ⟨fs.eq, fs.scope⟩
  · obtain ⟨fs⟩ := failed_of_spec st.d _ st.holds 0#u64 ricHigh
      (small_wire _ _ (by decide)) out hs Qpack.dfConnection
      (by rw [st.limits, st.excess, ricHigh, wire_octs]; decide +kernel)
      (by
        rw [st.limits]
        apply first_of
        intro ric base rest hp
        have hc : prefixOf (limitsOf lim) (Qpack.DecoderState.initial 220 (0#usize).val) (octs ricHigh.val) =
            none := by rw [ricHigh, wire_octs]; decide +kernel
        rw [hc] at hp; cases hp)
    exists fs.s, fs.d', fs.out'
    exact ⟨fs.eq, fs.scope⟩

/-- A capacity above the maximum (RFC 9204 4.3.1): Set Dynamic Table Capacity
220 to a decoder that advertised 100. -/
def capBytes : List U8 := [0x3f#u8, 0xbd#u8, 0x01#u8]
def cap : Slice U8 := wire capBytes (by decide)

theorem capacity_witness (octets : O) (ring : R) (scratch : S) (held : H)
    (hm : Memory 100 octets ring scratch held) :
    ∃ d, decoder.Decoder.new so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m octets ring scratch held
        0#usize lim .Reject = ok (some d) ∧
      ∃ d' x, decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d cap = ok (.Err x, d') := by
  obtain ⟨st⟩ := start 100 octets ring scratch held 0#usize hm
  refine ⟨st.d, st.eq, ?_⟩
  exact stream_error_of_spec st.d _ st.holds cap (small_wire _ _ (by decide))
    (by simp only [cap, wire_length]; decide) Qpack.encoderStreamError
    (by rw [st.limits, cap, wire_octs]; decide +kernel)

end QpackWitnesses
