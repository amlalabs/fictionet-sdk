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
def lim : decoder.Limits := ⟨9#usize, 4096#u64⟩

theorem lim_valid : Valid lim := by
  refine ⟨by decide, ?_⟩
  have := usize_big
  show 9 + 2 ≤ Usize.max
  omega

/-- A slice of the given octets. -/
def wire (l : List U8) (h : l.length ≤ 2 ^ 32 - 1) : Slice U8 :=
  Slice.from l (by have := usize_big; omega)


/-! ## From the law to outcomes -/

theorem exceeds_first {lim : Qpack.Limits} {t : Qpack.DynTable} {ric base budget : Nat}
    {bytes : Qpack.Bytes} (h : Exceeds lim t ric base budget bytes) :
    ∃ rep rest line a, Qpack.parseRep lim bytes = .ok (rep, rest) ∧
      Qpack.resolveRep t ric base rep = .ok (line, a) := by
  cases h with
  | here hp hr _ => exact ⟨_, _, _, _, hp, hr⟩
  | next hp hr _ _ => exact ⟨_, _, _, _, hp, hr⟩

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

/-- A section the spec decodes, into lines that fit the arena, the
translated decoder decodes into the same lines, ending in the spec's state. -/
theorem decoded_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) (sec : Slice U8) (hb : 2 * sec.val.length ≤ Usize.max) (out : decoder.Lines LO LL)
    (hs : Storage out) (ric : Nat) (L : List Qpack.FieldLine)
    (hspec : Qpack.decodeSection (limitsOf d.limits) (policyOf d.excess) st stream.val (octs sec.val) =
      .decoded ric L)
    (fits : linesSize L ≤ out.budget.val) :
    ∃ r d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d stream sec out = ok (.Decoded r, d', out') ∧
      d'.limits = d.limits ∧ d'.excess = d.excess ∧ out'.budget = out.budget ∧
      r.val = ric ∧ LinesHolds out' L ∧ DecoderHolds d' (st.afterSection stream.val (.decoded ric L)) := by
  obtain ⟨o, d', out', h, hlx, hbud, ls, hls, hso, hst⟩ := decode_law d st hd stream sec hb out hs
  cases o with
  | Blocked a b c => simp only [SectionOutcome] at hso; rw [hspec] at hso; cases hso
  | Decoded r =>
    obtain ⟨hso, -⟩ := hso
    rw [hspec] at hso
    injection hso with h1 h2
    subst h2
    refine ⟨r, d', out', h, hlx.1, hlx.2, hbud, h1.symm, hls, ?_⟩
    rw [h1]; exact hst
  | Failed s => simp only [SectionOutcome] at hso; rw [hspec] at hso; cases hso
  | TooLarge =>
    obtain ⟨r, b, here, hdb, hx, -⟩ := hso
    rw [hspec] at hdb
    obtain ⟨need, hl⟩ := decodeBody_lines hdb.symm
    have := exceeds_size hl hx
    omega
  | Full => obtain ⟨⟨b, hb2⟩, -⟩ := hso; rw [hspec] at hb2; cases hb2

/-- A section the spec holds, the translated decoder holds, when it has room. -/
theorem blocked_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) (sec : Slice U8) (hb : 2 * sec.val.length ≤ Usize.max) (out : decoder.Lines LO LL)
    (hs : Storage out) (b : Qpack.BlockedSection)
    (hspec : Qpack.decodeSection (limitsOf d.limits) (policyOf d.excess) st stream.val (octs sec.val) =
      .blocked b)
    (room : st.blocked.length < (sh.view d.held).length) :
    ∃ r base here d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d stream sec out =
        ok (.Blocked r base here, d', out') ∧
      d'.limits = d.limits ∧ d'.excess = d.excess ∧
      b = ⟨stream.val, r.val, base.val, (octs sec.val).drop here.val⟩ ∧
      DecoderHolds d' (st.afterSection stream.val (.blocked b)) := by
  obtain ⟨o, d', out', h, hlx, -, ls, hls, hso, hst⟩ := decode_law d st hd stream sec hb out hs
  cases o with
  | Blocked r base here =>
    simp only [SectionOutcome] at hso; rw [hspec] at hso
    injection hso with h1
    subst h1
    exact ⟨r, base, here, d', out', h, hlx.1, hlx.2, rfl, hst⟩
  | Decoded r => obtain ⟨hso, -⟩ := hso; rw [hspec] at hso; cases hso
  | Failed s => simp only [SectionOutcome] at hso; rw [hspec] at hso; cases hso
  | TooLarge =>
    obtain ⟨r, b2, here, hdb, -, -⟩ := hso
    rw [hspec] at hdb
    simp only [Qpack.decodeBody] at hdb
    split at hdb
    · cases hdb
    · split at hdb <;> cases hdb
  | Full => obtain ⟨-, hfull⟩ := hso; omega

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
    ∃ s d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d stream sec out = ok (.Failed s, d', out') ∧
      d'.limits = d.limits ∧ d'.excess = d.excess ∧ scopeError s = e ∧ DecoderHolds d' st := by
  obtain ⟨o, d', out', h, hlx, -, ls, hls, hso, hst⟩ := decode_law d st hd stream sec hb out hs
  cases o with
  | Blocked r base here => simp only [SectionOutcome] at hso; rw [hspec] at hso; cases hso
  | Decoded r => obtain ⟨hso, -⟩ := hso; rw [hspec] at hso; cases hso
  | Failed s =>
    simp only [SectionOutcome] at hso; rw [hspec] at hso
    injection hso with h1
    exact ⟨s, d', out', h, hlx.1, hlx.2, h1.symm, hst⟩
  | TooLarge =>
    obtain ⟨r, b2, here, -, hx, hpre⟩ := hso
    obtain ⟨rep, rest, line, a, hp, hr⟩ := exceeds_first hx
    exact absurd hr (first r b2 here hpre rep rest hp line a)
  | Full => obtain ⟨⟨b, hb2⟩, -⟩ := hso; rw [hspec] at hb2; cases hb2

/-- The encoder stream the spec applies whole, the translated decoder
applies whole, into the spec's table. -/
theorem stream_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (bytes : Slice U8) (hb : 2 * bytes.val.length ≤ Usize.max)
    (hcount : st.table.insertCount + bytes.val.length < insertedMax)
    (t : Qpack.DynTable) (applied : List Qpack.EncoderInstr)
    (hspec : Qpack.processEncoderStream (limitsOf d.limits) st.maxTableCapacity st.table
      (octs bytes.val) = .ok t applied []) :
    ∃ n d', decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes = ok (.Ok n, d') ∧
      d'.limits = d.limits ∧ d'.excess = d.excess ∧
      bytes.val.length ≤ n.val ∧ DecoderHolds d' (withTable st t) := by
  obtain ⟨r, d', h, hl, hx, hv⟩ := encoder_stream_spec d st hd bytes hb hcount
  cases r with
  | Ok n =>
    obtain ⟨t', ap, hp, hh⟩ := hv
    rw [hspec] at hp
    injection hp with h1 h2 h3
    subst h1
    have : (bytes.val.drop n.val).length = 0 := by
      have := congrArg List.length h3; simpa [octs] using this.symm
    exact ⟨n, d', h, hl, hx, by simp at this; omega, hh⟩
  | Err x => simp only at hv; rw [hspec] at hv; cases hv

/-- The encoder stream the spec rejects, the translated decoder rejects. -/
theorem stream_error_of_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (hd : DecoderHolds d st) (bytes : Slice U8) (hb : 2 * bytes.val.length ≤ Usize.max)
    (hcount : st.table.insertCount + bytes.val.length < insertedMax) (e : Qpack.QpackError)
    (hspec : Qpack.processEncoderStream (limitsOf d.limits) st.maxTableCapacity st.table
      (octs bytes.val) = .error e) :
    ∃ d' x, decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d bytes = ok (.Err x, d') := by
  obtain ⟨r, d', h, hl, hx, hv⟩ := encoder_stream_spec d st hd bytes hb hcount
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

theorem start (cap : Nat) (octets : O) (ring : R) (scratch : S) (held : H) (blocked : Usize)
    (hm : Memory cap octets ring scratch held) :
    ∃ d, decoder.Decoder.new so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m octets ring scratch held
        blocked lim .Reject = ok (some d) ∧ d.limits = lim ∧
      d.excess = .Reject ∧ (sh.view d.held).length = 8 ∧
      DecoderHolds d (Qpack.DecoderState.initial cap blocked.val) := by
  have := usize_big
  obtain ⟨h1, h2, h3, h4⟩ := hm
  obtain ⟨r, h, hr⟩ := new_spec octets ring scratch held blocked lim .Reject (by rw [h2, h1])
    (by rw [h3, h1]) (by rw [h4]; omega)
  cases r with
  | none => exact absurd lim_valid hr
  | some d =>
    obtain ⟨hl, hx, hh, hd⟩ := hr
    rw [h1] at hd
    exact ⟨d, h, hl, hx, by rw [hh, h4], hd⟩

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
  obtain ⟨d, hn, hl, hx, -, hd⟩ := start 0 octets ring scratch held 0#usize hm
  obtain ⟨out, ho, hs, hb⟩ := lines_start lines rows hl1 hl2
  obtain ⟨r, d', out', h, -, -, -, hr, hls, hd'⟩ := decoded_of_spec d _ hd 0#u64 b1
    (small_wire _ _ (by decide)) out hs 0 _ (by rw [hl, hx]; exact b1_spec)
    (by rw [hb]; decide)
  exact ⟨d, out, hn, ho, r, d', out', h, hr, hls, hd'⟩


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
  obtain ⟨d0, hn, hl0, hx0, -, hd0⟩ := start 220 octets ring scratch held 0#usize hm
  obtain ⟨out, ho, hs, hb⟩ := lines_start lines rows hl1 hl2
  refine ⟨d0, out, hn, ho, ?_⟩
  obtain ⟨n1, d1, h1, hl1, hx1, hn1, hd1⟩ := stream_of_spec d0 _ hd0 b2Enc
    (small_wire _ _ (by decide)) (by simp only [b2Enc, wire_length]; decide) Qpack.b2Table _
    (by rw [hl0]; exact b2_enc_spec)
  simp only [b2Enc, wire_length] at hn1
  refine ⟨n1, d1, h1, hn1, hd1, ?_⟩
  obtain ⟨r2, d2, out2, h2, hl2, hx2, hb2, hr2, hls2, hd2⟩ := decoded_of_spec d1 _ hd1 4#u64 b2Sec
    (small_wire _ _ (by decide)) out hs 2 b2Lines
    (by rw [hl1, hl0, hx1, hx0]; exact b2_sec_spec) (by rw [hb]; decide)
  refine ⟨r2, d2, out2, h2, hr2, hls2, hd2, ?_⟩
  obtain ⟨n3, d3, h3, hl3, hx3, hn3, hd3⟩ := stream_of_spec d2 _ hd2 b3Enc
    (small_wire _ _ (by decide)) (by simp only [b3Enc, wire_length]; decide) Qpack.b3Table _
    (by rw [hl2, hl1, hl0]; exact b3_enc_spec)
  simp only [b3Enc, wire_length] at hn3
  refine ⟨n3, d3, h3, hn3, hd3, ?_⟩
  obtain ⟨n4, d4, h4, hl4, hx4, hn4, hd4⟩ := stream_of_spec d3 _ hd3 b4Enc
    (small_wire _ _ (by decide)) (by simp only [b4Enc, wire_length]; decide) Qpack.b4Table _
    (by rw [hl3, hl2, hl1, hl0]; exact b4_enc_spec)
  simp only [b4Enc, wire_length] at hn4
  refine ⟨n4, d4, h4, hn4, hd4, ?_⟩
  obtain ⟨r5, d5, out5, h5, hl5, hx5, -, hr5, hls5, hd5⟩ := decoded_of_spec d4 _ hd4 8#u64 b4Sec
    (small_wire _ _ (by decide)) out2 hls2.storage 4 b4Lines
    (by rw [hl4, hl3, hl2, hl1, hl0, hx4, hx3, hx2, hx1, hx0]; exact b4_sec_spec)
    (by rw [hb2, hb]; decide)
  refine ⟨r5, d5, out5, h5, hr5, hls5, hd5, ?_⟩
  obtain ⟨n6, d6, h6, -, -, hn6, hd6⟩ := stream_of_spec d5 _ hd5 b5Enc
    (small_wire _ _ (by decide)) (by simp only [b5Enc, wire_length]; decide) Qpack.b5Table _
    (by rw [hl5, hl4, hl3, hl2, hl1, hl0]; exact b5_enc_spec)
  simp only [b5Enc, wire_length] at hn6
  exact ⟨n6, d6, h6, hn6, hd6⟩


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
  obtain ⟨b0, r0, enc, b1, r2, delta, hb, h1, h2, h3, h4⟩ := h
  rw [hb] at h3 ⊢
  simp only [prefixOf, h1, h2, h3, h4, Option.map_some]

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
  obtain ⟨s, d', out', h, -, -, hs2, -⟩ := failed_of_spec d (withTable s0 Qpack.b2Table) hd 0#u64 past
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
  exact ⟨s, d', out', h, hs2⟩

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
  obtain ⟨d, hn, hl, hx, -, hd⟩ := start 220 octets ring scratch held 0#usize hm
  refine ⟨d, hn, fun out hs => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨s, d', out', h, -, -, hs2, -⟩ := failed_of_spec d _ hd 0#u64 eos
      (small_wire _ _ (by decide)) out hs Qpack.dfEither
      (by rw [hl, hx, eos, wire_octs]; decide +kernel)
      (by
        rw [hl]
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
    exact ⟨s, d', out', h, hs2⟩
  · obtain ⟨s, d', out', h, -, -, hs2, -⟩ := failed_of_spec d _ hd 0#u64 big
      (small_wire _ _ (by decide)) out hs ⟨.decompressionFailed, .stream⟩
      (by rw [hl, hx, big, wire_octs]; decide +kernel)
      (by
        rw [hl]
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
    exact ⟨s, d', out', h, hs2⟩
  · obtain ⟨s, d', out', h, -, -, hs2, -⟩ := failed_of_spec d _ hd 0#u64 ricHigh
      (small_wire _ _ (by decide)) out hs Qpack.dfConnection
      (by rw [hl, hx, ricHigh, wire_octs]; decide +kernel)
      (by
        rw [hl]
        apply first_of
        intro ric base rest hp
        have hc : prefixOf (limitsOf lim) (Qpack.DecoderState.initial 220 (0#usize).val) (octs ricHigh.val) =
            none := by rw [ricHigh, wire_octs]; decide +kernel
        rw [hc] at hp; cases hp)
    exact ⟨s, d', out', h, hs2⟩

/-- A capacity above the maximum (RFC 9204 4.3.1): Set Dynamic Table Capacity
220 to a decoder that advertised 100. -/
def capBytes : List U8 := [0x3f#u8, 0xbd#u8, 0x01#u8]
def cap : Slice U8 := wire capBytes (by decide)

theorem capacity_witness (octets : O) (ring : R) (scratch : S) (held : H)
    (hm : Memory 100 octets ring scratch held) :
    ∃ d, decoder.Decoder.new so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m octets ring scratch held
        0#usize lim .Reject = ok (some d) ∧
      ∃ d' x, decoder.Decoder.encoder_stream so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d cap = ok (.Err x, d') := by
  obtain ⟨d, hn, hl, -, -, hd⟩ := start 100 octets ring scratch held 0#usize hm
  refine ⟨d, hn, ?_⟩
  exact stream_error_of_spec d _ hd cap (small_wire _ _ (by decide))
    (by simp only [cap, wire_length]; decide) Qpack.encoderStreamError
    (by rw [hl, cap, wire_octs]; decide +kernel)

end QpackWitnesses
