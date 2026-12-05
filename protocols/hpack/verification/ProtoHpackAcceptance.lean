import RfcAcceptance
import HpackProofs.Top.Top
import HpackProofs.Lemmas.Encode
import HpackProofs.Top.EncoderRfc
import HuffmanProofs.Lemmas.Facts

/-! # RFC acceptance of the HPACK decoder

The top theorem of `HpackRefines/Top.lean` against `HpackProtoSpec` and
`HpackDecodeSpec` (RFC 7541 Sections 2 to 6). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_hpack
open HpackRefines

/-- Integer limits of 2^20 in value and 8 octets for every use. -/
def exampleBound : decoder.Bound := decoder.Bound.mk 1048576#u64 8#usize
def exampleLimits : decoder.Limits :=
  decoder.Limits.mk exampleBound exampleBound exampleBound exampleBound

/-- C.4.1: the block `82` decodes (strict) from the initial context. -/
theorem c41_decodes (L : Hpack.Limits) (n : Nat) (hv : 2 ≤ L.maxValue .fieldIndex)
    (hk : 1 ≤ L.maxOctets .fieldIndex) :
    ∃ hs c', Hpack.Decodes L true (Hpack.Ctx.initial n) [0x82] hs c' := by
  exists [Hpack.Decoded.mk (Hpack.Field.mk (Hpack.ascii ":method") (Hpack.ascii "GET")) false],
    Hpack.Ctx.initial n
  exists [.indexed 2]
  refine ⟨?_, fun _ => ⟨by refine ⟨[], [.indexed 2], ?_⟩; exact ⟨rfl, by simp, by simp [Hpack.Rep.isSizeUpdate]⟩, trivial⟩, ?_⟩
  · refine ⟨[0x82], [], ?_⟩
    exact ⟨rfl, ⟨by decide, by decide, hv, hk⟩, rfl⟩
  · exact ⟨Hpack.Ctx.initial n, rfl, rfl⟩

/-- The table's memory in the witness: arrays of 4096 octets and of the 129
rows `layout` gives for them. -/
def exOctets : Array U8 4096#usize := Array.repeat 4096#usize 0#u8
def exRows : Array table.Row 129#usize := Array.repeat 129#usize emptyRow

theorem exRows_length : ((Store.array table.Row 129#usize).view exRows).length =
    ((Store.array U8 4096#usize).view exOctets).length / 32 + 1 := by
  rw [Store.array_length, Store.array_length]; rfl

theorem exRoom : (4096#usize).val ≤ ((Store.array U8 4096#usize).view exOctets).length :=
  Nat.le_of_eq (Store.array_length exOctets).symm

#rfc_acceptance decoder_rfc
  (witness := by
    exists Array U8 4096#usize, Array table.Row 129#usize,
      (Store.array U8 4096#usize).r, (Store.array U8 4096#usize).m,
      (Store.array U8 4096#usize).view, (Store.array U8 4096#usize).as_ref,
      (Store.array U8 4096#usize).as_mut, (Store.array table.Row 129#usize).r,
      (Store.array table.Row 129#usize).m, (Store.array table.Row 129#usize).view,
      (Store.array table.Row 129#usize).as_ref, (Store.array table.Row 129#usize).as_mut,
      exOctets, exRows, exRows_length, 4096#usize, exampleLimits, exRoom, (by decide))
  (mutant decoder.Decoder.decode := fun _ _ _ _ d _ out => ok (.Err .Compression, d, out))
  (refutes := fun claim => by
    have hc := claim (Store.array U8 4096#usize).r (Store.array U8 4096#usize).m
        (Store.array U8 4096#usize).view (Store.array U8 4096#usize).as_ref
        (Store.array U8 4096#usize).as_mut (Store.array table.Row 129#usize).r
        (Store.array table.Row 129#usize).m (Store.array table.Row 129#usize).view
        (Store.array table.Row 129#usize).as_ref (Store.array table.Row 129#usize).as_mut
        exOctets exRows exRows_length 4096#usize exampleLimits exRoom (by decide)
    casesm* ∃ _, _
    casesm* _ ∧ _
    rename_i Rel F hnew hwb _ hdec
    obtain ⟨d, -, hR⟩ := hnew
    obtain ⟨out, -, hF, -⟩ := hwb 1000#usize
    have hd := hdec d _ hR (Slice.from [0x82#u8] (by scalar_tac)) out hF
    casesm* ∃ _, _
    casesm* _ ∧ _
    rename_i r d' out' h _ hbud hm
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    apply hm
    have hb : ((Slice.from [0x82#u8] (by scalar_tac)).val.map fun b => UInt8.ofNat b.val) =
        [0x82] := by simp only [Slice.from]; rfl
    rw [hb]
    exact c41_decodes _ _ (by decide) (by decide))
  (pin := 11631238734801864987)

/-- The literal `a`: a one-octet raw string, as a span of the input `61`. -/
def exampleLiteral : hpack.Literal :=
  hpack.Literal.mk (fictionet_codec.parse.Span.mk 0#usize 1#usize) false

def exampleInput : Slice U8 := Slice.from [0x61#u8] (by scalar_tac)

theorem exampleSpan :
    fictionet_codec.parse.Span.of exampleLiteral.value exampleInput = ok (some exampleInput) :=
  rfl

#rfc_acceptance encode_rfc
  (witness := ⟨.Indexed 2#u64, exampleInput, trivial⟩)
  (mutant hpack.Representation.emitter := fun _ _ => ok (.Err .Index))
  (refutes := fun claim => by
    obtain ⟨p, W, he, -⟩ := (claim (.Indexed 2#u64) exampleInput).2 (by decide)
    simp at he)
  (pin := 9161852245253202052)

/-- The literal emitter without the Huffman check: it writes any span with
the `H` flag the literal carries. -/
def uncheckedEmitter (l : hpack.Literal) (input : Slice U8) :
    Result (core.result.Result (fictionet_codec.parse.Seq
      fictionet_proto_prefix_int.prefix_int.PutInteger fictionet_proto_huffman.huffman.Body)
      hpack.Error) :=
  fictionet_codec.parse.Span.of l.value input >>= fun
    | none => ok (.Err .Text)
    | some d => fictionet_proto_prefix_int.prefix_int.PutInteger.new 7#u8
        (if l.huffman then 128#u8 else 0#u8) (UScalar.cast .U64 (Slice.len d)) >>= fun
      | .Ok q => ok (.Ok (fictionet_codec.parse.Seq.mk q
          (.Plain (fictionet_codec.emit.PutBytes.mk d)) false false false))
      | .Err _ => ok (.Err .Integer)

/-- Four octets of ones, marked Huffman coded: EOS and two more ones. -/
def eosLiteral : hpack.Literal :=
  hpack.Literal.mk (fictionet_codec.parse.Span.mk 0#usize 4#usize) true

def eosInput : Slice U8 := Slice.from [0xff#u8, 0xff#u8, 0xff#u8, 0xff#u8] (by scalar_tac)

theorem eosSpan :
    fictionet_codec.parse.Span.of eosLiteral.value eosInput = ok (some eosInput) :=
  rfl

theorem uncheckedEmitter_eos : ∃ s, uncheckedEmitter eosLiteral eosInput = ok (.Ok s) := by
  obtain ⟨q, hq, -⟩ := (PrefixIntRefines.encode_refines HpackRefines.N7 7#u8 rfl 128#u8
    (UScalar.cast .U64 (Slice.len eosInput))).2 (by decide)
  refine ⟨fictionet_codec.parse.Seq.mk q (.Plain (fictionet_codec.emit.PutBytes.mk eosInput))
    false false false, ?_⟩
  simp only [uncheckedEmitter, eosSpan, bind_tc_ok]
  show fictionet_proto_prefix_int.prefix_int.PutInteger.new 7#u8 128#u8
    (UScalar.cast .U64 (Slice.len eosInput)) >>= _ = _
  rw [hq, bind_tc_ok]

/-- `ff ff ff ff` is no Huffman code: its bits start with EOS. -/
theorem eos_no_string (s : List UInt8) :
    ¬ Hpack.HuffDecodes (eosInput.val.map fun b => UInt8.ofNat b.val) s :=
  Fictionet.Spec.Huffman.Facts.eos_not_decodes (out := []) [] [true, true] (by decide +kernel)

#rfc_acceptance literal_encode_rfc
  (witness := by
    exists exampleLiteral, exampleInput, exampleInput, exampleSpan)
  (mutant hpack.Literal.emitter := uncheckedEmitter)
  (refutes := fun claim => by
    obtain ⟨r, he, hr⟩ := claim eosLiteral eosInput eosInput eosSpan
    obtain ⟨s, hs⟩ := uncheckedEmitter_eos
    rw [hs, ok.injEq] at he
    subst he
    obtain ⟨-, -, hcodes, -⟩ := hr
    obtain ⟨str, hstr⟩ := hcodes rfl
    exact eos_no_string str hstr)
  (pin := 288343598624129109)

#rfc_acceptance integer_octets_rfc
  (witness := ⟨exampleInput, trivial⟩)
  (mutant hpack.Representation.emitter := fun _ _ => ok (.Err .Index))
  (refutes := fun claim => by
    obtain ⟨p, W, he, -⟩ := (claim exampleInput).2 0#u64
    simp at he)
  (pin := 13524161009142640203)

/-- A block for a context with a pending reduction is never empty: it starts
with a size update, whose integer has at least one octet. -/
theorem pending_block_nonempty {c c' : Hpack.Ctx} {hs : List Hpack.Input} {m : Nat}
    (hc : c.pendingMin = some m) : ¬ Hpack.EncoderAllowed c hs [] c' := by
  intro hall
  unfold Hpack.EncoderAllowed at hall
  obtain ⟨rs, hrest⟩ := hall
  have w := hrest.1
  have pm := hrest.2.2.1
  unfold Hpack.PendingMet at pm
  rw [hc] at pm
  obtain ⟨v, rest, rfl, -⟩ := pm
  obtain ⟨bw⟩ := HpackRefines.blockWire_cons w
  have : bw.head = [] := (List.append_eq_nil_iff.mp bw.eq.symm).1
  have hrep := bw.rep_wire
  rw [this] at hrep
  exact Hpack.intWire_nil hrep.1

/-- The encoder without its pending size update writes nothing for an empty
header list. -/
theorem skipping_writes_nothing (e : encoder.Encoder) (f : decoder.Fields)
    (hf : decoder.Fields.with_budget 0#usize = ok f) (out : Slice U8) :
    ∃ e' out', encoder.Encoder.encode { e with pending_min := none } f out =
      ok (.Ok 0#usize, e', out') := by
  obtain ⟨wb⟩ := with_budget_spec 0#usize
  have hfeq := wb.eq
  rw [hf, ok.injEq] at hfeq
  subst hfeq
  obtain ⟨eb⟩ := encode_spec { e with pending_min := none } wb.fields wb.arena.holds out
  have hW := eb.bytes_eq
  rw [wb.fields_eq] at hW
  have hW0 : eb.bytes = [] := by
    have : eb.bytes.map PrefixIntRefines.oct = [] := by simpa [sizeOctets] using hW
    exact List.map_eq_nil_iff.mp this
  have hout := eb.outcome
  cases hrr : eb.res with
  | Ok n =>
    rw [hrr] at hout
    obtain ⟨hn, -, -⟩ := hout
    rw [hW0] at hn
    have : n = 0#usize := by scalar_tac
    subst this
    exact ⟨eb.encoder', eb.out', by rw [← hrr]; exact eb.eq⟩
  | Err err =>
    rw [hrr, hW0] at hout
    simp at hout

#rfc_acceptance encoder_rfc
  (witness := ⟨4096#usize, trivial⟩)
  (mutant encoder.Encoder.encode := fun e f out =>
    encoder.Encoder.encode { e with pending_min := none } f out)
  (refutes := fun claim => by
    have hc := claim 4096#usize
    casesm* ∃ _, _
    casesm* _ ∧ _
    rename_i R F hnew hset hwb _ henc
    obtain ⟨e0, -, hr0⟩ := hnew
    obtain ⟨e1, -, hr1⟩ := hset e0 _ hr0 100#usize
    obtain ⟨f, hf, hF, -⟩ := hwb 0#usize
    let out : Slice U8 := Slice.from [] (by scalar_tac)
    have hcall := henc e1 _ hr1 f out hF
    obtain ⟨r, e', out', htail⟩ := hcall
    have hm := htail.1
    obtain ⟨bs, c', hallow, hres⟩ := htail.2
    obtain ⟨e'', out'', hskip⟩ := skipping_writes_nothing e1 f hf out
    beta_reduce at hm
    rw [hskip, ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    obtain ⟨hn, -, -⟩ := hres
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by rw [← hn]; rfl)
    subst hbs
    exact pending_block_nonempty (m := 100) rfl hallow)
  (pin := 8096637960602750891)

#rfc_coverage (spec := HpackProtoSpec, HpackDecodeSpec)
  Hpack.Decodes => decoder_rfc
  Hpack.DecoderAllowed => decoder_rfc
  Hpack.BlockWire => decoder_rfc
  Hpack.RepWire => decoder_rfc
  Hpack.StrWire => decoder_rfc
  Hpack.IntIn => decoder_rfc
  Hpack.IntWire => decoder_rfc
  Hpack.HuffDecodes => decoder_rfc
  Hpack.UpdatesFirst => decoder_rfc
  Hpack.PendingMet => decoder_rfc
  Hpack.Limits.policy => decoder_rfc
  Hpack.ContShape => integer_octets_rfc
  Hpack.EncoderAllowed => encoder_rfc
  Hpack.anyInt => encode_rfc
