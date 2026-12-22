module

public import HpackProofs.Lemmas.Decode
import all FictionetProtoHpack.Groups.decoder_Limits_wide

@[expose] public section

set_option autoImplicit false

/-! # Witnesses: RFC 7541 Appendix C on the translated decoder

From `Decoder::new` on arrays and `Fields::with_budget`, each block of the Appendix C
sequences is decoded by the translated `Decoder::decode`, with the fields
and the context (`ctxOf`) after each block. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_hpack

namespace HpackRefines.Witnesses

variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

/-- An octet. -/
def u8 (n : Nat) : U8 := UScalar.ofNatCore (n % 256) (Nat.mod_lt _ (by decide))

/-- A block of octets. -/
def blockOf (l : List Nat) (h : l.length ≤ 4096) : Slice U8 :=
  Slice.from (l.map u8) (by simp only [List.length_map]; have := usize_max_big; omega)

theorem octs_blockOf (l : List Nat) (h : l.length ≤ 4096) :
    octs (blockOf l h).val = l.map fun n => UInt8.ofNat (n % 256) := by
  simp only [blockOf, octs, Slice.from_val, List.map_map]
  rfl

/-- `Limits::wide()`: any 64-bit value in at most 11 octets. -/
def wideL : Hpack.Limits := ⟨fun _ => 18446744073709551615, fun _ => 11⟩

theorem wide_spec : ∃ w, decoder.Limits.wide = ok w ∧ limitsOf w = wideL := by
  obtain ⟨lw⟩ := limits_wide_spec
  refine ⟨lw.limits, lw.eq, ?_⟩
  have heq := lw.eq
  simp only [limitsOf, wideL, Hpack.Limits.mk.injEq]
  constructor <;> funext u <;> cases u <;>
    (first | exact lw.field_val | exact lw.field_oct | exact lw.name_oct |
      (have : lw.limits = decoder.Limits.mk
          (decoder.Bound.mk core.num.U64.MAX 11#usize)
          (decoder.Bound.mk core.num.U64.MAX 11#usize)
          (decoder.Bound.mk core.num.U64.MAX 11#usize)
          (decoder.Bound.mk core.num.U64.MAX 11#usize) := by
        exact Result.ok_injective heq.symm
       rw [this]; rfl))

def field (nm value : String) : Hpack.Field := ⟨Hpack.ascii nm, Hpack.ascii value⟩
def decoded (nm value : String) : Hpack.Decoded := ⟨field nm value, false⟩

/-! ## The chain -/

/-- Named result of `start`. -/
structure StartOut (octets : O) (rows : R) (limit budget : Usize) where
  limits : fictionet_proto_hpack.decoder.Limits
  decoder : fictionet_proto_hpack.decoder.Decoder O R
  out : fictionet_proto_hpack.decoder.Fields
  wide_eq : fictionet_proto_hpack.decoder.Limits.wide = ok limits
  new_eq : fictionet_proto_hpack.decoder.Decoder.new so.r so.m sr.r sr.m octets rows limit limits = ok (some decoder)
  budget_eq : fictionet_proto_hpack.decoder.Fields.with_budget budget = ok out
  decoder_holds : DecoderHolds decoder
  out_holds : FieldsHolds out
  ctx_eq : ctxOf decoder = Hpack.Ctx.initial limit.val
  limits_eq : limitsOf decoder.limits = wideL
  out_budget : out.budget = budget

/-- A fresh decoder on `octets` and `rows` with the wide limits, and an arena. -/
theorem start (octets : O) (rows : R) (limit budget : Usize)
    (hrows : (sr.view rows).length = (so.view octets).length / 32 + 1)
    (h : limit.val ≤ (so.view octets).length) :
    Nonempty (StartOut octets rows limit budget) := by
  obtain ⟨w, hw, hwl⟩ := wide_spec
  obtain ⟨o, hn, hiff, hall⟩ := new_spec octets rows limit w
  have hone : 1 ≤ w.name_index.octets_max.val := by
    have : (limitsOf w).maxOctets .nameIndex = 11 := by rw [hwl]; rfl
    exact Nat.le_of_lt_succ (by simp only [limitsOf] at this; omega)
  cases o with
  | none => have := hiff.mpr ⟨hrows, h, hone⟩; simp at this
  | some d =>
    obtain ⟨hc, hd, hl, -⟩ := hall d rfl
    obtain ⟨wb⟩ := with_budget_spec budget
    exact ⟨{
      limits := w, decoder := d, out := wb.fields, wide_eq := hw, new_eq := hn
      budget_eq := wb.eq, decoder_holds := hd, out_holds := wb.arena.holds
      ctx_eq := hc, limits_eq := by rw [hl, hwl], out_budget := wb.budget_eq
    }⟩

/-- Named result of `next_block`. -/
structure NextBlockOut (d : decoder.Decoder O R) (out : decoder.Fields)
    (l : List Nat) (h : l.length ≤ 4096) (hs : List Hpack.Decoded) (c' : Hpack.Ctx) where
  decoder' : decoder.Decoder O R
  out' : decoder.Fields
  decode_eq : decoder.Decoder.decode so.r so.m sr.r sr.m d (blockOf l h) out =
    ok (.Ok (), decoder', out')
  fields_eq : fieldsOf out' = hs
  ctx_eq : ctxOf decoder' = c'
  decoder_holds : DecoderHolds decoder'
  out_holds : FieldsHolds out'
  limits_eq : limitsOf decoder'.limits = wideL
  budget_eq : out'.budget = out.budget

/-- The next block of a sequence: what the reference decoder gives. -/
theorem next_block (d : decoder.Decoder O R) (out : decoder.Fields) (hd : DecoderHolds d)
    (ho : FieldsHolds out) (hL : limitsOf d.limits = wideL) (l : List Nat) (h : l.length ≤ 4096)
    (hs : List Hpack.Decoded) (c' : Hpack.Ctx)
    (href : Hpack.Reference.decode wideL (ctxOf d) (l.map fun n => UInt8.ofNat (n % 256)) =
      some (hs, c'))
    (fits : charge hs ≤ out.budget.val) :
    Nonempty (NextBlockOut d out l h hs c') := by
  obtain ⟨db⟩ := decode_block d hd (blockOf l h) out ho hs c'
    (by rw [hL, octs_blockOf]; exact href) fits
  exact ⟨{
    decoder' := db.decoder', out' := db.out', decode_eq := db.eq
    fields_eq := db.fields_eq, ctx_eq := db.ctx_eq
    decoder_holds := db.decoder_holds, out_holds := db.out_holds
    limits_eq := by rw [db.limits_eq, hL], budget_eq := db.budget_eq
  }⟩

/-! ## The table's memory: arrays -/

def octets4096 : Array U8 4096#usize := Array.repeat 4096#usize 0#u8
def rows4096 : Array table.Row 129#usize := Array.repeat 129#usize emptyRow
def octets256 : Array U8 256#usize := Array.repeat 256#usize 0#u8
def rows256 : Array table.Row 9#usize := Array.repeat 9#usize emptyRow

theorem rows4096_length : (Store.view rows4096 : Slice table.Row).length =
    (Store.view octets4096 : Slice U8).length / 32 + 1 := by
  rw [Store.array_length, Store.array_length]; rfl
theorem rows256_length : (Store.view rows256 : Slice table.Row).length =
    (Store.view octets256 : Slice U8).length / 32 + 1 := by
  rw [Store.array_length, Store.array_length]; rfl

/-! ## C.3 and C.4: requests -/

def fields1 : List Hpack.Decoded := [decoded ":method" "GET", decoded ":scheme" "http",
  decoded ":path" "/", decoded ":authority" "www.example.com"]
def fields2 : List Hpack.Decoded := [decoded ":method" "GET", decoded ":scheme" "http",
  decoded ":path" "/", decoded ":authority" "www.example.com", decoded "cache-control" "no-cache"]
def fields3 : List Hpack.Decoded := [decoded ":method" "GET", decoded ":scheme" "https",
  decoded ":path" "/index.html", decoded ":authority" "www.example.com",
  decoded "custom-key" "custom-value"]

def ctx1 : Hpack.Ctx :=
  { table := [field ":authority" "www.example.com"], maxSize := 4096, limit := 4096,
    pendingMin := none }
def ctx2 : Hpack.Ctx :=
  { ctx1 with table := [field "cache-control" "no-cache", field ":authority" "www.example.com"] }
def ctx3 : Hpack.Ctx :=
  { ctx1 with table := [field "custom-key" "custom-value", field "cache-control" "no-cache",
      field ":authority" "www.example.com"] }

def c31 : List Nat := [0x82, 0x86, 0x84, 0x41, 0x0f, 0x77, 0x77, 0x77, 0x2e, 0x65, 0x78, 0x61,
  0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63, 0x6f, 0x6d]
def c32 : List Nat := [0x82, 0x86, 0x84, 0xbe, 0x58, 0x08, 0x6e, 0x6f, 0x2d, 0x63, 0x61, 0x63,
  0x68, 0x65]
def c33 : List Nat := [0x82, 0x87, 0x85, 0xbf, 0x40, 0x0a, 0x63, 0x75, 0x73, 0x74, 0x6f, 0x6d,
  0x2d, 0x6b, 0x65, 0x79, 0x0c, 0x63, 0x75, 0x73, 0x74, 0x6f, 0x6d, 0x2d, 0x76, 0x61, 0x6c, 0x75,
  0x65]
def c41 : List Nat := [0x82, 0x86, 0x84, 0x41, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b,
  0xa0, 0xab, 0x90, 0xf4, 0xff]
def c42 : List Nat := [0x82, 0x86, 0x84, 0xbe, 0x58, 0x86, 0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf]
def c43 : List Nat := [0x82, 0x87, 0x85, 0xbf, 0x40, 0x88, 0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xa9,
  0x7d, 0x7f, 0x89, 0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xb8, 0xe8, 0xb4, 0xbf]

theorem ref31 : Hpack.Reference.decode wideL (Hpack.Ctx.initial 4096)
    (c31.map fun n => UInt8.ofNat (n % 256)) = some (fields1, ctx1) := by decide +kernel
theorem ref32 : Hpack.Reference.decode wideL ctx1 (c32.map fun n => UInt8.ofNat (n % 256)) =
    some (fields2, ctx2) := by decide +kernel
theorem ref33 : Hpack.Reference.decode wideL ctx2 (c33.map fun n => UInt8.ofNat (n % 256)) =
    some (fields3, ctx3) := by decide +kernel
theorem ref41 : Hpack.Reference.decode wideL (Hpack.Ctx.initial 4096)
    (c41.map fun n => UInt8.ofNat (n % 256)) = some (fields1, ctx1) := by decide +kernel
theorem ref42 : Hpack.Reference.decode wideL ctx1 (c42.map fun n => UInt8.ofNat (n % 256)) =
    some (fields2, ctx2) := by decide +kernel
theorem ref43 : Hpack.Reference.decode wideL ctx2 (c43.map fun n => UInt8.ofNat (n % 256)) =
    some (fields3, ctx3) := by decide +kernel

/-- The three requests of a sequence, decoded one after another. -/
def Requests (b1 b2 b3 : List Nat) (h1 : b1.length ≤ 4096) (h2 : b2.length ≤ 4096)
    (h3 : b3.length ≤ 4096) : Prop :=
  ∃ w d₀ out₀, decoder.Limits.wide = ok w ∧
    decoder.Decoder.new (Store.r (S := Array U8 4096#usize)) (Store.m (S := Array U8 4096#usize))
      (Store.r (S := Array table.Row 129#usize)) (Store.m (S := Array table.Row 129#usize)) octets4096 rows4096
      4096#usize w = ok (some d₀) ∧
    decoder.Fields.with_budget 4096#usize = ok out₀ ∧
    ∃ d₁ out₁, decoder.Decoder.decode Store.r Store.m Store.r Store.m d₀ (blockOf b1 h1) out₀ = ok (.Ok (), d₁, out₁) ∧
      fieldsOf out₁ = fields1 ∧ ctxOf d₁ = ctx1 ∧
    ∃ d₂ out₂, decoder.Decoder.decode Store.r Store.m Store.r Store.m d₁ (blockOf b2 h2) out₁ = ok (.Ok (), d₂, out₂) ∧
      fieldsOf out₂ = fields2 ∧ ctxOf d₂ = ctx2 ∧
    ∃ d₃ out₃, decoder.Decoder.decode Store.r Store.m Store.r Store.m d₂ (blockOf b3 h3) out₂ = ok (.Ok (), d₃, out₃) ∧
      fieldsOf out₃ = fields3 ∧ ctxOf d₃ = ctx3

theorem requests (b1 b2 b3 : List Nat) (h1 : b1.length ≤ 4096) (h2 : b2.length ≤ 4096)
    (h3 : b3.length ≤ 4096)
    (r1 : Hpack.Reference.decode wideL (Hpack.Ctx.initial 4096)
      (b1.map fun n => UInt8.ofNat (n % 256)) = some (fields1, ctx1))
    (r2 : Hpack.Reference.decode wideL ctx1 (b2.map fun n => UInt8.ofNat (n % 256)) =
      some (fields2, ctx2))
    (r3 : Hpack.Reference.decode wideL ctx2 (b3.map fun n => UInt8.ofNat (n % 256)) =
      some (fields3, ctx3)) :
    Requests b1 b2 b3 h1 h2 h3 := by
  obtain ⟨st⟩ := start octets4096 rows4096 4096#usize 4096#usize rows4096_length
    (by simp only [Store.array_length]; exact Nat.le_refl _)
  have hb0 : st.out.budget.val = 4096 := by rw [st.out_budget]; rfl
  obtain ⟨n1⟩ := next_block st.decoder st.out st.decoder_holds st.out_holds st.limits_eq b1 h1 _ _
    (by rw [st.ctx_eq]; exact r1) (by rw [hb0]; decide)
  obtain ⟨n2⟩ := next_block n1.decoder' n1.out' n1.decoder_holds n1.out_holds n1.limits_eq b2 h2 _ _
    (by rw [n1.ctx_eq]; exact r2) (by rw [n1.budget_eq, hb0]; decide)
  obtain ⟨n3⟩ := next_block n2.decoder' n2.out' n2.decoder_holds n2.out_holds n2.limits_eq b3 h3 _ _
    (by rw [n2.ctx_eq]; exact r3) (by rw [n2.budget_eq, n1.budget_eq, hb0]; decide)
  exists st.limits, st.decoder, st.out
  refine ⟨st.wide_eq, st.new_eq, st.budget_eq, ?_⟩
  exists n1.decoder', n1.out'
  refine ⟨n1.decode_eq, n1.fields_eq, n1.ctx_eq, ?_⟩
  exists n2.decoder', n2.out'
  refine ⟨n2.decode_eq, n2.fields_eq, n2.ctx_eq, ?_⟩
  exists n3.decoder', n3.out'
  exact ⟨n3.decode_eq, n3.fields_eq, n3.ctx_eq⟩

/-- RFC 7541 Appendix C.3: requests without Huffman coding. -/
theorem appendix_c3 : Requests c31 c32 c33 (by decide) (by decide) (by decide) :=
  requests _ _ _ _ _ _ ref31 ref32 ref33

/-- RFC 7541 Appendix C.4: requests with Huffman coding. -/
theorem appendix_c4 : Requests c41 c42 c43 (by decide) (by decide) (by decide) :=
  requests _ _ _ _ _ _ ref41 ref42 ref43

/-! ## C.5 and C.6: responses, with a 256-octet table -/

def cookie : String := "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"

def response1 : List Hpack.Decoded := [decoded ":status" "302", decoded "cache-control" "private",
  decoded "date" "Mon, 21 Oct 2013 20:13:21 GMT", decoded "location" "https://www.example.com"]
def response2 : List Hpack.Decoded := [decoded ":status" "307", decoded "cache-control" "private",
  decoded "date" "Mon, 21 Oct 2013 20:13:21 GMT", decoded "location" "https://www.example.com"]
def response3 : List Hpack.Decoded := [decoded ":status" "200", decoded "cache-control" "private",
  decoded "date" "Mon, 21 Oct 2013 20:13:22 GMT", decoded "location" "https://www.example.com",
  decoded "content-encoding" "gzip", decoded "set-cookie" cookie]

def rctx1 : Hpack.Ctx :=
  { table := [field "location" "https://www.example.com",
      field "date" "Mon, 21 Oct 2013 20:13:21 GMT", field "cache-control" "private",
      field ":status" "302"], maxSize := 256, limit := 256, pendingMin := none }
def rctx2 : Hpack.Ctx :=
  { rctx1 with table := [field ":status" "307", field "location" "https://www.example.com",
      field "date" "Mon, 21 Oct 2013 20:13:21 GMT", field "cache-control" "private"] }
def rctx3 : Hpack.Ctx :=
  { rctx1 with table := [field "set-cookie" cookie, field "content-encoding" "gzip",
      field "date" "Mon, 21 Oct 2013 20:13:22 GMT"] }

def c51 : List Nat := [0x48, 0x03, 0x33, 0x30, 0x32, 0x58, 0x07, 0x70, 0x72, 0x69, 0x76, 0x61,
  0x74, 0x65, 0x61, 0x1d, 0x4d, 0x6f, 0x6e, 0x2c, 0x20, 0x32, 0x31, 0x20, 0x4f, 0x63, 0x74, 0x20,
  0x32, 0x30, 0x31, 0x33, 0x20, 0x32, 0x30, 0x3a, 0x31, 0x33, 0x3a, 0x32, 0x31, 0x20, 0x47, 0x4d,
  0x54, 0x6e, 0x17, 0x68, 0x74, 0x74, 0x70, 0x73, 0x3a, 0x2f, 0x2f, 0x77, 0x77, 0x77, 0x2e, 0x65,
  0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63, 0x6f, 0x6d]
def c52 : List Nat := [0x48, 0x03, 0x33, 0x30, 0x37, 0xc1, 0xc0, 0xbf]
def c53 : List Nat := [0x88, 0xc1, 0x61, 0x1d, 0x4d, 0x6f, 0x6e, 0x2c, 0x20, 0x32, 0x31, 0x20,
  0x4f, 0x63, 0x74, 0x20, 0x32, 0x30, 0x31, 0x33, 0x20, 0x32, 0x30, 0x3a, 0x31, 0x33, 0x3a, 0x32,
  0x32, 0x20, 0x47, 0x4d, 0x54, 0xc0, 0x5a, 0x04, 0x67, 0x7a, 0x69, 0x70, 0x77, 0x38, 0x66, 0x6f,
  0x6f, 0x3d, 0x41, 0x53, 0x44, 0x4a, 0x4b, 0x48, 0x51, 0x4b, 0x42, 0x5a, 0x58, 0x4f, 0x51, 0x57,
  0x45, 0x4f, 0x50, 0x49, 0x55, 0x41, 0x58, 0x51, 0x57, 0x45, 0x4f, 0x49, 0x55, 0x3b, 0x20, 0x6d,
  0x61, 0x78, 0x2d, 0x61, 0x67, 0x65, 0x3d, 0x33, 0x36, 0x30, 0x30, 0x3b, 0x20, 0x76, 0x65, 0x72,
  0x73, 0x69, 0x6f, 0x6e, 0x3d, 0x31]
def c61 : List Nat := [0x48, 0x82, 0x64, 0x02, 0x58, 0x85, 0xae, 0xc3, 0x77, 0x1a, 0x4b, 0x61,
  0x96, 0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8, 0x20, 0x05, 0x95, 0x04, 0x0b, 0x81,
  0x66, 0xe0, 0x82, 0xa6, 0x2d, 0x1b, 0xff, 0x6e, 0x91, 0x9d, 0x29, 0xad, 0x17, 0x18, 0x63, 0xc7,
  0x8f, 0x0b, 0x97, 0xc8, 0xe9, 0xae, 0x82, 0xae, 0x43, 0xd3]
def c62 : List Nat := [0x48, 0x83, 0x64, 0x0e, 0xff, 0xc1, 0xc0, 0xbf]
def c63 : List Nat := [0x88, 0xc1, 0x61, 0x96, 0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44,
  0xa8, 0x20, 0x05, 0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x84, 0xa6, 0x2d, 0x1b, 0xff, 0xc0, 0x5a,
  0x83, 0x9b, 0xd9, 0xab, 0x77, 0xad, 0x94, 0xe7, 0x82, 0x1d, 0xd7, 0xf2, 0xe6, 0xc7, 0xb3, 0x35,
  0xdf, 0xdf, 0xcd, 0x5b, 0x39, 0x60, 0xd5, 0xaf, 0x27, 0x08, 0x7f, 0x36, 0x72, 0xc1, 0xab, 0x27,
  0x0f, 0xb5, 0x29, 0x1f, 0x95, 0x87, 0x31, 0x60, 0x65, 0xc0, 0x03, 0xed, 0x4e, 0xe5, 0xb1, 0x06,
  0x3d, 0x50, 0x07]

theorem ref51 : Hpack.Reference.decode wideL (Hpack.Ctx.initial 256)
    (c51.map fun n => UInt8.ofNat (n % 256)) = some (response1, rctx1) := by decide +kernel
theorem ref52 : Hpack.Reference.decode wideL rctx1 (c52.map fun n => UInt8.ofNat (n % 256)) =
    some (response2, rctx2) := by decide +kernel
theorem ref53 : Hpack.Reference.decode wideL rctx2 (c53.map fun n => UInt8.ofNat (n % 256)) =
    some (response3, rctx3) := by decide +kernel
theorem ref61 : Hpack.Reference.decode wideL (Hpack.Ctx.initial 256)
    (c61.map fun n => UInt8.ofNat (n % 256)) = some (response1, rctx1) := by decide +kernel
theorem ref62 : Hpack.Reference.decode wideL rctx1 (c62.map fun n => UInt8.ofNat (n % 256)) =
    some (response2, rctx2) := by decide +kernel
theorem ref63 : Hpack.Reference.decode wideL rctx2 (c63.map fun n => UInt8.ofNat (n % 256)) =
    some (response3, rctx3) := by decide +kernel

/-- The three responses of a sequence, decoded one after another. -/
def Responses (b1 b2 b3 : List Nat) (h1 : b1.length ≤ 4096) (h2 : b2.length ≤ 4096)
    (h3 : b3.length ≤ 4096) : Prop :=
  ∃ w d₀ out₀, decoder.Limits.wide = ok w ∧
    decoder.Decoder.new (Store.r (S := Array U8 256#usize)) (Store.m (S := Array U8 256#usize))
      (Store.r (S := Array table.Row 9#usize)) (Store.m (S := Array table.Row 9#usize)) octets256 rows256
      256#usize w = ok (some d₀) ∧
    decoder.Fields.with_budget 4096#usize = ok out₀ ∧
    ∃ d₁ out₁, decoder.Decoder.decode Store.r Store.m Store.r Store.m d₀ (blockOf b1 h1) out₀ = ok (.Ok (), d₁, out₁) ∧
      fieldsOf out₁ = response1 ∧ ctxOf d₁ = rctx1 ∧
    ∃ d₂ out₂, decoder.Decoder.decode Store.r Store.m Store.r Store.m d₁ (blockOf b2 h2) out₁ = ok (.Ok (), d₂, out₂) ∧
      fieldsOf out₂ = response2 ∧ ctxOf d₂ = rctx2 ∧
    ∃ d₃ out₃, decoder.Decoder.decode Store.r Store.m Store.r Store.m d₂ (blockOf b3 h3) out₂ = ok (.Ok (), d₃, out₃) ∧
      fieldsOf out₃ = response3 ∧ ctxOf d₃ = rctx3

theorem responses (b1 b2 b3 : List Nat) (h1 : b1.length ≤ 4096) (h2 : b2.length ≤ 4096)
    (h3 : b3.length ≤ 4096)
    (r1 : Hpack.Reference.decode wideL (Hpack.Ctx.initial 256)
      (b1.map fun n => UInt8.ofNat (n % 256)) = some (response1, rctx1))
    (r2 : Hpack.Reference.decode wideL rctx1 (b2.map fun n => UInt8.ofNat (n % 256)) =
      some (response2, rctx2))
    (r3 : Hpack.Reference.decode wideL rctx2 (b3.map fun n => UInt8.ofNat (n % 256)) =
      some (response3, rctx3)) :
    Responses b1 b2 b3 h1 h2 h3 := by
  obtain ⟨st⟩ := start octets256 rows256 256#usize 4096#usize rows256_length
    (by simp only [Store.array_length]; exact Nat.le_refl _)
  have hb0 : st.out.budget.val = 4096 := by rw [st.out_budget]; rfl
  obtain ⟨n1⟩ := next_block st.decoder st.out st.decoder_holds st.out_holds st.limits_eq b1 h1 _ _
    (by rw [st.ctx_eq]; exact r1) (by rw [hb0]; decide)
  obtain ⟨n2⟩ := next_block n1.decoder' n1.out' n1.decoder_holds n1.out_holds n1.limits_eq b2 h2 _ _
    (by rw [n1.ctx_eq]; exact r2) (by rw [n1.budget_eq, hb0]; decide)
  obtain ⟨n3⟩ := next_block n2.decoder' n2.out' n2.decoder_holds n2.out_holds n2.limits_eq b3 h3 _ _
    (by rw [n2.ctx_eq]; exact r3) (by rw [n2.budget_eq, n1.budget_eq, hb0]; decide)
  exists st.limits, st.decoder, st.out
  refine ⟨st.wide_eq, st.new_eq, st.budget_eq, ?_⟩
  exists n1.decoder', n1.out'
  refine ⟨n1.decode_eq, n1.fields_eq, n1.ctx_eq, ?_⟩
  exists n2.decoder', n2.out'
  refine ⟨n2.decode_eq, n2.fields_eq, n2.ctx_eq, ?_⟩
  exists n3.decoder', n3.out'
  exact ⟨n3.decode_eq, n3.fields_eq, n3.ctx_eq⟩

/-- RFC 7541 Appendix C.5: responses without Huffman coding. -/
theorem appendix_c5 : Responses c51 c52 c53 (by decide) (by decide) (by decide) :=
  responses _ _ _ _ _ _ ref51 ref52 ref53

/-- RFC 7541 Appendix C.6: responses with Huffman coding. -/
theorem appendix_c6 : Responses c61 c62 c63 (by decide) (by decide) (by decide) :=
  responses _ _ _ _ _ _ ref61 ref62 ref63

/-! ## Rejected blocks -/

/-- A block the reference decoder rejects, on a fresh decoder. -/
def Rejected (l : List Nat) (h : l.length ≤ 4096) : Prop :=
  ∃ w d out, decoder.Limits.wide = ok w ∧
    decoder.Decoder.new (Store.r (S := Array U8 4096#usize)) (Store.m (S := Array U8 4096#usize))
      (Store.r (S := Array table.Row 129#usize)) (Store.m (S := Array table.Row 129#usize))
      octets4096 rows4096 4096#usize w = ok (some d) ∧
    decoder.Fields.with_budget 4096#usize = ok out ∧
    ∃ e d' out', decoder.Decoder.decode Store.r Store.m Store.r Store.m d (blockOf l h) out =
      ok (.Err e, d', out')

theorem rejected (l : List Nat) (h : l.length ≤ 4096)
    (r : Hpack.Reference.decode wideL (Hpack.Ctx.initial 4096)
      (l.map fun n => UInt8.ofNat (n % 256)) = none) : Rejected l h := by
  obtain ⟨st⟩ := start octets4096 rows4096 4096#usize 4096#usize rows4096_length
    (by simp only [Store.array_length]; exact Nat.le_refl _)
  exists st.limits, st.decoder, st.out
  exact ⟨st.wide_eq, st.new_eq, st.budget_eq,
    decode_rejects st.decoder st.decoder_holds _ st.out st.out_holds
      (by rw [st.limits_eq, st.ctx_eq, octs_blockOf]; exact r)⟩

theorem reject_index : Hpack.Reference.decode wideL (Hpack.Ctx.initial 4096)
    ([0xbe].map fun n => UInt8.ofNat (n % 256)) = none := by decide +kernel
theorem reject_eos : Hpack.Reference.decode wideL (Hpack.Ctx.initial 4096)
    ([0x00, 0x84, 0xff, 0xff, 0xff, 0xff, 0x81, 0x00].map fun n => UInt8.ofNat (n % 256)) =
    none := by decide +kernel
theorem reject_overflow : Hpack.Reference.decode wideL (Hpack.Ctx.initial 4096)
    ([0xff, 0x80, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f].map
      fun n => UInt8.ofNat (n % 256)) = none := by decide +kernel
theorem reject_size_update : Hpack.Reference.decode wideL (Hpack.Ctx.initial 4096)
    ([0x3f, 0xe2, 0x1f].map fun n => UInt8.ofNat (n % 256)) = none := by decide +kernel

theorem rejects_index : Rejected [0xbe] (by decide) := rejected _ _ reject_index
theorem rejects_eos : Rejected [0x00, 0x84, 0xff, 0xff, 0xff, 0xff, 0x81, 0x00] (by decide) :=
  rejected _ _ reject_eos
theorem rejects_overflow : Rejected [0xff, 0x80, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0x7f] (by decide) := rejected _ _ reject_overflow
theorem rejects_size_update : Rejected [0x3f, 0xe2, 0x1f] (by decide) :=
  rejected _ _ reject_size_update

end HpackRefines.Witnesses
