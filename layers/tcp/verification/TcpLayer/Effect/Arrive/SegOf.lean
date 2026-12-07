import FictionetLayerTcp.Groups.arrive_seg_of
import Library

/-! # `arrive::seg_of`, the one place proofs read it

`arrive::seg_of decoded len` builds an `arrive.Seg` from a decoded segment and
total segment byte length `len`: it sets `at = 4 * usize::from(data_offset)`
and `text = len - at`, copies the header fields (`sequence`, `acknowledgment`,
`flags`, `window`, `urgent`), and extracts `(TSval, TSecr)` from
`decoded.options.timestamps`.

`seg_of_effect` states a run as `SegOfRun`. This is the only file that
unfolds `arrive.seg_of`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Timestamp pair `(TSval, TSecr)` extracted from decoded TCP options. -/
def segStamps (opts : fictionet_proto_tcp.segment.Summary) : Option (U32 × U32) :=
  opts.timestamps.map (fun t => (t.value, t.echo))

/-- What a run of `arrive.seg_of` produces: computes
`header_len = 4 * usize::from(data_offset)` and `text_len = len - header_len`,
and builds the resulting `arrive.Seg`. -/
inductive SegOfRun (decoded : fictionet_proto_tcp.segment.Decoded) (len : Usize) :
    arrive.Seg → Prop
  /-- Multiplies `data_offset` by `4`, subtracts from `len`, and builds `Seg`. -/
  | mk {header_len text_len : Usize}
      (mul_ok : 4#usize * UScalar.cast .Usize decoded.fields.data_offset = ok header_len)
      (sub_ok : len - header_len = ok text_len) :
      SegOfRun decoded len
        { seq := decoded.fields.sequence
          ack := decoded.fields.acknowledgment
          flags := decoded.fields.flags
          window := decoded.fields.window
          urgent := decoded.fields.urgent
          «at» := header_len
          text := text_len
          stamps := segStamps decoded.options }

/-- Forward direction of `seg_of_effect`. -/
theorem seg_of_to_run {decoded : fictionet_proto_tcp.segment.Decoded} {len : Usize}
    {out : arrive.Seg} (h : arrive.seg_of decoded len = ok out) :
    SegOfRun decoded len out := by
  unfold arrive.seg_of at h
  simp only [lift, bind_ok] at h
  obtain ⟨headerLen, hmul, h⟩ := Library.bind_ok_inv h
  obtain ⟨stamps, hst, h⟩ := Library.bind_ok_inv h
  obtain ⟨textLen, hsub, h⟩ := Library.bind_ok_inv h
  have hstamps : stamps = segStamps decoded.options := by
    unfold segStamps
    cases hts : decoded.options.timestamps with
    | none =>
      rw [hts] at hst
      exact (Library.ok_inj hst).symm
    | some t =>
      rw [hts] at hst
      exact (Library.ok_inj hst).symm
  subst hstamps
  rw [← Library.ok_inj h]
  exact .mk hmul hsub

/-- Backward direction of `seg_of_effect`. -/
theorem seg_of_of_run {decoded : fictionet_proto_tcp.segment.Decoded} {len : Usize}
    {out : arrive.Seg} (run : SegOfRun decoded len out) :
    arrive.seg_of decoded len = ok out := by
  unfold arrive.seg_of
  match run with
  | .mk (mul_ok := hmul) (sub_ok := hsub) .. =>
    cases hts : decoded.options.timestamps with
    | none =>
      have hst : segStamps decoded.options = none := by
        unfold segStamps
        rw [hts]
        rfl
      simp only [lift, bind_ok, hmul, hsub, hst]
    | some t =>
      have hst : segStamps decoded.options = some (t.value, t.echo) := by
        unfold segStamps
        rw [hts]
        rfl
      simp only [lift, bind_ok, hmul, hsub, hst]

/-- `arrive.seg_of` succeeds with `out` iff `SegOfRun` holds. -/
theorem seg_of_effect (decoded : fictionet_proto_tcp.segment.Decoded) (len : Usize)
    (out : arrive.Seg) :
    arrive.seg_of decoded len = ok out ↔ SegOfRun decoded len out :=
  ⟨seg_of_to_run, seg_of_of_run⟩

/-- Every run of `arrive.seg_of` produces the same segment. -/
theorem SegOfRun.det {decoded : fictionet_proto_tcp.segment.Decoded} {len : Usize}
    {out1 out2 : arrive.Seg}
    (h1 : SegOfRun decoded len out1) (h2 : SegOfRun decoded len out2) : out1 = out2 :=
  Library.ok_inj ((seg_of_of_run h1).symm.trans (seg_of_of_run h2))

private theorem cast_u8_to_usize_val (b : U8) : (UScalar.cast .Usize b).val = b.val := by
  rw [UScalar.cast_val_eq]
  have hb := b.hBounds
  have hsz : 2 ^ UScalarTy.U8.numBits ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by decide)
      (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hb hsz)

private theorem mul_val {ty : UScalarTy} {x y z : UScalar ty} (h : x * y = ok z) :
    z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = x * y from rfl, h, Result.match.ok] at e
  obtain ⟨_, hval, _⟩ := e
  exact hval

private theorem header_len_val {decoded : fictionet_proto_tcp.segment.Decoded}
    {headerLen : Usize}
    (hmul : 4#usize * UScalar.cast .Usize decoded.fields.data_offset = ok headerLen) :
    headerLen.val = 4 * decoded.fields.data_offset.val := by
  have hm := mul_val hmul
  have h4 : (4#usize).val = 4 := rfl
  rw [h4, cast_u8_to_usize_val] at hm
  exact hm

/-- `out.at.val` in a successful `arrive.seg_of` run is `4 * data_offset`. -/
theorem SegOfRun.out_at_val {decoded : fictionet_proto_tcp.segment.Decoded} {len : Usize}
    {out : arrive.Seg} (h : SegOfRun decoded len out) :
    out.at.val = 4 * decoded.fields.data_offset.val := by
  match h with
  | .mk (mul_ok := hmul) .. => exact header_len_val hmul

/-- `out.text.val` in a successful `arrive.seg_of` run satisfies
`4 * data_offset ≤ len` and `out.text = len - 4 * data_offset`. -/
theorem SegOfRun.out_text_val {decoded : fictionet_proto_tcp.segment.Decoded} {len : Usize}
    {out : arrive.Seg} (h : SegOfRun decoded len out) :
    4 * decoded.fields.data_offset.val ≤ len.val ∧
      out.text.val = len.val - 4 * decoded.fields.data_offset.val := by
  match h with
  | .mk (mul_ok := hmul) (sub_ok := hsub) .. =>
    obtain ⟨hle, hsubv⟩ := Library.sub_ok_val hsub
    rw [header_len_val hmul] at hle hsubv
    exact ⟨hle, hsubv⟩

/-- Whenever `4 * decoded.fields.data_offset.val ≤ len.val`, `arrive.seg_of`
succeeds with an `arrive.Seg` satisfying `SegOfRun`. -/
theorem seg_of_exists (decoded : fictionet_proto_tcp.segment.Decoded) (len : Usize)
    (hlen : 4 * decoded.fields.data_offset.val ≤ len.val) :
    ∃ out : arrive.Seg, arrive.seg_of decoded len = ok out ∧ SegOfRun decoded len out := by
  have hlen_bound : len.val < 2 ^ UScalarTy.Usize.numBits := len.hBounds
  have hmax : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [UScalar.max]
  have hcast : (UScalar.cast .Usize decoded.fields.data_offset).val =
      decoded.fields.data_offset.val := cast_u8_to_usize_val decoded.fields.data_offset
  have h4 : (4#usize).val = 4 := rfl
  obtain ⟨headerLen, hmul, hmulv⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := 4#usize) (y := UScalar.cast .Usize decoded.fields.data_offset)
      (by rw [h4, hcast, hmax]; omega))
  have hat_val : headerLen.val = 4 * decoded.fields.data_offset.val := by
    rw [hmulv, h4, hcast]
  obtain ⟨textLen, hsub, _⟩ := Library.sub_ok len headerLen (by rw [hat_val]; exact hlen)
  let out : arrive.Seg :=
    { seq := decoded.fields.sequence
      ack := decoded.fields.acknowledgment
      flags := decoded.fields.flags
      window := decoded.fields.window
      urgent := decoded.fields.urgent
      «at» := headerLen
      text := textLen
      stamps := segStamps decoded.options }
  have hrun : SegOfRun decoded len out := .mk hmul hsub
  exact ⟨out, (seg_of_effect decoded len out).mpr hrun, hrun⟩

end TcpEffect
