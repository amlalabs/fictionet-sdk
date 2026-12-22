module

public import CodecMeaning.Checksum
import all FictionetCodec.Groups.checksum_Internet_new

@[expose] public section

/-! # The Internet checksum against RFC 1071

Each theorem states a translated function against the wire prelude's
`Wire.internetChecksum`: the 16-bit one's complement of the one's-complement
sum of the big-endian 16-bit words, an odd last byte padded with a zero low
byte (RFC 1071 sections 1 and 4.1). -/

open Aeneas Aeneas.Std Result
open fictionet_codec Library

namespace CodecRfc.Checksum

/-- `checksum::internet` returns the Internet checksum of every input. -/
theorem internet_rfc (bytes : Slice U8) :
    checksum.internet bytes ⦃ v => v.val = Wire.internetChecksum bytes.val ⦄ :=
  CodecMeaning.internet_spec bytes

/-- The calls a caller makes into `Internet`, in order: `byte` with one
byte (`.inl`), or `run` with a run of bytes (`.inr`). -/
private def toCall : U8 ⊕ Slice U8 → CodecMeaning.Call
  | .inl b => .byte b
  | .inr r => .run r

private theorem foldlM_calls (F : checksum.Internet → U8 ⊕ Slice U8 → Result checksum.Internet)
    (hb : ∀ s b, F s (.inl b) = checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b)
    (hr : ∀ s r, F s (.inr r) = (do
      let p ← checksum.Internet.Insts.Fictionet_codecParseBytewise.run s r
      ok p.2))
    (cs : List (U8 ⊕ Slice U8)) (s : checksum.Internet) :
    cs.foldlM F s = CodecMeaning.applyCalls s (cs.map toCall) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | inl b =>
      simp only [List.foldlM_cons, List.map_cons, toCall, CodecMeaning.applyCalls,
        CodecMeaning.Call.apply, hb, bind_tc_eq]
      congr 1
      funext t
      exact ih t
    | inr r =>
      simp only [List.foldlM_cons, List.map_cons, toCall, CodecMeaning.applyCalls,
        CodecMeaning.Call.apply, hr, bind_tc_eq]
      congr 1
      funext t
      exact ih t

private theorem flatMap_calls (G : U8 ⊕ Slice U8 → List U8) (hb : ∀ b, G (.inl b) = [b])
    (hr : ∀ r, G (.inr r) = r.val) (cs : List (U8 ⊕ Slice U8)) :
    (cs.map toCall).flatMap CodecMeaning.Call.bytes = cs.flatMap G := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [toCall, CodecMeaning.Call.bytes, ih, hb, hr]

/-- From `Internet::new()`, after any sequence of `byte` and `run` calls,
`value` is the Internet checksum of all the bytes given, in order: the
bytes may arrive in any cuts. -/
theorem internet_calls_rfc (cs : List (U8 ⊕ Slice U8)) :
    (do
      let s ← checksum.Internet.new
      let t ← cs.foldlM (fun s c => match c with
        | .inl b => checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b
        | .inr r => do
          let p ← checksum.Internet.Insts.Fictionet_codecParseBytewise.run s r
          ok p.2) s
      checksum.Internet.value t) ⦃ v =>
        v.val = Wire.internetChecksum (cs.flatMap (fun c => match c with
          | .inl b => [b]
          | .inr r => r.val)) ⦄ := by
  have h := CodecMeaning.calls_checksum (cs.map toCall)
  simp only [CodecMeaning.new_spec, bind_ok] at h ⊢
  rw [foldlM_calls _ ?_ ?_, ← flatMap_calls _ ?_ ?_]
  · exact h
  all_goals (intros; rfl)

end CodecRfc.Checksum
