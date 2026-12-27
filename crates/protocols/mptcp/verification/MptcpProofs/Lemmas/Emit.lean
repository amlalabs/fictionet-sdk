import MptcpProofs.Effect.Encoder
import MptcpProofs.Lemmas.Decode

/-! # The MPTCP option encoder's buffer

Re-exports the pure `Encoder` buffer effects from `MptcpProofs.Effect.Encoder`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes MptcpProofs.Effect

namespace MptcpOptionEmit

abbrev enc := MptcpProofs.Effect.enc

theorem enc_bytes {l : List U8} (h : l.length ≤ 40) :
    (enc l).bytes.val = l ++ List.replicate (40 - l.length) 0#u8 :=
  MptcpProofs.Effect.enc_bytes h

theorem enc_length {l : List U8} (h : l.length ≤ 40) : (enc l).length.val = l.length :=
  MptcpProofs.Effect.enc_length h

theorem enc_at (l : List U8) : (enc l).at = 0#u8 :=
  MptcpProofs.Effect.enc_at l

theorem put_enc (l : List U8) (xs : Slice U8) (h : l.length + xs.length ≤ 40) :
    mptcp.Encoder.put (enc l) xs = ok (.Ok (), enc (l ++ xs.val)) :=
  put_enc_effect l xs h

theorem put_full (l : List U8) (xs : Slice U8) (h40 : l.length ≤ 40) (h : 40 < l.length + xs.length) :
    ∃ e, mptcp.Encoder.put (enc l) xs = ok (.Err .Length, e) :=
  put_full_effect l xs h40 h

theorem finish_enc (l : List U8) (h2 : 2 ≤ l.length) (h40 : l.length ≤ 40) :
    mptcp.Encoder.finish (enc l) = ok (.Ok (enc (l.set 1 ⟨BitVec.ofNat 8 l.length⟩))) :=
  finish_enc_effect l h2 h40

theorem emit_enc_outcome (l : List U8) (out : Slice U8) (h40 : l.length ≤ 40) (hout : 40 ≤ out.length) :
    Nonempty (EmitEncOutcome l out) :=
  emit_enc_effect l out h40 hout

end MptcpOptionEmit
