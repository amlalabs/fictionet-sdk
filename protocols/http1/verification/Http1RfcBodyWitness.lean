import Http1RfcClose
import Http1RfcChunkExt
import Http1RfcHeadWitness
import Http1RfcChunkWitness

/-! # Witnesses for `close_required_recv` and `chunk_ext_rfc`

An HTTP/1.1 origin-form request-line over the one-line field section `a:b`
(no Connection field, so the connection persists and the server need not
close), and the chunk-size line `1;a` CRLF. The acceptance file checks the
theorems with them; nothing else imports this module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc.Witness

/-- An HTTP/1.1 request-line in origin form. -/
def v11Line : http1.start.RequestLine :=
  { words := true, valid := true, method_end := 0#usize, target_start := 0#usize,
    target_end := 0#usize, version := ⟨1#u8, 1#u8⟩,
    target := ⟨.Origin, 0#usize, false, false, false, 0#usize, 0#usize, 0#usize, true⟩ }

theorem ab_not_close :
    ¬ closeRequired keepChoices ⟨(1#u8 : U8).val, (1#u8 : U8).val⟩ abFields := by
  have h1 : (1#u8 : U8).val = 1 := by simp
  rw [h1]
  unfold closeRequired
  rw [← persistsB_iff]
  decide +kernel

/-- `1;a` CRLF. -/
def extL : List U8 := [49#u8, 59#u8, 97#u8, 13#u8, 10#u8]

theorem extL_map : extL.map (fun b : U8 => UInt8.ofNat b.val) = [49] ++ [bSemi, 97] ++ CRLF := by
  decide

theorem ext_hex : repMin 1 HEXDIG ([49] : Bytes) :=
  (repMin_oneOf_iff isHexdig 1 _).mpr ⟨by decide, by decide⟩

theorem ext_head : ∀ x t, ([bSemi, 97] : Bytes) = x :: t → ¬ HEXDIG [x] := by
  intro x t h
  simp only [List.cons.injEq] at h
  rw [← h.1]
  rintro ⟨y, hy, hh⟩
  simp only [List.cons.injEq, and_true] at hy
  rw [← hy] at hh
  revert hh
  decide

theorem ext_exts : ∃ es, ChunkExts BWS ([bSemi, 97] : Bytes) es :=
  ⟨[⟨[97], none⟩], [[bSemi, 97]], by simp [concat],
    Each2.cons ⟨[], [], [], by simp, ⟨0, rfl⟩, ⟨0, rfl⟩, (tokenB_iff _).mp (by decide),
      Or.inl ⟨rfl, rfl⟩⟩ Each2.nil⟩

end Http1Rfc.Witness
