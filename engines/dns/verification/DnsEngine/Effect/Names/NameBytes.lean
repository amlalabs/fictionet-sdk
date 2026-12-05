import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `names::Name::bytes`, the one place proofs read it

`bytes` is the name's octets in wire form: the first `len` octets of its
array. Its value is `nameBytes`. `name_bytes_eq` is the only proof that
unfolds `names.Name.bytes`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Names

/-- A name's octets in wire form. -/
def nameBytes (n : names.Name) : Slice U8 :=
  Slice.from (n.wire.val.take n.len.val) (by
    have h2 : n.wire.val.length = 255 := n.wire.property
    have h3 : 255 ≤ Usize.max := by scalar_tac
    rw [List.length_take]; omega)

theorem nameBytes_val (n : names.Name) : (nameBytes n).val = n.wire.val.take n.len.val :=
  Slice.from_val _ _

theorem nameBytes_length (n : names.Name) : (nameBytes n).length = n.len.val := by
  have h2 : n.wire.val.length = 255 := n.wire.property
  have h3 : n.len.val ≤ 255 := by scalar_tac
  simp only [Slice.length, nameBytes_val, List.length_take, h2]
  omega

/-- The effect lemma of `names::Name::bytes`. -/
theorem name_bytes_eq (n : names.Name) : names.Name.bytes n = ok (nameBytes n) := by
  have hlen : (UScalar.cast .Usize n.len).val = n.len.val := by scalar_tac
  have hle : (UScalar.cast .Usize n.len).val ≤ n.wire.to_slice.length := by
    have : n.len.val ≤ 255 := by scalar_tac
    simp [Array.to_slice]; omega
  obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := UScalar.cast .Usize n.len } n.wire.to_slice hle)
  unfold names.Name.bytes
  simp only [lift, bind_ok, Array.index_SliceIndexRangeToUsizeSlice]
  rw [hs]
  congr 1
  apply Slice.ext
  rw [hsv, nameBytes_val]
  simp [Array.to_slice, List.slice, hlen]

end DnsEffect.Names
