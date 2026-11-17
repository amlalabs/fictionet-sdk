module

public import CodecMeaning
public import Proofs

@[expose] public section

/-! # `ascii.leading`: the bulk scanner

`ascii.leading` counts the bytes at the front of a slice that are in a
class: the length of the longest prefix whose bytes are all in it. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning

/-- For a class whose `has` is the test `inClass`, `ascii.leading` gives the
length of the longest prefix of the bytes that are all in the class. -/
theorem leading_reads {C : Type} (CI : ascii.Class C) (inClass : Wire.Byte → Bool)
    (hC : ∀ b, CI.has b = ok (inClass b)) (bytes : Slice U8) :
    ∃ n, ascii.leading CI bytes = ok n ∧
      n.val = ((bytes.val : Bytes).takeWhile inClass).length :=
  leading_spec CI inClass hC bytes

/-- `Until<DELIM>`'s class: `ascii.leading` gives the count of bytes before
the first `DELIM`. -/
theorem leading_before (D : Wire.Byte) (bytes : Slice U8) :
    ∃ n, ascii.leading (parse.Before.Insts.Fictionet_codecAsciiClass D) bytes = ok n ∧
      n.val = ((bytes.val : Bytes).takeWhile (fun b => b != D)).length :=
  leading_reads _ (fun b => b != D) (fun _ => rfl) bytes

#print axioms leading_reads
#print axioms leading_before

end CodecMeaning
