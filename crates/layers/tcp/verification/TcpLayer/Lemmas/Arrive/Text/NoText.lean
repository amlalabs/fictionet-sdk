import FictionetLayerTcp
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Seq.Constants

/-! # `arrive_text` on a row that takes no text

Outside ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2 a row takes no text
(RFC 9293 §3.10.7.4, seventh check: "Ignore the segment text"), so
`arrive_text` is only its FIN step and its limit check.
`arrive_text_no_text` builds the run from those two steps, for any place the
text would start at, since the FIN step of such a row never reads it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerArriveNoText

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- On a row that takes no text, with RCV.NXT below `seq.LIMIT`, a FIN step
and a limit check make a run of `arrive_text`. -/
theorem arrive_text_no_text (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    {next final : conn.Conn B E}
    (takes : TcpEffect.takesText c.incarnation.state = false)
    (bounded : c.incarnation.recv.next.val < seq.LIMIT.val)
    (finStep : ∀ textPos : U64, TcpEffect.ArriveTextFin iR iM eR eM c seg textPos
      (TcpEffect.takesText c.incarnation.state) true next)
    (limit : TcpEffect.ArriveTextLimit iR iM eR eM next final) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final := by
  have limitVal : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨position, lifted, positionValue⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
  have positionBound : position.val ≤ c.incarnation.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound :
      (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  have u64Max : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  obtain ⟨textPos, added, -⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := position)
    (y := core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64Max]; omega))
  exact (TcpEffect.arrive_text_effect iR iM eR eM c seg bytes final).mpr
    (.run lifted (TcpLayerHas.has_eq _ _) added
      (.kept (TcpLayerHas.has_eq _ _) (Or.inr (Or.inl takes))) (.ignored takes)
      (finStep textPos) limit)

end TcpLayerArriveNoText
