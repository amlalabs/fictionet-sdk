import FictionetLayerTcp
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Effect.Seq.Constants

/-! # Where the text of a `<SYN,ACK>` starts

On the row a `<SYN,ACK>` has just moved to ESTABLISHED, RCV.NXT is one past
the segment's sequence number (lifted to 64 bits), so the segment's text,
which starts one past its SYN, starts at RCV.NXT. `syn_text_at` states it for
the steps `arrive_text` takes to place the text (`liftSeq`, `readSyn`,
`textAt` of `TcpEffect.ArriveTextRun`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSynTextAt

/-- The text of a segment with SYN, on a row whose RCV.NXT is one past the
segment's sequence number, starts at RCV.NXT. -/
theorem syn_text_at {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) {position textPos : U64}
    {syn : Bool}
    (hnext : c.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
    (liftSeq : seq.lift_seq c.incarnation.recv.next sg.seq = ok position)
    (readSyn : arrive.has sg.flags arrive.SYN = ok syn)
    (textAt : position + core.convert.num.FromU64Bool.from syn = ok textPos) :
    textPos = c.incarnation.recv.next := by
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hseq_lt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨lifted, hlifted, hliftedv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.incarnation.recv.next sg.seq hnext_lt)
  obtain rfl := TcpLayerArrive.ok_inj (hlifted.symm.trans liftSeq)
  rw [TcpLayerArrive.has_syn, hsyn] at readSyn
  obtain rfl := TcpLayerArrive.ok_inj readSyn
  have hlifted_val : lifted.val = seq.CYCLE.val + sg.seq.val := by
    rw [hliftedv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    have hd : (sg.seq.val + 4294967296 - c.incarnation.recv.next.val % 4294967296) % 4294967296 =
        4294967295 := by omega
    rw [hd]
    simp only [show ¬ (4294967295 < 2147483648) by omega, ↓reduceIte]
    omega
  have hadd := TcpLayerArrive.add_ok lifted (core.convert.num.FromU64Bool.from true) textPos textAt
  have hone : (core.convert.num.FromU64Bool.from true).val = 1 := rfl
  exact UScalar.eq_of_val_eq (by omega)

end TcpLayerSynTextAt
