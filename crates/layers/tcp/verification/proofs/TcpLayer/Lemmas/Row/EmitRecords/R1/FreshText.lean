import TcpLayer.Lemmas.Emit.Retrans.Probe
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx

/-! # Text that goes with nothing in flight has no answer yet

The first segment after everything was acknowledged starts at SND.UNA. Into a closed window it asks as a probe does
(`TcpEffect.AsksWindow`), so an answer to older text is none to it (RFC 9293 section 3.8.6.1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopEmitRetransProbe (synMask_zero_iff)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

theorem fresh_text_unanswered
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (acked : row.send.una ≠ row.send.iss) (shut : row.send.window = 0#u64)
    (idle : row.incarnation.send.una.val = row.incarnation.send.max.val)
    (grows : row.incarnation.send.max.val < end1.val) : row'.probe_answered = .No := by
  have wf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
  have high := C.ready.plan_facts.seq_le_max
  have low : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
    C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una wf.una_le_next wf.next_le_max
      (C.hcur.end_ne.mp fun same => by rw [same] at grows; omega)
  have atUna : s'.built.plan.seq = row.incarnation.send.una := UScalar.eq_of_val_eq (by omega)
  have noSyn : s'.built.plan.flags.val.testBit 1 = false :=
    Bool.eq_false_iff.mpr fun syn => acked (atUna.symm.trans (C.hplan.1.syn_at_iss syn).1)
  have asks : TcpEffect.AsksWindow row.incarnation.send s'.built.plan := by
    refine ⟨atUna, or_iff_not_imp_left.mpr fun noText => bne_iff_ne.mp ?_⟩
    rw [arrive.flag_mask_testBit _ _ 0 arrive.FIN_val]
    have ends := C.hcur.end_val
    rw [TcpLayerTopTimersRowEmitActive.synMask_testBit, TcpLayerTopRowEmitRecords.finMask_testBit', noSyn] at ends
    have none_ : s'.built.plan.text.val = 0 := Nat.eq_zero_of_not_pos noText
    by_contra fin
    simp only [Bool.not_eq_true] at fin
    simp only [fin, none_, Bool.false_eq_true, ↓reduceIte] at ends
    omega
  have four : HasFourTuple row.incarnation.state := C.hfour
  have opened : row.incarnation.state ≠ .SynSent := fun opening =>
    acked ((C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).1 (.inl opening))
  refine C.hpost.probe_sent.2 shut ?_ ((synMask_zero_iff _).mpr noSyn) asks
  revert four opened
  cases row.incarnation.state <;> simp [HasFourTuple]

end TcpLayerTopRowEmitRecords
