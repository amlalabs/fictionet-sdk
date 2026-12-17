import TcpLayer.Lemmas.Emit.Plan.FinPlace
import TcpLayer.Lemmas.Emit.Send.Ctx

/-! # Row emit: where the FIN of an emitted segment lies

`fin_place_of_ctx`: the FIN's sequence number is the one after the planned
text, at or past SND.UNA, and it lies before SND.UNA + SND.WND of the row or
is SND.UNA (`plan_fin_place`). The window rules of the FIN read it
(`dataWindow_of_ctx`, `offeredEdge_of_ctx`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx

set_option autoImplicit false

namespace TcpLayerTopEmitSendHFinPlaceFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- The FIN of an emitted segment: its position, and its place in the row's window. -/
theorem fin_place_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (fin : seg.header.flags.fin = true) :
    let position := s'.built.plan.seq.val + s'.built.plan.text.val
    finSeqOf seg = UInt32.ofNat position ∧ row.send.una.val ≤ position ∧
      (position < row.send.una.val + row.send.window.val ∨ position = row.send.una.val) ∧
      row.state ≠ .TimeWait ∧ row.send.window.val ≤ 1073741824 ∧
      row.send.iss.val < row.send.max.val := by
  dsimp only
  have bit : s'.built.plan.flags.val.testBit 0 = true := C.hfin.symm.trans fin
  obtain ⟨-, synClear, starts, -, -⟩ := C.hfinOk bit
  have noSyn : seg.header.flags.syn = false := C.hsyn.trans synClear
  have wf := (C.hRows.slot_wf at_ row C.hslot).connected C.hft
  have position : finSeqOf seg = UInt32.ofNat (s'.built.plan.seq.val + s'.built.plan.text.val) := by
    rw [TcpProtoSpec.SendStream.finSeqOf_eq seg fin]
    unfold Segment.firstDataSeq
    rw [noSyn, C.hseq, C.hdlen]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← UInt32.ofNat_add]
  have occupies : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    intro clear
    have := TcpLayerTopEmitPlanFinPlace.bit0_of_no_syn_fin clear
    rw [this] at bit
    cases bit
  obtain ⟨source, same, -, planned⟩ := C.ready.plan_source (.inr occupies)
  have sameSend : source.incarnation.send = row.incarnation.send := by
    have read := congrArg (fun c : conn.Conn Bf Rn => c.incarnation.send) same
    exact read
  have limits := wf.send_window_limit
  have maxLimit := wf.max_lt_limit
  have unaNext := wf.una_le_next
  have nextMax := wf.next_le_max
  have place := TcpLayerTopEmitPlanFinPlace.plan_fin_place _ _ _ _
    (c := source) ⟨by
      rw [sameSend]
      have := seq.LIMIT_val
      simp only [conn.Conn.send] at limits maxLimit unaNext nextMax
      scalar_tac, by
      rw [sameSend]
      have := seq.LIMIT_val
      simp only [conn.Conn.send] at limits maxLimit unaNext nextMax
      scalar_tac⟩ (by rw [sameSend]; exact nextMax) planned bit
  unfold TcpLayerTopEmitPlanFinPlace.FinPlace at place
  rw [sameSend] at place
  have startsAt : row.send.una.val ≤ s'.built.plan.seq.val := starts
  refine ⟨position, by omega, place, C.ready.occupied_not_time_wait (.inr occupies), limits, ?_⟩
  have issUna : row.send.iss.val ≤ row.send.una.val := wf.iss_le_una
  by_contra none
  have atIss : row.send.next = row.send.iss := UScalar.eq_of_val_eq (by omega)
  have maxIss : row.send.max = row.send.iss := UScalar.eq_of_val_eq (by omega)
  have syn := C.ready.unsent_syn atIss maxIss (C.ready.occupied_not_time_wait (.inr occupies))
  rw [synClear] at syn
  cases syn

end TcpLayerTopEmitSendHFinPlaceFill
