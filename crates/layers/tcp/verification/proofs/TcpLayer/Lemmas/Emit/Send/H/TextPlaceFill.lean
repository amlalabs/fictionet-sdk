import TcpLayer.Lemmas.Emit.Plan.Window
import TcpLayer.Lemmas.Emit.Send.Ctx

/-! # Row emit: where the text of an emitted segment lies

`text_place_of_ctx`: text goes only once our SYN is acknowledged, so a window is set; it lies in the
open window of the row, or is the octet at SND.UNA sent before (`plan_window`). The window rules of
the text read it (`dataWindow_of_ctx`, `offeredEdge_of_ctx`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopEmitPlanWindow (PlanInWindow plan_window)

set_option autoImplicit false

namespace TcpLayerTopEmitSendHTextPlaceFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- Text goes only once our SYN is acknowledged: before that there is none to send. -/
theorem iss_lt_una_of_text
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (some_ : 0 < s'.built.plan.text.val) : row.send.iss.val < row.send.una.val := by
  obtain ⟨starts, ends, -⟩ := C.hspan some_
  have least : row.send.iss.val ≤ row.send.una.val := C.ready.iss_una
  refine lt_of_le_of_ne least fun same => ?_
  have atIss : row.send.una = row.send.iss := UScalar.eq_of_val_eq same.symm
  have empty : row.send_buffer.len ≠ 0#usize := fun none => by
    have : row.send_buffer.len.val = 0 := by rw [none]; rfl
    omega
  rcases (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2 atIss with state | state | state | state
  · rw [(C.hff.synSent_only state).1] at some_; cases some_
  · rw [C.hff.synRecv_no_text state] at some_; cases some_
  · exact empty (C.hrm0.syn_unacked_no_text C.hft atIss state)
  · exact empty (C.hreads.closing_no_text state atIss)

/-- The text of an emitted segment: its first octet, and its place in the row's window. -/
theorem text_place_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (some_ : 0 < s'.built.plan.text.val) :
    seg.firstDataSeq = UInt32.ofNat s'.built.plan.seq.val ∧
      row.send.una.val ≤ s'.built.plan.seq.val ∧
      row.state ≠ .TimeWait ∧ row.send.iss.val < row.send.max.val ∧
      (sndState inc.agreed inc.proto).wnd ≠ none ∧
      (s'.built.plan.seq.val + s'.built.plan.text.val ≤
          row.send.una.val + TcpEffect.openWindow row.send ∨
        (s'.built.plan.text.val = 1 ∧ s'.built.plan.seq.val = row.send.una.val ∧
          sentBefore inc.agreed inc.proto (UInt32.ofNat row.send.una.val) = true)) := by
  obtain ⟨starts, ends, noSyn⟩ := C.hspan some_
  have acked := iss_lt_una_of_text C some_
  have unaMax : row.send.una.val ≤ row.send.max.val := C.ready.una_max
  have sent : row.send.iss.val < row.send.max.val := by omega
  have synAcked := (C.hrm0.snd_sync C.hft sent).2.2.2.1
  refine ⟨?_, starts, C.ready.occupied_not_time_wait (.inl some_), sent, fun unset => ?_, ?_⟩
  · rw [Segment.firstDataSeq, C.hsyn.trans noSyn, C.hseq]; rfl
  · have := SendStream.synAcked_false_of_wnd_none inc.agreed inc.proto unset
    rw [synAcked] at this
    exact absurd acked (of_decide_eq_false this)
  obtain ⟨source, same, -, planned⟩ := C.ready.plan_origin some_
  have sameSend : source.incarnation.send = row.incarnation.send := same
  have place := plan_window _ _ _ _ source _ planned (by rw [sameSend]; exact C.ready.next_max)
  rw [PlanInWindow, sameSend] at place
  rcases place with none | inside | ⟨one, atUna, outstanding⟩
  · omega
  · exact .inl inside
  · refine .inr ⟨one, le_antisymm atUna starts, ?_⟩
    have first : textStart row = row.send.una.val := by unfold textStart; omega
    rw [C.hrm0.sent_before C.hft row.send.una.val first.le (by rw [Nat.lt_min]; omega)]
    exact decide_eq_true outstanding

end TcpLayerTopEmitSendHTextPlaceFill
