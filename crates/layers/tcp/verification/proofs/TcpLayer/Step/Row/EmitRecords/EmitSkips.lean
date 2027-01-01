import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitEmpty
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.Sack.RunsFree
import TcpLayer.Lemmas.Sack.PlanUnsacked
import TcpLayer.Lemmas.Timers.Row.Emit.Stream.Push

/-! # The segment a row sends carries no reported text (`emit_skips`) -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
  {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx sent : Tx} {more : SendMore} {end1 : U64}

/-- For the places of the connection's run table. -/
theorem emit_skips
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx
      more end1)
    (carries : sent.seg = seg) :
    SackedSkipAtSend (config.runs (slotRecordId at_ row)) inc.agreed (entries inc.log) sent := by
  intro run counted y within
  rw [carries, C.hdlen] at within
  have text : 0 < s'.built.plan.text.val := Nat.pos_of_ne_zero fun none => by
    rw [none, TcpLayerTopDataProcPos.inRange32_iff_nat] at within
    exact Nat.not_lt_zero _ within
  obtain ⟨low, queued, noSyn⟩ := C.hspan text
  have slot := C.hRowsP.1.slot_wf at_ row C.hslot
  have open_ : row.state ≠ .TimeWait := fun waits => by
    rw [TcpLayerTopCloseArriveCommon.timeWait_empty C.hR C.hRowsP.1 C.hNB C.hslot waits] at queued
    exact absurd (queued.trans (Nat.add_zero _).le) (by omega)
  rw [TcpHostConfig.runs, ← slot.sacked_rows (LetGo.not_of_live open_ fun over => by
    have four := C.hfour; rw [over] at four; exact four)] at counted
  have live := slot.connected C.hfour
  have board := slot.sack_board
  have records := C.hRowsP.sack (inc := inc) C.hslot (by rw [C.hcs_nm]; simp)
  have cursor := records.cursor C.hfour
  have unaMax := live.una_le_next.trans live.next_le_max
  have rxt (first : row.incarnation.resend = .First) (sent : row.incarnation.send.una.val < row.incarnation.send.max.val) :
      row.incarnation.send_cold.rxt.val ≤ row.incarnation.send.una.val :=
    (records.first_owed C.hfour first sent).elim (·.2.2.1) (cursor.mark.trans ·.2)
  have hot (clear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) : row.sacked.len.val = 0 :=
    Nat.eq_zero_of_not_pos fun held => (C.hRowsP.1.cold_mask_sound at_ row C.hslot).1 (by simp [coldTx, held])
      (by simpa using congrArg UScalar.val clear)
  obtain ⟨source, same, -, planned⟩ := C.ready.plan_source (.inl text)
  have free : TcpLayerSackInv.Unsacked (runsLaw laws) row.sacked s'.built.plan.seq.val
      (s'.built.plan.seq.val + s'.built.plan.text.val) := by
    rw [← same] at board cursor unaMax rxt hot ⊢
    exact TcpLayerSackInv.plan_unsacked (row := source) board (cursor.of_same id rfl rfl rfl) planned unaMax rxt hot
  have window := live.send_room.1
  have size := TcpLayerTopTimersRowEmitStreamPush.ready_text_le _ _ _ _ row s'.built hd.len C.ready C.hspan
  have atMost := C.ready.plan_facts.seq_le_max
  refine TcpLayerTopRowSack.RunsAre.free (U := row.incarnation.send.una.val)
    (M := row.incarnation.send.max.val + 65535) (by dsimp only [conn.Conn.send] at window; omega)
    (records.sack_runs C.hfour open_) board.apart
    (fun q member => ⟨(board.above q member).le, (board.within q member).2.trans (Nat.le_add_right _ _)⟩)
    ⟨low, by omega⟩ free run counted y ?_
  rwa [TcpProtoSpec.Segment.firstDataSeq, C.hsyn, noSyn, C.hseq] at within

end TcpLayerTopRowEmitRecords
