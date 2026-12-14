import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainCore
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PathWritten
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRowPathMss

/-! # The plain lost step from the host after the path write

Owner ruling (a): native `too_large_chosen` runs `limit_segment` (the path MSS alone) and then
`unsent_chosen`, which does not read the path MSS. Piece A (`path_write_step`) leaves the host
`{ s' with rows := back (some (setPath pm row)) }`, the segment still chosen (`PathWritten`).
This file is piece B: `plain_unsent_core` from that host. The chosen row there is
`setPath pm row`, chosen by the same `prepare` (`ChosenRow.path_mss`), and the invariants are
`PathWritten`'s. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopFrameHost (recordId_eq slot_at)
open TcpLayerTopTimersRowEmit (ChosenRow)
open TcpLayerSentFrame (setPath)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The plain step of `Layer.unsent` on the chosen row after its path MSS was written, but the
calls kept: `plain_unsent_core` from the host `path_write_step` leaves. -/
theorem plain_unsent_core_from_path
    {s' : Tcp M Bf Rn Rw Ow} {L esA : List (CallsEv Msg)} {h : List LayerEv}
    {cs cs2 : Nat → List (Inc Msg)} {t : Nat}
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (f : Nr) (row : conn.Conn Bf Rn) (pm : U64)
    (C : ChosenRow mem s' at_ hd row)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (backCount : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (backRow : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (turn' : Usize)
    (turnBound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n →
      0 < n.val → turn'.val < n.val)
    (init : List (Inc Msg)) (inc next : Inc Msg)
    (W : PathWritten mem laws config key cookieKey deviceMtu s'
      { s' with rows := back (some (setPath pm row)) } cs cs2 L esA h t at_ row (setPath pm row)
      init inc next) :
    ∃ (after : conn.Conn Bf Rn) (tx : Tx) (more : SendMore),
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (setPath pm row) s'.built s'.clock = ok after ∧
      tx.t = s'.clock.val ∧
      List.Forall₂ tcpReading.down (downs ([.down (.request hd.requested), .unsent f] : List LayerEv))
        ([CallsEv.unsentSeg (slotRecordId at_ row) next.pair tx more (tcpRefusalOf f)].flatMap
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).down) ∧
      PlainOut mem laws config key cookieKey deviceMtu
        { s' with rows := back (some (setPath pm row)) }
        { s' with
          rows := back (some (TcpLayerTopTimersBurst.unsentAfterSent
            (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after)),
          turn := turn', prepared := .Nothing }
        cs2 (TcpLayerTopTimersTickReads.csAppend cs2 (slotRecordId at_ row) init next
          [.entry (.sent tx more)])
        (L ++ esA) (CallsEv.unsentSeg (slotRecordId at_ row) next.pair tx more (tcpRefusalOf f))
        s'.clock.val at_ (setPath pm row)
        (TcpLayerTopTimersBurst.unsentAfterSent (TcpLayerTopTimersBurst.planOccupies s'.built.plan)
          after)
        init next (Inc.appendOwn next [.entry (.sent tx more)]) tx := by
  have slotA := slot_at W.step
  have sameId : slotRecordId at_ (setPath pm row) = slotRecordId at_ row := recordId_eq W.step
  have chosen : ChosenRow mem { s' with rows := back (some (setPath pm row)) } at_ hd
      (setPath pm row) :=
    C.path_mss pm C.selected slotA rfl rfl
  have countA : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some (setPath pm row))) :=
    fun x => (backCount x).trans (backCount _).symm
  have rowA : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x)
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some (setPath pm row))) j := by
    intro x j
    rw [backRow, backRow]
    by_cases at_j : j = at_ <;> simp [at_j]
  have turnA : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      (back (some (setPath pm row))) = ok n → 0 < n.val → turn'.val < n.val := by
    intro n counted
    rw [backCount] at counted
    exact turnBound n counted
  have last : cs2 (slotRecordId at_ (setPath pm row)) = init ++ [next] := by
    rw [sameId]; exact W.step.cs'_nm
  have core := plain_unsent_core hd at_ W.inv f (setPath pm row) chosen back countA rowA turn'
    turnA cs2 W.reads W.rows W.notBefore W.due init next last
  rw [sameId] at core
  exact core

end TcpLayerTopAssemblyDischarges
