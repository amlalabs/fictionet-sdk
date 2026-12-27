import TcpLayer.Effect.Tcp.HeldTextWaits
import TcpLayer.Lemmas.RowsInvPlus.Prepare.PersistMoved
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvWaited
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

/-! # One turn of the walk of `Tcp::held_text_waits` (`held_row`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The row the walk leaves at the host's clock keeps the clauses of its slot. -/
private theorem slotInv_heldRow {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {clk : U64} {ro ao : Bool}
    {i : Usize} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i
      (TcpEffect.heldRow clk row) := by
  have behind := h.row_now_le
  unfold TcpEffect.heldRow
  split
  · rename_i owes
    exact TcpLayerTopTimersOfferRow.slotInv_waited
      (TcpLayerTopTimersTickNow.slotInv_now_bump h (by split <;> omega) (by split <;> omega)) owes
  · exact h

/-- The walk writes the row at `i` back, and the log stays. -/
theorem held_row {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {count i : Usize}
    {slot : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (inside : i.val < count.val)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (slot, back)) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { s with rows := back (slot.map (TcpEffect.heldRow s.clock)) } l h := by
  cases slot with
  | none =>
    rw [Option.map_none, laws.rows.2.2.2 _ _ _ read]
    exact H
  | some row =>
    obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
    obtain ⟨_, _, got, again⟩ := laws.rows.1 s.rows i
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans read)
    have slot : SlotSome mem s i row := ⟨count, counted, inside, got⟩
    have kept := slotInv_heldRow
      (TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due slot)
    obtain ⟨now, persist, wake, later, shape, synced⟩ := TcpEffect.heldRow_shape s.clock row
    rw [Option.map_some, shape]
    rw [shape] at kept
    exact persist_moved H.toRel reads rows notBefore due slot
      (TcpLayerTopTimersProgress.offer_slot_update mem (laws := laws) read) later (synced.imp_right And.left) kept

end TcpLayerTopRowsInvPlusPrepare
