import TcpLayerTopTimersTickHost
import TcpLayerTopTimersTickCalm

/-! # Phase 4 (`TcpLayerTopTimersTickCalmRel`): a tick that logs nothing keeps `TcpTopRel`

`tick_row_calm_rel`: the arrival tick moves the row clock to `now` (the host clock) and
`Conn::tick` runs in one of the branches that log nothing (`TickCalm`: the delayed ACK,
the persist stop, the idle timers re-armed, no expiry); the row is written back and the
flags raised (`tick_row_for_take_spec`'s non-LISTEN result).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalm

set_option autoImplicit false

namespace TcpLayerTopTimersTickCalmRel

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem tick_row_calm_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state)
    (hcalm : TickCalm { row with now := if now > row.now then now else row.now } now)
    (hack_pos : HasFourTuple row.state → row.state ≠ .SynSent → row.timers.ack ≠ seq.FAR →
      0 < row.recv.unacknowledged.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1) :
    TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) l h := by
  set row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    with hrow0
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hle : row.now.val ≤ row0.now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · rename_i hg; have : row.now.val < now.val := hg; omega
    · exact le_refl _
  have hclk : row0.now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    have := hRel.clock_inv.row_now_le at_ row hslot
    split
    · rw [hnow]
    · exact this
  -- the tick's facts, read from any reading of the log
  have hcalm_of : ∀ (cs : Nat → List (Inc Msg)),
      SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row →
      SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row1 ∧
      row1.state = row0.state ∧ row1.generation = row0.generation ∧ row1.ends = row0.ends ∧
      row1.bound = row0.bound ∧ row1.reset = row0.reset ∧ row1.reports = row0.reports ∧
      row1.retrans.negative_advice_owed = row0.retrans.negative_advice_owed ∧
      (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row0) row0 inc →
        RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row0) row1 inc) :=
    fun cs hold => slotInv_tick_calm _ _ _ _ (slotInv_now_bump hold hle hclk) hft hnow.symm hcalm
      hack_pos hrun
  -- the side facts do not depend on the reading: take them from the one in hRel
  obtain ⟨cs0, _, hRows0, hnb0, hdue0⟩ := hRel.witness
  obtain ⟨_, hst, hgen, hends, hbound, hreset, hrep, _, hdef, hrmi⟩ :=
    hcalm_of cs0 (slotInv_of_invs hRel.clock_inv hRel.host_queue hRows0 hnb0 hdue0 hslot)
  refine rel_of_slot_update hRel hslot hup raiseFlags_ro raiseFlags_ao hgen hends hbound hst hreset
    (by rw [hrep]) (by unfold rowPendingReports; rw [hrep]) hdef
    (fun inc hm => hrmi inc (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)) ?_
  intro cs _ _ hold
  exact slotInv_host (hcalm_of cs hold).1 hup.clock raiseFlags_ro raiseFlags_ao

end

end TcpLayerTopTimersTickCalmRel
