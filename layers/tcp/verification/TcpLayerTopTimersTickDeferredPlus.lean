import TcpLayerTopTimersTickResidual
import TcpLayerTopRowsInvPlusPrepare

/-! # The waiting deferred first-send ticks over the carried records

The two deferred ticks that run `retransmit_timeout` with SND.UNA = SND.MAX, `unheld`
(`TickDeferredDue`) and `heldExpiry` (`TickHeldDeferred` with the retained deadline due),
keep `RowsInvPlus`: `TcpLayerTopTimersTickDeferredReceipt` proves the row records of every
outcome (the waiting backoff, the R2 abort, the return to LISTEN, the return to TIME-WAIT).
The inputs are the deferred-origin facts of the carried rows (`DeferredOriginResidual`) and,
for a return to TIME-WAIT, the restored row's records (`ReturnTwRecordsInput`, the field the
ordinary R2 return reads from `TickRecordPlusResidual`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowsInvPlusPrepare (SelectedTickReceiptPlus TickRecordPlusResidual)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopTimersTickResidual (DeferredOriginResidual deferredHostInputs_of_rowsInvPlus)
open TcpLayerTopTimersTickDeferredReceipt (tick_deferred_unheld_receipt
  tick_deferred_heldExpiry_receipt)

set_option autoImplicit false

namespace TcpLayerTopTimersTickDeferredPlus

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The unheld deferred tick keeps the carried records** (`TickDeferredDue`). -/
theorem tickDeferredUnheldPlus
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordPlusResidual (mem := mem) laws cs i row (TcpLayerTopTimersChosen.effNow s now)) :
    SelectedTickReceiptPlus (mem := mem) laws config key TickDeferredDue := by
  intro s s' cs l h i r closed rel reads rowsPlus nb due present guard tick
  obtain ⟨out, es, rel', atNow, own, cs', reads', rows', nb', due', off, timed, recs⟩ :=
    tick_deferred_unheld_receipt rel reads rowsPlus.1 nb due present guard
      (deferredHostInputs_of_rowsInvPlus rel rowsPlus (originResidual rel rowsPlus nb due)) tick
  exact ⟨out, es, rel', atNow, own, cs', reads',
    ⟨rows', recs rowsPlus.2 (tickResidual s.clock rel present).return_tw_records⟩,
    nb', due', off, timed⟩

/-- **The held deferred tick whose retained deadline is due keeps the carried records**
(`TickHeldDeferred` and `DeferredDeadlineDue`). -/
theorem tickDeferredHeldExpiryPlus
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordPlusResidual (mem := mem) laws cs i row (TcpLayerTopTimersChosen.effNow s now)) :
    SelectedTickReceiptPlus (mem := mem) laws config key
      (fun row now => TickHeldDeferred row now ∧ DeferredDeadlineDue row now) := by
  intro s s' cs l h i r closed rel reads rowsPlus nb due present guard tick
  obtain ⟨out, es, rel', atNow, own, cs', reads', rows', nb', due', off, timed, recs⟩ :=
    tick_deferred_heldExpiry_receipt rel reads rowsPlus.1 nb due present guard
      (deferredHostInputs_of_rowsInvPlus rel rowsPlus (originResidual rel rowsPlus nb due)) tick
  exact ⟨out, es, rel', atNow, own, cs', reads',
    ⟨rows', recs rowsPlus.2 (tickResidual s.clock rel present).return_tw_records⟩,
    nb', due', off, timed⟩

end

end TcpLayerTopTimersTickDeferredPlus

#print axioms TcpLayerTopTimersTickDeferredPlus.tickDeferredUnheldPlus
#print axioms TcpLayerTopTimersTickDeferredPlus.tickDeferredHeldExpiryPlus
