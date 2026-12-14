import RfcFormTcpCalls.Resolution
import TcpLayer.Top.Join.ResolutionFailed

/-! Read the local resolution trace against the native connection rows. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

def WaitersAccounted (s : Tcp M Bf Rn Rw Ow) (waits : Nat → Option Nat) : Prop :=
  ∀ i row, SlotSome mem s i row → row.incarnation.wait_v6 ≠ 0#u64 →
    waits (slotRecordId i row) = some row.incarnation.wait_v6.val

theorem WaitersAccounted.empty {s : Tcp M Bf Rn Rw Ow}
    (clear : ∀ i row, SlotSome mem s i row → row.incarnation.wait_v6 = 0#u64) :
    WaitersAccounted (mem := mem) s (fun _ => none) :=
  fun i row slot marked => (marked (clear i row slot)).elim

/-- The native failure can extend the trace with the reported record
names, then consume the delivered token without losing the origin of
any remaining marker. -/
theorem failed_v6_extends_resolution_trace
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    {history : List ResolutionEvent} {waits : Nat → Option Nat} {count : Usize}
    (now token : U64) (nonzero : token ≠ 0#u64)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (queue : HostQueueInv mem laws s log)
    (trace : ResolutionTrace history waits) (accounted : WaitersAccounted (mem := mem) s waits) :
    ∃ next pending names, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      pendingReports log = some pending ∧
      ResolutionTrace (history ++ [.failed token.val names])
        (resolutionWaitStep waits (.failed token.val names)) ∧
      WaitersAccounted (mem := mem) next (resolutionWaitStep waits (.failed token.val names)) ∧
      let reports := TcpLayerTopTimersRowUnsentCond.recordResolutionReports pending names
      reports.Nodup ∧
      (∀ i row, SlotSome mem next i row →
        (row.reports.pending = true ↔ rowPendingReports row ≠ [])) ∧
      ∀ nm report, (nm, report) ∈ reports ↔
        ∃ i row, SlotSome mem next i row ∧ slotRecordId i row = nm ∧ report ∈ rowPendingReports row := by
  obtain ⟨next, pending, names, run, slots, old, distinct, matched, noDup, flags, members⟩ :=
    failed_v6_report_callback now token countRead queue
  have nonzeroVal : token.val ≠ 0 := fun zero => nonzero (UScalar.eq_of_val_eq zero)
  have valid : (ResolutionEvent.failed token.val names).valid waits := by
    refine ⟨nonzeroVal, distinct, fun nm listed => ?_⟩
    obtain ⟨i, row, seen, id, marker, _⟩ := (matched nm).mp listed
    rw [← id, ← marker]
    exact accounted i row seen (fun zero => nonzero (marker.symm.trans zero))
  refine ⟨next, pending, names, run, old, trace.snoc valid, ?_, noDup, flags, members⟩
  intro i row present marked
  obtain ⟨prior, seen, rfl⟩ := (slots i row).mp present
  by_cases matched : prior.incarnation.wait_v6 = token
  · simp [TcpEffect.failIfWaiting, matched, TcpEffect.failedResolutionRow] at marked
  · have priorMarked : prior.incarnation.wait_v6 ≠ 0#u64 := by
      simpa [TcpEffect.failIfWaiting, matched] using marked
    have current := accounted i prior seen priorMarked
    have different : prior.incarnation.wait_v6.val ≠ token.val :=
      fun eq => matched (UScalar.eq_of_val_eq eq)
    simp [TcpEffect.failIfWaiting, matched, resolutionWaitStep, current, different]

#print axioms failed_v6_extends_resolution_trace

end TcpLayerTopJoin
