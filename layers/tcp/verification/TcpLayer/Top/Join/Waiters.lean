import TcpLayer.Top.Join.RowsKept

/-! # The IPv6 resolution waiters of the host's rows

`WaitersAccounted s waits`: the resolution log's account `waits` names the token of every
row that waits for one. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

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

theorem WaitersAccounted.of_same_rows {before after : Tcp M Bf Rn Rw Ow}
    {waits : Nat → Option Nat} (same : after.rows = before.rows)
    (accounted : WaitersAccounted (mem := mem) before waits) :
    WaitersAccounted (mem := mem) after waits := by
  intro i row present marked
  apply accounted i row _ marked
  simpa only [SlotSome, same] using present

/-- The row frame of a step carries the log's account of the waiters. -/
theorem WaitersAccounted.of_rowsKept {before after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits) (kept : RowsKept mem before after) :
    WaitersAccounted (mem := mem) after waits := by
  intro i row present marked
  obtain ⟨old, slot, same⟩ := kept.back i row present
  rcases same.marker with gone | token
  · exact (marked gone).elim
  · rw [same.id_eq, token]
    exact accounted i old slot (fun zero => marked (token.trans zero))

end TcpLayerTopJoin
