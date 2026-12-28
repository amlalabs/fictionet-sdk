import TcpLayer.Effect.Output.ProbeAt
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits

/-! # The wait for the window when a tick finds the first probe not due yet

The persist timer ran out for another reason, and runs on to the time of the probe (`TcpEffect.probeTimed`). That may be
later than before, so no frame carries the clause. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {M : Type} {row : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)}

/-- `shut`: with nothing in flight the window of the log is closed, as it is on the row. -/
theorem WindowWaits.early (kept : WindowWaits row a log) (unprobed : row.retrans.probe_ms = 0#u64)
    (ran : row.timers.persist ≠ seq.FAR) (since : row.retrans.una_since.val ≤ row.now.val)
    (shut : ¬ RestedWith false a log) {wake : U64} :
    WindowWaits { row with incarnation.timers := { row.timers with persist := TcpEffect.probeAt row, wake } } a log :=
  have none_ (waits : TextWaits a log) : False := shut ⟨⟨waits.1.1, waits.1.2.1⟩, waits.2.2⟩
  have at_ : (TcpEffect.probeAt row).val ≤ row.retrans.una_since.val + (TcpEffect.rtoMs row).val := by
    rw [TcpEffect.probeAt_of_unprobed unprobed, core.num.U64.saturating_add_val_eq]; exact Nat.min_le_right _ _
  { kept with
    closed := fun live waits => (kept.closed live waits).frame rfl
      { ready := id, persist := .inr ⟨unprobed, .inr (at_.trans (Nat.add_le_add_right since _)), .inr (.inr (.inr (.inl at_)))⟩ }
    calm := fun live rested none_ => absurd (kept.calm live rested none_).persist ran
    text := fun k x m stood at_ => (none_ stood.now).elim
    put_off := fun _ waits _ => (none_ waits).elim
    timed := fun _ rested _ => absurd rested shut
    opening := fun opens => absurd (kept.opening opens) ran }

end TcpLayerTopInv
