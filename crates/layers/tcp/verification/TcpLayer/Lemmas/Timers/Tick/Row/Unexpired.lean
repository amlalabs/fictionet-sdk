import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # At a retransmission expiry that `idle_due` let through, the user timeout has not expired in the log -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickRow

theorem unexpired_at_retransmit {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) {nm : Nat}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) (waits : WaitsAgree row inc)
    (noWire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    (ahead : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val))
    (notFar : ¬ idleUtAtFar row now)
    (due : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val) :
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false := by
  by_cases answered : probesAnswered inc.agreed inc.proto = true
  · exact TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_probes_answered _ _ _ answered
  refine userTimeoutExpiredAt_eq_false_of_not_reached now matched four open_ slot.slot_wf.idle_off_iff
    (fun on => (slot.idle_deadlines_exact.2.2.2.1 on).2) ahead (fun atFar set waiting later same => ?_)
    (fun half => (slot.syn_una_iss_sync four).1 (.inr ((TcpEffect.halfOpenPassive_iff row).mp half).1))
    (fun half => have ⟨state, back⟩ := (TcpEffect.halfOpenPassive_iff row).mp half
      relistens_of_passive_row matched state noWire back)
    waits (fun _ _ _ => .inr (TcpEffect.resendUntil_due due))
  have positive : 0 < seq.FAR.val := by rw [seq.FAR_val]; decide
  have limit : row.user_timeout_ms.val < seq.FAR.val := by
    have := slot.slot_wf.user_timeout_ms_ok.resolve_left set
    omega
  exact notFar ⟨atFar, limit, four, open_,
    fun probe => answered (((matched.alive_sync four).2.2.1 open_).mp ⟨probe.1, probe.2.1⟩), later, waiting,
    by rw [atFar]; omega⟩

end TcpLayerTopTimersTickRow
