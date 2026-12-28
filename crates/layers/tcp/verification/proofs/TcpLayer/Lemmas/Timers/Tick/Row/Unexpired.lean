import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc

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
    userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false :=
  userTimeoutExpiredAt_eq_false_of_not_reached matched four open_ (.of_slot slot four ahead notFar) waits
    (fun half => have ⟨state, back⟩ := (TcpEffect.halfOpenPassive_iff row).mp half
      relistens_of_passive_row matched state noWire back)
    fun _ _ _ => .inr (TcpEffect.resendUntil_due due)

end TcpLayerTopTimersTickRow
