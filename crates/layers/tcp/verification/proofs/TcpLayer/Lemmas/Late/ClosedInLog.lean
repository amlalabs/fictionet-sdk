import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Timers.Rto.Rfc.SndStateWnd
import TcpLayer.Lemmas.Timers.Tick.Bridges.TimerExpiryLogKept

/-! # What waits for a closed window by the rules waits on a connection that stands

The rules read `windowWaits` without asking for the peer's SYN. In a log that follows them our SYN is acknowledged only
after the peer's SYN came, so the row clause reads the same wait (`closed_of_windowWaits`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

theorem closed_of_windowWaits {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} (named : nm ∈ names log) {inc : Inc Msg}
    (member : inc ∈ cs nm) (waits : windowWaits inc.agreed (entries inc.log) = true) :
    WaitsClosed inc.agreed (entries inc.log) := by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  have read := waits
  simp only [windowWaits, zeroWindowRegime, Bool.and_eq_true] at read
  have acked := read.1.1.1
  have stands : established inc.agreed (proj (entries inc.log)) = true := by
    rw [established, acked, TcpLayerTopTimersTickBridges.sndState_synAcked_imp_peerSyn _ trace.events_ok acked]
    rfl
  have opened : (sndState inc.agreed (proj (entries inc.log))).iss ≠ none := fun none_ =>
    Bool.false_ne_true ((TcpLayerTopCloseRowEnd.synAcked_of_iss_none _ _ none_).symm.trans acked)
  refine (Rested.windowWaits ⟨stands, ?_⟩).mp waits
  simpa [earliestOutstanding, Option.isSome_iff_ne_none.mpr opened] using read.1.2

end TcpLayerLate
