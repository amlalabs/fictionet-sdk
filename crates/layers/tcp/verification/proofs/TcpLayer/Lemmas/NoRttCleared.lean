import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Recoverable.Host.Lists

/-! # No connection log clears the RTT estimate (`TcpLayerTopNoRttCleared`)

`TcpTopInv.only_logged` (`OnlyLogged`): no record event of the native history is
`.rttCleared`; every step proves it of the events it adds, so `rtt_cleared` never
stands there.
`noRttCleared_of_hostReads` reads it into every connection log of every record: an entry of
an incarnation's log is an event of the record (`rtt_cleared_origin`: reopen only synthesizes
a received segment, a carried prefix comes from an earlier log of the record). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopNoRttCleared

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

/-- Every connection log of a record holds no `.rttCleared` entry. -/
theorem noRttCleared_of_hostReads {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (logged : OnlyLogged (toHostLog l)) {nm : Nat} (hnm : nm ∈ names (toHostLog l))
    {inc : Inc Msg} (hmem : inc ∈ cs nm) :
    ∀ e ∈ entries inc.log, ∀ t, e ≠ .rttCleared t := by
  intro e he t heq
  subst heq
  obtain ⟨tag, member, shape⟩ := TcpLayerTopHandshakeHostLog.rtt_cleared_origin
    (hR.1 _ hnm) hmem he
  exact logged.no_rtt_cleared _ tag t (TcpLayerTopRecoverable.mem_subLog member) shape

#print axioms noRttCleared_of_hostReads

end TcpLayerTopNoRttCleared
