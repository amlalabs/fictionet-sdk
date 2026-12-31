import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Effect.Conn.MatchesName

/-! # The last log of a live row's name

What every step on a live row reads first: the last connection log of its name, the row
against it, its trace, and that nothing in it is later than the call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataRelOnTime

set_option autoImplicit false

namespace TcpLayerTopDataUserHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type}

theorem live_last
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    {nm : fictionet_interface_streams.tcp.TcpName}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s nm.row row)
    (owned : TcpEffect.ownsName row nm.generation) (live : row.state ≠ .Closed) :
    ∃ init last, cs (tcpNameId nm) = init ++ [last] ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row last ∧
      row.generation.val > 0 ∧
      (∀ net, network last.pair = some net →
        EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (tcpNameId nm)) deviceMtu) key net 0 tcpEndpointConfig
          last.agreed (entries (last.carried ++ last.own)) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (last.own.any Ev.isRebuilt)) ∧
      ∀ x ∈ entries (last.carried ++ last.own),
        x.time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  have id_ : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId tcpNameId; rw [owned.1]
  obtain ⟨last, is, matched, positive⟩ : ∃ inc, (cs (tcpNameId nm)).getLast? = some inc ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row inc ∧ row.generation.val > 0 := by
    rw [← id_]
    cases state : row.state with
    | Closed => exact absurd state live
    | Listen => exact ((hrows.slot_wf nm.row row slot).listener state).2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hrows.connected slot (by simp [HasFourTuple, state])).matched
  obtain ⟨init, split⟩ := List.getLast?_eq_some_iff.mp is
  have member : last ∈ cs (tcpNameId nm) := by rw [split]; simp
  refine ⟨init, last, split, matched, positive, fun net known => ?_, fun x listed => ?_⟩
  · obtain ⟨net0, known0, _, trace⟩ := (hreads.1 (tcpNameId nm) matched.in_names).2.2.2.2.2.2.2.2 last member
    rw [known] at known0
    obtain rfl := Option.some.inj known0
    exact trace
  · have bound := inc_entries_time_le_of_host_le hreads hrel.clock_inv.host_time_le matched.in_names last member x listed
    rw [hrel.clock_inv.clock_eq] at bound
    exact Nat.le_trans bound (latest_le_clock l now)

#print axioms live_last

end TcpLayerTopDataUserHelpers
