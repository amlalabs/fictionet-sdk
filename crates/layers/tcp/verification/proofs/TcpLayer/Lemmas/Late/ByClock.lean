import TcpLayer.Lemmas.Late.Moved
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Timers.Finished.WakeFarFacts

/-! # No reading of the log is ahead of the host's clock -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  {cs : Nat → List (Inc Msg)}

/-- A segment sent or received, or a user call, of any connection in any reading came at or before the
host's clock. -/
theorem moves_by_clock (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    {e : Entry Msg} (there : e ∈ entries inc.log) (moves : Moves e) : e.time ≤ s.clock.val := by
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨e', inside, moves', late⟩ :=
    moved_events (reads.1 nm named) k inc at_ ⟨e, there, moves, Nat.le_refl _⟩
  obtain ⟨x, among, time⟩ := event_of_moves inside moves'
  obtain ⟨tagged, own, rfl⟩ := List.mem_map.mp among
  exact late.trans (rel.clock_inv.host_time_le _ (TcpLayerTopRecoverable.mem_subLog own) _ time)

/-- The time TIME-WAIT counts from is at or before the host's clock. -/
theorem anchor_by_clock (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm) :
    twAnchor inc.agreed inc.proto ≤ s.clock.val :=
  TcpLayerTopTimersFinished.twAnchor_le_of_all_le _ _ _ fun _ there =>
    Uniq.proto_event_time_le reads rel.clock_inv.host_time_le named member there

end TcpLayerLetGo
