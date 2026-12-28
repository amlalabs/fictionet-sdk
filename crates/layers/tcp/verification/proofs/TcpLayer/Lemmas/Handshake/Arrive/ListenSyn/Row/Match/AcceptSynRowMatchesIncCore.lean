import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Match.AcceptSynRowMatchesIncCore.Core

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn
open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}


/-- Recording the donor's send maximum and refreshing the cold mask preserves
the accepted listener's incarnation match. -/
theorem rowMatchesInc_finish_listener_handoff {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)} {nm : Nat}
    {accepted recipient : conn.Conn Bf Rn} {inc : Inc Msg} {previousMax : U64}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm accepted inc)
    (refreshed : conn.Conn.refresh_cold_mask
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with reopen := { from_tw := true, prev_max := previousMax } } = ok recipient) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm recipient inc := by
  obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ refreshed
  rw [shape]
  exact { matched with
    syn_recv_reopened := fun _ _ => rfl
    window_probe_sync := matched.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl rfl }

end TcpLayerTopHandshakeArriveListenSyn
