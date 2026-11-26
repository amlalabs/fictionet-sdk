import TcpLayerTopHandshakeArrivalRoute
import TcpLayerTopHandshakeOpen
import TcpLayerTopHandshakeStatusSet
import TcpLayerTopHandshakeSynSentFolded

open Aeneas.Std
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArrivalRoute
open TcpLayerTopHandshakeSynSentFolded

set_option autoImplicit false

namespace TcpLayerTopHandshakePhase

/-- Assemble the handshake dispatcher and native host calls using the shared
prepare fact and the two connected handshake leaves. -/
theorem phase_one_handshake {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (prepare : ∀ {s l h} (now : U64), TcpTopRel mem laws config key s l h →
      s.owed_len.val = ((owedLaw laws).view s.owed).length →
      OwesPrepare (tcpTakes mem) s now)
    (synSent : ∀ {s l h} (now : U64), TcpTopRel mem laws config key s l h →
      SynSentRemainder mem laws config key s l h now)
    (synReceived : ∀ {s l h} (now : U64), TcpTopRel mem laws config key s l h →
      ConnectedHandshakeArrival mem laws config key s l h now .SynReceived) :
    Phase1Handshake mem laws config key where
  arrive_handshake now input rel phase :=
    arrive_phase_one now input rel phase (prepare now rel)
      (connected_synSent_of_remainder rel (prepare now rel) (synSent now rel)) (synReceived now rel)
  call_open_active now row la lp ra rp data out rel :=
    TcpLayerTopHandshakeOpen.call_open_active_impl now row la lp ra rp data out rel
  call_open_passive now row lp bound data out rel :=
    TcpLayerTopHandshakeOpen.call_open_passive_impl now row lp bound data out rel
  call_status := TcpLayerTopHandshakeStatusSet.call_status_impl
  call_set := TcpLayerTopHandshakeStatusSet.call_set_impl

#print axioms phase_one_handshake

end TcpLayerTopHandshakePhase
