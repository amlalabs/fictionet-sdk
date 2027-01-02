import StackProofs.Effect.Sockets.FailedV6
import StackProofs.Top.Driven.IfaceChain
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.PollRelation

/-! # A failed lookup reaches both transports -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack Machines.Calls
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P D A
local notation "Hosts" => TransportPair TM UM B G C O U P D A
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "PairOps" => transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst UdpMem

abbrev socketPair (s : Socks) (turn chosen holder : layer.Turn) : Hosts :=
  ⟨s.tcp.host, fictionet_layer_tcp.PROTOCOL, s.udp.udp, fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩

/-- The socket set's `failed_v6` is the pair's. -/
theorem pair_failed_v6_socket_eq {s after : Socks} (turn chosen holder : layer.Turn) {now : U64} {hop : U128}
    (run : (socketUpper tcp udp).failed_v6 s now hop = ok after) :
    (PairOps).LayerInst.failed_v6 (socketPair s turn chosen holder) now hop = ok (socketPair after turn chosen holder) := by
  obtain ⟨_, _, tcpStep, udpStep, rfl⟩ := StackEffect.socket_failed_v6_iff.mp run
  dsimp only [transportsTakes, socketPair,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.failed_v6
  simp only [tcpStep, udpStep, Std.bind_ok]

end StackGlue.Poll
