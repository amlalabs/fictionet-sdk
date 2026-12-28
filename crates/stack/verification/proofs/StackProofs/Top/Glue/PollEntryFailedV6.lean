import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.SocketIcmp
import StackProofs.Top.Driven.Seams

/-! A resolution failure reaches both transports. The socket callback
drains UDP send errors before notifying the pair that it can send again. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack Machines.Calls
open StackDriven.Prepare (networkTakes transportsTakes linkTakes ipTakes linkTold ipLearns)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P D A
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P D A
local notation "Hosts" => TransportPair TM UM B G C O U P D A
local notation "Udp" => fictionet_layer_udp.Udp UM U P D A
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "PairOps" => transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst UdpMem

abbrev socketPair (s : Socks) (turn holder : layer.Turn) : Hosts :=
  ⟨s.tcp.host, fictionet_layer_tcp.PROTOCOL, s.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩

/-- The callback is the pair's resolution failure and then the pulls of UDP's refusals, each noted in the entry of its
row. TCP's entries stay. -/
theorem socket_failed_v6_reported
    {s after : Socks} (turn holder : layer.Turn) {now : U64} {hop : U128}
    (run : (socketUpper tcp udp).failed_v6 s now hop = ok after) :
    ∃ (failed : Udp) (reports : List UdpLayerSim.Ab),
      (PairOps).LayerInst.failed_v6 (socketPair s turn holder) now hop =
        ok { socketPair after turn holder with second := failed } ∧
      UdpRefusalPulls UdpMem now failed reports after.udp.udp ∧
      UdpSetAfter udp s.udp after.udp after.udp.udp reports ∧ after.tcp.entries = s.tcp.entries := by
  obtain ⟨host, failed, reports, tcpStep, udpStep, pulls, noted, same⟩ := socket_failed_v6_eq run
  replace tcpStep := tcpStep.trans (congrArg ok (congrArg (·.tcp.host) same).symm)
  refine ⟨failed, reports, ?_, pulls, noted, congrArg (·.tcp.entries) same⟩
  dsimp only [transportsTakes, socketPair,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.failed_v6
  simp only [tcpStep, udpStep, Std.bind_ok]

end StackGlue.Poll
