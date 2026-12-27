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

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P D A
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P D A
local notation "Hosts" => TransportPair TM UM B G C O U P D A
local notation "Udp" => fictionet_layer_udp.Udp UM U P D A
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "PairOps" => transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst UdpMem

abbrev socketPair (s : Socks) (turn holder : layer.Turn) : Hosts :=
  ⟨s.tcp.host, fictionet_layer_tcp.PROTOCOL, s.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩

/-- The resolution callback preserves the number of named UDP sockets
through every report, including the errors written to a socket's entry. -/
theorem socket_failed_v6_fields
    {s after : Socks} {now : U64} {hop : U128}
    (run : (socketUpper tcp udp).failed_v6 s now hop = ok after) :
    ∃ failed : Udp,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp.host now hop = ok after.tcp.host ∧
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        UdpMem s.udp.udp now hop = ok failed ∧
      UdpSendErrorDrain UdpMem now failed after.udp.udp ∧ after.udp.count = s.udp.count := by
  obtain ⟨host, failed, reports, told, lost, pulls, noted, eq⟩ := socket_failed_v6_eq run
  exact ⟨failed, told.trans (by rw [eq]), lost, pulls.toDrain, noted.count_eq⟩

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

/-- Project the exact socket callback to the pair's resolution failure and
a finite drain. Writing an error to the socket's entry keeps the UDP layer. -/
theorem socket_failed_v6_drain
    {s after : Socks} (turn holder : layer.Turn) {now : U64} {hop : U128}
    (run : (socketUpper tcp udp).failed_v6 s now hop = ok after) :
    ∃ failed : Udp,
      (PairOps).LayerInst.failed_v6 (socketPair s turn holder) now hop =
        ok { socketPair after turn holder with second := failed } ∧
      UdpSendErrorDrain UdpMem now failed after.udp.udp :=
  let ⟨failed, _, pair, pulls, _⟩ := socket_failed_v6_reported tcp udp turn holder run
  ⟨failed, pair, pulls.toDrain⟩

#print axioms socket_failed_v6_fields
#print axioms socket_failed_v6_drain

end StackGlue.Poll
