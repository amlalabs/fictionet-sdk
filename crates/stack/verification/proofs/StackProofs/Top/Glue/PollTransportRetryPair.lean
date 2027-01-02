import StackProofs.Top.Driven.IfaceChain
import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.TcpPrepare
import StackProofs.Top.Glue.PollUdpFallback

/-! Upper-pair retry bridges on `socketPair` for preferred TCP (`turn = .First`)
and preferred UDP (`turn = .Second`), covering both refusal (`unsent`) and
deferral (optional `waiting_for_v6` followed by `deferred`).

Each bridge lifts the actual selected component equations directly to the
joined `(transportsTakes TcpMem UdpMem).LayerInst` operations at the native
`tick` and `token`, matching the generated `layer.Pair`'s intermediate turn and
holder, switching the turn on refusal alone, preserving the opposite
transport and holder, and requiring zero lower prepare or quiet premise.
Feeds `UpperRetry`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section TransportRetryPair

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O)
variable (udp : sockets.UdpMemory UM UE U P Rows Addr)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => fictionet_layer_tcp.Tcp TM B G C O
local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "PairOps" => transportsTakes TcpMem UdpMem

/-! ## Section 1: Atomic `socketPair` retry-step helpers -/

/-- Preferred TCP (`turn = .First`) refusal (`unsent`) on `socketPair` updates
only `tcp.host`, preserves `udp.udp` and `holder`, and switches the turn to
`.Second`. -/
theorem pair_unsent_first {s : Socks} {afterTcp : Tcp} (holder : layer.Turn)
    {tick : U64} {why : SendRefusal}
    (unsent : (tcpLayer TcpMem).unsent s.tcp.host tick why = ok afterTcp) :
    (PairOps).LayerInst.unsent (socketPair s .First .First holder) tick why =
      ok (socketPair { s with tcp := { s.tcp with host := afterTcp } } .Second .First holder) := by
  dsimp only [transportsTakes, socketPair,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent
    TcpMem s.tcp.host tick why = ok afterTcp at unsent
  simp only [unsent, uncurry_apply_pair, ↓reduceIte, Std.bind_ok]

/-- Preferred UDP (`turn = .Second`) refusal (`unsent`) on `socketPair` updates
only `udp.udp`, preserves `tcp.host` and `holder`, and switches the turn to
`.First`. -/
theorem pair_unsent_second {s : Socks} {afterUdp : Udp} (holder : layer.Turn)
    {tick : U64} {why : SendRefusal}
    (unsent : (udpLayer UdpMem).unsent s.udp.udp tick why = ok afterUdp) :
    (PairOps).LayerInst.unsent (socketPair s .Second .Second holder) tick why =
      ok (socketPair { s with udp := { s.udp with udp := afterUdp } } .First .Second holder) := by
  dsimp only [transportsTakes, socketPair,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent
    UdpMem s.udp.udp tick why = ok afterUdp at unsent
  simp only [unsent, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]

/-- Optional IPv6 resolution recording (`waiting_for_v6`) for preferred TCP
(`turn = .First`) on `socketPair` updates only `tcp.host` while keeping
`udp.udp`, `turn = .First`, and `holder` unchanged. -/
theorem pair_waiting_for_v6_first {s : Socks} {marked : Tcp} (holder : layer.Turn)
    (token : Option U128)
    (waiting : (match (generalizing := false) token with
      | none => ok s.tcp.host
      | some t => (tcpLayer TcpMem).waiting_for_v6 s.tcp.host t) = ok marked) :
    (match (generalizing := false) token with
      | none => ok (socketPair s .First .First holder)
      | some t => (PairOps).LayerInst.waiting_for_v6 (socketPair s .First .First holder) t) =
      ok (socketPair { s with tcp := { s.tcp with host := marked } } .First .First holder) := by
  cases token with
  | none =>
    cases Library.ok_inj waiting
    rfl
  | some t =>
    dsimp only [transportsTakes, socketPair,
      layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
      TcpMem s.tcp.host t = ok marked at waiting
    simp only [waiting, Std.bind_ok]

/-- Optional IPv6 resolution recording (`waiting_for_v6`) for preferred UDP
(`turn = .Second`) on `socketPair` updates only `udp.udp` while keeping
`tcp.host`, `turn = .Second`, and `holder` unchanged. -/
theorem pair_waiting_for_v6_second {s : Socks} {marked : Udp} (holder : layer.Turn)
    (token : Option U128)
    (waiting : (match (generalizing := false) token with
      | none => ok s.udp.udp
      | some t => (udpLayer UdpMem).waiting_for_v6 s.udp.udp t) = ok marked) :
    (match (generalizing := false) token with
      | none => ok (socketPair s .Second .Second holder)
      | some t => (PairOps).LayerInst.waiting_for_v6 (socketPair s .Second .Second holder) t) =
      ok (socketPair { s with udp := { s.udp with udp := marked } } .Second .Second holder) := by
  cases token with
  | none =>
    cases Library.ok_inj waiting
    rfl
  | some t =>
    dsimp only [transportsTakes, socketPair,
      layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
      UdpMem s.udp.udp t = ok marked at waiting
    simp only [waiting, Std.bind_ok]

/-- Preferred TCP (`turn = .First`) deferral (`deferred`) on `socketPair`
updates only `tcp.host` and leaves the turn. -/
theorem pair_deferred_first {s : Socks} {afterTcp : Tcp} (holder : layer.Turn) {tick : U64}
    (deferred : (tcpLayer TcpMem).deferred s.tcp.host tick = ok afterTcp) :
    (PairOps).LayerInst.deferred (socketPair s .First .First holder) tick =
      ok (socketPair { s with tcp := { s.tcp with host := afterTcp } } .First .First holder) := by
  dsimp only [transportsTakes, socketPair,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred
    TcpMem s.tcp.host tick = ok afterTcp at deferred
  simp only [deferred, uncurry_apply_pair, ↓reduceIte, Std.bind_ok]

/-- Preferred UDP (`turn = .Second`) deferral (`deferred`) on `socketPair`
updates only `udp.udp` and leaves the turn. -/
theorem pair_deferred_second {s : Socks} {afterUdp : Udp} (holder : layer.Turn) {tick : U64}
    (deferred : (udpLayer UdpMem).deferred s.udp.udp tick = ok afterUdp) :
    (PairOps).LayerInst.deferred (socketPair s .Second .Second holder) tick =
      ok (socketPair { s with udp := { s.udp with udp := afterUdp } } .Second .Second holder) := by
  dsimp only [transportsTakes, socketPair,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred
    UdpMem s.udp.udp tick = ok afterUdp at deferred
  simp only [deferred, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]

/-! ## Section 2: Four preferred-turn upper-pair retry bridges -/

/-- Preferred TCP (`turn = .First`) refusal bridge on `socketPair`: lifts
component `prepare` and `unsent` directly to the joined transport pair,
retaining `.First` and `holder` on the prepared pair and switching to `.Second`
with only `tcp.host` updated on the final pair. -/
theorem preferred_tcp_retry_refusal_pair {s : Socks} {offered afterTcp : Tcp}
    (holder : layer.Turn) {tick : U64} {offer : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
    {why : SendRefusal}
    (prepared : (tcpLayer TcpMem).prepare s.tcp.host tick = ok (some offer, offered))
    (unsent : (tcpLayer TcpMem).unsent offered tick why = ok afterTcp) :
    let sOffered : Socks := { s with tcp := { s.tcp with host := offered } }
    let sAfter : Socks := { s with tcp := { s.tcp with host := afterTcp } }
    (PairOps).LayerInst.prepare (socketPair s .First .First holder) tick =
      ok (some offer, socketPair sOffered .First .First holder) ∧
    (PairOps).LayerInst.unsent (socketPair sOffered .First .First holder) tick why =
      ok (socketPair sAfter .Second .First holder) :=
  ⟨pair_prepare_tcp_ready TcpMem UdpMem s.tcp.host offered s.udp.udp s.udp.udp .First .First holder tick
      offer prepared (fun h => by cases h),
    pair_unsent_first tcp udp holder unsent⟩

/-- Preferred TCP (`turn = .First`) deferral bridge on `socketPair`: lifts
component `prepare`, optional `waiting_for_v6` at native `token`, and
`deferred` at native `tick` directly to the joined transport pair, matching the
intermediate `.First` turn and `holder`, with only `tcp.host` updated on the final pair. -/
theorem preferred_tcp_retry_deferral_pair {s : Socks} {offered marked afterTcp : Tcp}
    (holder : layer.Turn) {tick : U64} {offer : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
    (token : Option U128)
    (prepared : (tcpLayer TcpMem).prepare s.tcp.host tick = ok (some offer, offered))
    (waiting : (match (generalizing := false) token with
      | none => ok offered
      | some t => (tcpLayer TcpMem).waiting_for_v6 offered t) = ok marked)
    (deferred : (tcpLayer TcpMem).deferred marked tick = ok afterTcp) :
    let sOffered : Socks := { s with tcp := { s.tcp with host := offered } }
    let sMarked : Socks := { s with tcp := { s.tcp with host := marked } }
    let sAfter : Socks := { s with tcp := { s.tcp with host := afterTcp } }
    (PairOps).LayerInst.prepare (socketPair s .First .First holder) tick =
      ok (some offer, socketPair sOffered .First .First holder) ∧
    (match (generalizing := false) token with
      | none => ok (socketPair sOffered .First .First holder)
      | some t => (PairOps).LayerInst.waiting_for_v6 (socketPair sOffered .First .First holder) t) =
      ok (socketPair sMarked .First .First holder) ∧
    (PairOps).LayerInst.deferred (socketPair sMarked .First .First holder) tick =
      ok (socketPair sAfter .First .First holder) :=
  ⟨pair_prepare_tcp_ready TcpMem UdpMem s.tcp.host offered s.udp.udp s.udp.udp .First .First holder tick
      offer prepared (fun h => by cases h),
    pair_waiting_for_v6_first tcp udp holder token waiting,
    pair_deferred_first tcp udp holder deferred⟩

/-- Preferred UDP (`turn = .Second`) refusal bridge on `socketPair`: lifts
component `prepare` and `unsent` directly to the joined transport pair,
retaining `.Second` and `holder` on the prepared pair and switching to `.First`
with only `udp.udp` updated on the final pair. -/
theorem preferred_udp_retry_refusal_pair {s : Socks} {offered afterUdp : Udp}
    (holder : layer.Turn) {tick : U64} {offer : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
    {why : SendRefusal}
    (prepared : (udpLayer UdpMem).prepare s.udp.udp tick = ok (some offer, offered))
    (unsent : (udpLayer UdpMem).unsent offered tick why = ok afterUdp) :
    let sOffered : Socks := { s with udp := { s.udp with udp := offered } }
    let sAfter : Socks := { s with udp := { s.udp with udp := afterUdp } }
    (PairOps).LayerInst.prepare (socketPair s .Second .Second holder) tick =
      ok (some offer, socketPair sOffered .Second .Second holder) ∧
    (PairOps).LayerInst.unsent (socketPair sOffered .Second .Second holder) tick why =
      ok (socketPair sAfter .First .Second holder) :=
  ⟨pair_prepare_udp_ready TcpMem UdpMem s.tcp.host s.tcp.host s.udp.udp offered .Second .Second holder tick
      offer prepared (fun h => by cases h),
    pair_unsent_second tcp udp holder unsent⟩

/-- Preferred UDP (`turn = .Second`) deferral bridge on `socketPair`: lifts
component `prepare`, optional `waiting_for_v6` at native `token`, and
`deferred` at native `tick` directly to the joined transport pair, matching the
intermediate `.Second` turn and `holder`, with only `udp.udp` updated on the final pair. -/
theorem preferred_udp_retry_deferral_pair {s : Socks} {offered marked afterUdp : Udp}
    (holder : layer.Turn) {tick : U64} {offer : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
    (token : Option U128)
    (prepared : (udpLayer UdpMem).prepare s.udp.udp tick = ok (some offer, offered))
    (waiting : (match (generalizing := false) token with
      | none => ok offered
      | some t => (udpLayer UdpMem).waiting_for_v6 offered t) = ok marked)
    (deferred : (udpLayer UdpMem).deferred marked tick = ok afterUdp) :
    let sOffered : Socks := { s with udp := { s.udp with udp := offered } }
    let sMarked : Socks := { s with udp := { s.udp with udp := marked } }
    let sAfter : Socks := { s with udp := { s.udp with udp := afterUdp } }
    (PairOps).LayerInst.prepare (socketPair s .Second .Second holder) tick =
      ok (some offer, socketPair sOffered .Second .Second holder) ∧
    (match (generalizing := false) token with
      | none => ok (socketPair sOffered .Second .Second holder)
      | some t => (PairOps).LayerInst.waiting_for_v6 (socketPair sOffered .Second .Second holder) t) =
      ok (socketPair sMarked .Second .Second holder) ∧
    (PairOps).LayerInst.deferred (socketPair sMarked .Second .Second holder) tick =
      ok (socketPair sAfter .Second .Second holder) :=
  ⟨pair_prepare_udp_ready TcpMem UdpMem s.tcp.host s.tcp.host s.udp.udp offered .Second .Second holder tick
      offer prepared (fun h => by cases h),
    pair_waiting_for_v6_second tcp udp holder token waiting,
    pair_deferred_second tcp udp holder deferred⟩

end TransportRetryPair

#print axioms pair_unsent_first
#print axioms pair_unsent_second
#print axioms pair_waiting_for_v6_first
#print axioms pair_waiting_for_v6_second
#print axioms pair_deferred_first
#print axioms pair_deferred_second
#print axioms preferred_tcp_retry_refusal_pair
#print axioms preferred_tcp_retry_deferral_pair
#print axioms preferred_udp_retry_refusal_pair
#print axioms preferred_udp_retry_deferral_pair

end StackGlue.Poll
