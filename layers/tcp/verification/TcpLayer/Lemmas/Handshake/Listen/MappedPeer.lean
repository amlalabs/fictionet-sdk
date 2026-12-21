import FictionetLayerTcp.Groups.mapped_peer
import TcpLayer.Effect.Tcp.MappedSource

/-! # `mapped_peer` of a connection read from its arriving segment

A connection's ends read the arriving network local first, so its peer is the
segment's source. `mapped_peer` of those ends is `mapped_source` of the arriving
network (`TcpEffect.mappedOf`): a listener drops a SYN from an IPv4-mapped source
(`lib.rs` `listen_with_mtu`, as Linux's `tcp_v6_conn_request`). This is the only
proof that unfolds `fictionet_layer_tcp.mapped_peer`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerMappedPeer

/-- The remote address is the destination when the local endpoint comes first. -/
def mapped (ends : conn.Ends) : Bool :=
  match ends.network with
  | .V4 _ _ => false
  | .V6 _ peer => decide (peer.val >>> 32 = 65535)

theorem mapped_peer_eq (ends : conn.Ends) : mapped_peer ends = ok (mapped ends) := by
  unfold mapped_peer mapped
  cases ends.network with
  | V4 _ _ => rfl
  | V6 _ peer =>
    obtain ⟨_, hy, hv, -⟩ := Library.ok_of_spec
      (UScalar.ShiftRight_IScalar_spec peer (32#i32) (by simp) (by simp))
    simp only
    rw [hy, bind_ok]
    simp only [Result.ok.injEq, decide_eq_decide, UScalar.eq_equiv, hv]
    rfl

theorem mapped_of_swap {ends : conn.Ends} {net : fictionet_proto_tcp.segment.Network}
    (swap : ends.network = (match net with
      | .V4 s d => .V4 d s
      | .V6 s d => .V6 d s)) :
    mapped ends = TcpEffect.mappedOf net := by
  unfold mapped
  rw [swap]
  cases net <;> rfl

/-- The ends of a connection whose peer is the arriving segment's source, from a source that
is not IPv4-mapped: `mapped_peer` answers false. -/
theorem mapped_peer_of_source {ends : conn.Ends} {net : fictionet_proto_tcp.segment.Network}
    (swap : ends.network = (match net with
      | .V4 s d => .V4 d s
      | .V6 s d => .V6 d s))
    (source : TcpEffect.mappedOf net = false) :
    mapped_peer ends = ok false := by
  rw [mapped_peer_eq, mapped_of_swap swap, source]

end TcpLayerMappedPeer
