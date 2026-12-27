import FictionetLayerTcp.Groups.conn_Ends
import Endpoints
import TcpProtoSpec.Cookie

/-! # The cookie tag of a key, read from the translated code

RFC 4987 §3.6 leaves the cookie's encoding to the implementation ("The exact
mechanism for encoding state into the SYN-ACK sequence number can be
implementation dependent"). The spec names it as a `Cookie.Tag`; `keyTag key`
reads it from the translated code: the low 32 bits of SipHash-2-4
(`siphash::siphash24`), keyed with `key` folded to two words
(`siphash::fold_key`), over the octets `CookieCodec::encode` hashes
(`TcpEffect.Cookie.messageOf`: both addresses, local port, remote port, the
peer's ISN, the epoch, the bucket).

A reading of the RFC spec, so a statement that names a host's cookie key
reads its tag through `keyTag`, which the RFC acceptance test unfolds and
checks. The proofs read it through `tcpCookieTag` (`TcpLayer.Lemmas.Cookie.Tag`),
which hides this body. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpEffect.Cookie

/-- Both addresses of a pair, big-endian: 4 octets each on IPv4, 16 on IPv6,
in the order `ends.network` holds them. -/
def addressOctets : fictionet_proto_tcp.segment.Network → List U8
  | .V4 a b => (core.num.U32.to_be_bytes a).val ++ (core.num.U32.to_be_bytes b).val
  | .V6 a b => (core.num.U128.to_be_bytes a).val ++ (core.num.U128.to_be_bytes b).val

/-- The octets `encode` hashes. -/
def messageOf (ends : conn.Ends) (peerIsn : U32) (epoch : U64) (bucket : U32) : List U8 :=
  addressOctets ends.network ++ (core.num.U16.to_be_bytes ends.local_port).val ++
    (core.num.U16.to_be_bytes ends.remote_port).val ++ (core.num.U32.to_be_bytes peerIsn).val ++
    (core.num.U64.to_be_bytes epoch).val ++ [UScalar.cast .U8 bucket]

theorem messageOf_length (ends : conn.Ends) (peerIsn : U32) (epoch : U64) (bucket : U32) :
    (messageOf ends peerIsn epoch bucket).length =
      match ends.network with | .V4 _ _ => 25 | .V6 _ _ => 49 := by
  unfold messageOf addressOctets
  cases ends.network <;> simp

/-- `messageOf` as the slice `siphash24` reads. -/
def messageSlice (ends : conn.Ends) (peerIsn : U32) (epoch : U64) (bucket : U32) : Slice U8 :=
  Slice.from (messageOf ends peerIsn epoch bucket) (by
    rw [messageOf_length]; cases ends.network <;> scalar_tac)

theorem messageSlice_val (ends : conn.Ends) (peerIsn : U32) (epoch : U64) (bucket : U32) :
    (messageSlice ends peerIsn epoch bucket).val = messageOf ends peerIsn epoch bucket := by
  simp [messageSlice]

end TcpEffect.Cookie

namespace TcpLayerCookieTag

/-- The native network of a spec network: the same two addresses. -/
def nativeNet : Network → fictionet_proto_tcp.segment.Network
  | .ipv4 l r => .V4 ⟨l⟩ ⟨r⟩
  | .ipv6 l r => .V6 ⟨l⟩ ⟨r⟩

/-- The native ends of a spec network and two ports. -/
def nativeEnds (net : Network) (lp rp : UInt16) : conn.Ends :=
  { network := nativeNet net, local_port := ⟨lp.toBitVec⟩, remote_port := ⟨rp.toBitVec⟩ }

/-- The two words `fold_key` folds a key to; it always answers
(`siphash_fold_key_total`). -/
noncomputable def keyWords (key : Std.Array U8 32#usize) : U64 × U64 :=
  Classical.choose (EndpointsProofs.siphash_fold_key_total key)

/-- What `siphash24` answers; it always answers (`siphash24_total`). -/
noncomputable def sipOf (k : U64 × U64) (m : Slice U8) : U64 :=
  Classical.choose (EndpointsProofs.siphash24_total k.1 k.2 m)

/-- The cookie tag of a host's cookie key: the low 32 bits of SipHash-2-4
over the octets `CookieCodec::encode` hashes (RFC 4987 §3.6). -/
noncomputable def keyTag (key : Std.Array U8 32#usize) : Cookie.Tag :=
  fun net lp rp isn e b =>
    UInt32.ofBitVec (UScalar.cast .U32 (sipOf (keyWords key)
      (TcpEffect.Cookie.messageSlice (nativeEnds net lp rp) ⟨isn.toBitVec⟩
        ⟨BitVec.ofNat 64 e⟩ ⟨BitVec.ofNat 32 b.val⟩))).bv

end TcpLayerCookieTag
