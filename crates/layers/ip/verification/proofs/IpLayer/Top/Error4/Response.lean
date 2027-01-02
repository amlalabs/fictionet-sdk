import IpLayer.Lemmas.SpecFields.Icmp4Error
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Error4.Whole

/-! # A valid ICMPv4 error, whatever it reports

`error4_response`: what RFC 792 and RFC 1122 3.2.2 want of each ICMPv4 error alike, for any host that has the source and
knows the broadcast addresses of `e4`: the host as it is, and the host that takes the datagram's destination in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- What an IPv4 address must be for an error from it, or about a datagram to it. -/
structure SingleHost4 (e4 : List Cidr4) (a : U32) : Prop where
  narrow : ¬ IsBcast4 e4 a
  low : a.val / 268435456 < 14
  notZero : a.val / 16777216 ≠ 0
  notLoop : a.val / 16777216 ≠ 127
  notLinkLocal : a.val ≠ 2852061183

/-- An address the host holds is one. -/
theorem SingleHost4.of_local {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (valid : ConfigOk c e4 e6 g4 g6) {a : U32} (held : IsLocal4 e4 a) : SingleHost4 e4 a :=
  let ⟨narrow, low, notZero, notLoop⟩ := local4_facts c e4 e6 g4 g6 valid a held
  let ⟨_, inside, same⟩ := held
  ⟨narrow, low, notZero, notLoop, same ▸ (valid.addrs4_ok _ inside).not_link_local_broadcast⟩

/-- The addresses of the datagram `b` that an error is about, and of the error: the error goes from `from_` back to
`source`, which is one host's. -/
structure ErrorEnds4 (cfg : HostConfig) (e4 : List Cidr4) (b : List UInt8) (from_ source destination : U32) : Prop where
  broadcast : ∀ a : U32, cfg.broadcast4 (natBytes 4 a.val) = true ↔
    ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = a.val
  own : cfg.local4 (natBytes 4 from_.val) = true
  fromSingle : SingleHost4 e4 from_
  toSingle : SingleHost4 e4 destination
  source_eq : BitVec.ofNat 32 (v4Src b) = source.bv
  destination_eq : BitVec.ofNat 32 (v4Dst b) = destination.bv
  valid : ¬ ((source.val / 268435456 = 14 ∨ IpEffect.BroadcastEverywhere4 source) ∨ source.val / 16777216 = 127 ∨
    ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = source.val)
  notClassE : source.val / 2 ^ 28 ≠ 15
  notZero : source.val / 2 ^ 24 ≠ 0

theorem ErrorEnds4.broadcastTo {cfg : HostConfig} {e4 : List Cidr4} {b : List UInt8} {from_ source destination : U32}
    (ends : ErrorEnds4 cfg e4 b from_ source destination) (a : U32) :
    broadcastTo4 cfg (natBytes 4 a.val) = true ↔ IsBcast4 e4 a := by
  unfold broadcastTo4 IsBcast4
  simp only [Bool.or_eq_true, limited4_natBytes, zero4_natBytes, ends.broadcast]
  tauto

/-- An error between such ends about a whole datagram, or its first fragment, that holds no ICMP error may go. -/
theorem ErrorEnds4.allowed {cfg : HostConfig} {e4 : List Cidr4} {supports : Nat → Bool} {b : List UInt8} {from_ source destination : U32}
    (ends : ErrorEnds4 cfg e4 b from_ source destination) (first : v4FragmentOffset b = 0)
    (noError : v4Protocol b = 1 → b.length > v4HeaderLen b → icmp4IsErrorType (byteAt b (v4HeaderLen b)) = false) :
    ¬ Icmp4ErrorForbidden (errorContext4 cfg supports).srcIsBroadcast ⟨b, .unicast, false⟩ ∧
      ¬ (errorContext4 cfg supports).host.directedBroadcast (BitVec.ofNat 32 (v4Dst b)) := by
  obtain ⟨broadcast, _, _, ⟨toNarrow, toLow, toZero, _, _⟩, from_eq, to_eq, valid, notClassE, notZero⟩ := ends
  obtain ⟨⟨notMulticast, notEverywhere⟩, notLoop, narrow⟩ := by simpa only [not_or] using valid
  have value (a : U32) : a.bv.toNat = a.val := rfl
  constructor
  · unfold Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast v4IsMulticast v4IsLimitedBroadcast v4IsThisNetwork
      v4IsLoopback v4IsClassE errorContext4
    dsimp only
    rw [from_eq, to_eq, value, value, Bool.or_eq_true, broadcast, linkLocalBroadcast4_natBytes]
    rintro (⟨protocol, long, error⟩ | all | group | all | zero | link | later | zero | loop | (directed | linkLocal) | all | group |
      classE)
    · rw [noError protocol long] at error; cases error
    · cases all
    · omega
    · exact toNarrow (.inl all)
    · exact toZero zero
    · cases link
    · exact later first
    · exact notZero zero
    · exact notLoop loop
    · exact narrow directed
    · exact notEverywhere (.inr linkLocal)
    · exact notEverywhere (.inl all)
    · exact notMulticast group
    · exact notClassE classE.1
  · rw [to_eq]
    exact fun directed => toNarrow (.inr (.inr ((broadcast _).mp directed)))

theorem error4_response {cfg : HostConfig} {e4 : List Cidr4} {supports : Nat → Bool} {b bytes : List UInt8}
    {from_ source destination : U32} {out : Ipv4Datagram} {cause : Icmp4Cause} {x : Icmp4Message}
    (ends : ErrorEnds4 cfg e4 b from_ source destination)
    (trusted : V4HeaderTrusted b) (first : v4FragmentOffset b = 0)
    (noError : v4Protocol b = 1 → b.length > v4HeaderLen b → icmp4IsErrorType (byteAt b (v4HeaderLen b)) = false)
    (encoded : Ipv4Encodes out bytes) (whole : Ipv4Whole out) (limit : out.header.ttl.toNat ≠ 0)
    (icmp : out.header.protocol.toNat = 1) (src : out.header.src = from_.bv) (dst : out.header.dst = source.bv)
    (meaning : Icmp4Encodes x out.payload) (about : Icmp4ErrorFor (errorContext4 cfg supports) b cause x)
    (quote : match (generalizing := false) x with
      | .destinationUnreachable _ _ q | .redirect _ _ q | .timeExceeded _ q | .parameterProblem _ _ q => Icmp4Quote b q
      | _ => False) :
    Icmp4ErrorResponse (errorContext4 cfg supports) ⟨b, .unicast, false⟩ cause out x := by
  obtain ⟨allowed, narrow⟩ := ends.allowed (supports := supports) first noError
  obtain ⟨broadcast, own, ⟨fromNarrow, fromLow, fromZero, fromLoop, _⟩, _, from_eq, _, valid, _, notZero⟩ := ends
  obtain ⟨_, notLoop, _⟩ := by simpa only [not_or] using valid
  have value (a : U32) : a.bv.toNat = a.val := rfl
  refine Icmp4ErrorResponseFields.spec {
    trusted := .inl trusted, router_short_total := nofun
    not_suppressed := fun forbidden => forbidden.elim allowed nofun, dst_not_directed_broadcast := narrow
    src_own := by rw [src]; exact own
    may_send := Ipv4HostMaySendFields.spec {
      ttl_ne := limit
      source_ok := .inl (MaySendOwnSourceFields.spec {
        own := by rw [src]; exact own
        not_this_network := by rw [v4IsThisNetwork, src]; exact fromZero
        not_limited_broadcast := by rw [v4IsLimitedBroadcast, src]; exact fun all => fromNarrow (.inl (by simpa using all))
        not_directed_broadcast := by
          rw [src]; exact fun directed => fromNarrow (.inr (.inr ((broadcast _).mp directed)))
        not_multicast := by rw [v4IsMulticast, src, value]; omega })
      dest_not_this_network := by rw [v4IsThisNetwork, dst]; exact notZero
      loopback_off_network := fun _ => ⟨by rw [v4IsLoopback, src]; exact fromLoop, by rw [v4IsLoopback, dst]; exact notLoop⟩
      link_broadcast_ok := nofun }
    whole, encodes := ⟨bytes, encoded⟩, protocol_icmp := icmp
    dst_eq := by dsimp only; rw [dst, from_eq]
    payload_encodes := meaning, error_for := about, quote }

end IpLayerTop
