import IpLayer.Lemmas.SpecFields.Accept4
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Error4.Response
import IpLayer.Top.Error4.Send
import IpLayer.Top.Report4

/-! # The Destination Unreachable about a datagram that a transport hands back

`handBack4_reply`: the message that `v4::refused` owes is what the rules want about the datagram, at any host that has
its destination. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The header of a well-formed datagram can be trusted. -/
theorem _root_.FictionetSpec.Ip.Host.WellFormed4.trusted {b : List UInt8} (formed : WellFormed4 b) : V4HeaderTrusted b :=
  have fields := formed.fields
  V4HeaderTrustedFields.spec {
    len_ge_20 := fields.len_ge_20, version_4 := fields.version_4, ihl_ge_5 := fields.ihl_ge_5
    len_ge_header := fields.header_le_total.trans fields.total_le_len, checksum_ok := fields.checksum_ok }

/-- The ends of the error about a datagram from one host to another. -/
theorem handBack4_ends {cfg : HostConfig} {e4 : List Cidr4} {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header}
    (read : TakenPost p h) (notZero : h.source.val / 2 ^ 24 ≠ 0) (notClassE : h.source.val / 2 ^ 28 ≠ 15)
    (addressed : Addressed4 cfg (wire p.val) .unicast)
    (broadcast : ∀ a : U32, cfg.broadcast4 (natBytes 4 a.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = a.val)
    (own : cfg.local4 (natBytes 4 h.destination.val) = true) (single : SingleHost4 e4 h.destination) :
    ErrorEnds4 cfg e4 (datagram4 (wire p.val)) h.destination h.source h.destination := by
  have same := datagram4_header_eq (wire p.val) read.well_formed
  have word {a : U32} {n : Nat} (value : a.val = n) : BitVec.ofNat 32 n = a.bv :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← value, Nat.mod_eq_of_lt (u32_lt a)]; rfl)
  have long := read.well_formed.1
  exact {
    broadcast, own, fromSingle := single, toSingle := single
    source_eq := by rw [same.src]; exact word read.source_eq
    destination_eq := by rw [same.dst]; exact word read.destination_eq
    valid := by
      have valid := validSource4_fields addressed.valid_source
      rw [show source4 (wire p.val) = natBytes 4 h.source.val from slice4_word (by omega) read.source_eq] at valid
      rintro ((group | all | linkLocal) | loop | directed)
      · exact Bool.false_ne_true (valid.not_multicast.symm.trans ((multicast4_natBytes _).mpr group))
      · exact Bool.false_ne_true (valid.not_limited.symm.trans ((limited4_natBytes _).mpr all))
      · exact Bool.false_ne_true (valid.not_link_local_broadcast.symm.trans ((linkLocalBroadcast4_natBytes _).mpr linkLocal))
      · exact Bool.false_ne_true (valid.not_loopback.symm.trans ((loopback4_natBytes _).mpr loop))
      · exact Bool.false_ne_true (valid.not_broadcast.symm.trans ((broadcast _).mpr directed))
    notClassE, notZero }

/-- What an error about the datagram needs: it holds no ICMP message, and is whole or a first fragment. -/
theorem _root_.IpLayerV4.TakenPost.reportable {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header} (read : TakenPost p h)
    (other : h.protocol ≠ v4.ICMP) (first : h.fragment_offset = 0#u16) :
    v4Protocol (datagram4 (wire p.val)) ≠ 1 ∧ v4FragmentOffset (datagram4 (wire p.val)) = 0 := by
  have same := datagram4_header_eq (wire p.val) read.well_formed
  rw [same.protocol, ← read.protocol_eq, same.fragment_offset, ← read.fragment_offset_eq, first]
  exact ⟨fun icmp => other (UScalar.eq_of_val_eq (by rw [icmp]; unfold v4.ICMP; rfl)), rfl⟩

theorem handBack4_reply {cfg : HostConfig} {c : Config} {e4 : List Cidr4} {paths : HostPaths} {p quote cut : Slice U8}
    {h : fictionet_proto_ip.ipv4.Header} {why : Refused} {next : U32} {f : StackBoundary.Frame} {out : Ipv4Datagram}
    (read : TakenPost p h) (other : h.protocol ≠ v4.ICMP) (first : h.fragment_offset = 0#u16)
    (notZero : h.source.val / 2 ^ 24 ≠ 0) (notClassE : h.source.val / 2 ^ 28 ≠ 15)
    (addressed : Addressed4 cfg (wire p.val) .unicast)
    (broadcast : ∀ a : U32, cfg.broadcast4 (natBytes 4 a.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = a.val)
    (own : cfg.local4 (natBytes 4 h.destination.val) = true) (single : SingleHost4 e4 h.destination)
    (limit : ∀ key : PathKey, key.ipv6 = false → min cfg.mtu4 (paths.sendLimit cfg key) = c.mtu.val)
    (hops : 0 < c.hop_limit.val)
    (quoted : Quotes c.mtu.val (datagram4 (wire p.val)) quote) (fits : f.bytes.length ≤ c.mtu.val)
    (sent : SentFrame4 c h.destination h.source (.destinationUnreachable (unreachableCode why).bv none (wire quote.val))
      quote cut next f out) :
    HandBack4 cfg paths (wire p.val) .unicast (match why with | .Protocol => .noTransport | .Port => .noPort) [f] := by
  have same := datagram4_header_eq (wire p.val) read.well_formed
  have long := read.well_formed.1
  have to_ : destination4 (wire p.val) = natBytes 4 h.destination.val := slice4_word (by omega) read.destination_eq
  obtain ⟨protocol, start⟩ := read.reportable other first
  have ends := handBack4_ends read notZero notClassE addressed broadcast own single
  obtain ⟨d, meaning, delivered⟩ := hostDelivery4_accept cfg (datagram4 (wire p.val)) .unicast same.well_formed
    (by unfold Addressed4; rw [same.source_bytes, same.destination_bytes]; exact addressed) (same.clean read.clean)
  have whole : d.header.fragmentOffset = 0 := by
    unfold ipv4Meaning at meaning; dsimp only at meaning
    split at meaning
    · split at meaning
      · cases meaning; exact BitVec.eq_of_toNat_eq (by simp [start])
      · cases meaning
    · cases meaning
  obtain ⟨part, cut, carries⟩ := sent.carries.reply quoted fits
  refine .inr ⟨out, part, .destinationUnreachable (unreachableCode why).bv none (wire quote.val), by rw [limit _ rfl]; exact cut, by
    rw [limit _ rfl]; exact carries, ?_⟩
  rw [to_, Bool.eq_false_iff.mpr (mt (ends.broadcastTo _).mp single.narrow)]
  refine error4_response ends same.well_formed.trusted start (absurd · protocol) sent.carries.1.choose_spec sent.unfragmented
    (by rw [sent.ttl_eq]; omega) sent.protocol_icmp sent.src_eq sent.dst_eq sent.payload_encodes ?_
    quoted.quote
  cases why with
  | Protocol =>
    exact ⟨⟨d, meaning, delivered, whole⟩, protocol, by simp [errorContext4, same.protocol], _, rfl⟩
  | Port => exact ⟨⟨d, meaning, delivered, whole⟩, by simp [errorContext4], _, rfl⟩

end IpLayerTop
