import IpExtCodec
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Error4.Key
import IpLayer.Top.Form.EndOwes4
import RfcFormIpHostDraws4

/-! # A Time Exceeded that draws no Identification

Where a host may answer the end of an IPv4 reassembly, it may do so by one datagram with Don't Fragment set and the
least quote, cut where the MTU has no room for it (`QuoteCut`). That one is atomic (RFC 6864 4), and so draws no
Identification (`OrderedExpire4ReplyOk.undrawn`,
`TakenExpire4ReplyOk.undrawn`). -/

open Aeneas.Std fictionet_layer_ip IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- None of these messages draws an Identification. -/
def Undrawn4 (owe : List StackBoundary.Frame) : Prop :=
  ∀ f ∈ owe, ∀ d, owedDatagram4 ipChoices f = some d → Ipv4Atomic d

/-- Some valid Time Exceeded about a fragment, from the address of any other one, goes out as an atomic datagram within
`limit`, whole or with its quote cut. -/
private theorem timeExceeded4_atomic {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {full : Ipv4Datagram}
    {x : Icmp4Message} {limit : Nat} (floor : 68 ≤ limit)
    (response : Icmp4ErrorResponse ctx a .reassemblyTimeout full x) :
    ∃ whole y payload out bytes, Icmp4ErrorResponse ctx a .reassemblyTimeout whole y ∧
      whole.header.src = full.header.src ∧ whole.header.dst = full.header.dst ∧
      (out = whole ∨ QuoteCut limit a.octets whole out) ∧ bytes.length ≤ limit ∧
      AtomicOut4 ⟨full.header.src⟩ ⟨full.header.dst⟩ ⟨full.header.ttl⟩ payload out bytes := by
  have r := response.fields
  have trusted : V4HeaderTrusted a.octets := r.trusted.resolve_right fun no => by cases no.1
  obtain ⟨size, version, ihl, header⟩ := least_quote4 trusted
  obtain ⟨whole, bytes, o⟩ := v4_time_exceeded_witness ⟨full.header.src⟩ ⟨full.header.dst⟩ ⟨full.header.ttl⟩ _ size
    version ihl header
  have src : whole.header.src = full.header.src := o.header_src
  have dst : whole.header.dst = full.header.dst := o.header_dst
  have may := r.may_send.fields
  have valid : Icmp4ErrorResponse ctx a .reassemblyTimeout whole _ := Icmp4ErrorResponseFields.spec
    { r with
      src_own := src ▸ r.src_own
      may_send := Ipv4HostMaySendFields.spec
        { ttl_ne := o.header_ttl ▸ may.ttl_ne
          source_ok := .inl (src ▸ may.source_ok.resolve_right fun no => by cases no.1)
          dest_not_this_network := dst ▸ may.dest_not_this_network
          loopback_off_network := src ▸ dst ▸ may.loopback_off_network
          link_broadcast_ok := fun no => by cases no }
      whole := o.whole
      encodes := ⟨bytes, o.encodes⟩
      protocol_icmp := o.header_protocol
      dst_eq := dst.trans r.dst_eq
      payload_encodes := o.icmp
      error_for := ⟨r.error_for.1, r.error_for.2.1, _, rfl⟩
      quote := ⟨List.take_prefix _ _, by simp⟩ }
  have length := o.bytes_length
  by_cases fits : bytes.length ≤ limit
  · exact ⟨whole, _, _, whole, bytes, valid, src, dst, .inl rfl, fits, o.atomic⟩
  · have room := o.atomic.length
    have cut : (withChecksum (whole.payload.take (limit - 20)) 2).length = limit - 20 := by
      rw [IpExtCodec.withChecksum_len _ _ (by rw [List.length_take]; omega), List.length_take]; omega
    obtain ⟨out, bytes', o'⟩ := atomicOut4 ⟨full.header.src⟩ ⟨full.header.dst⟩ ⟨full.header.ttl⟩
      (withChecksum (whole.payload.take (limit - 20)) 2) (by omega)
    rw [List.length_take] at length size
    refine ⟨whole, _, _, out, bytes', valid, src, dst, .inr ⟨by omega, congrArg (·.options) o.atomic.header, o'.carries, ?_⟩,
      by rw [o'.length]; omega, o'⟩
    rw [o.atomic.header]
    exact o'.header.trans (by rw [cut, Nat.add_sub_cancel' (by omega)]; rfl)

/-- A valid reply within a limit that is the MTU has one beside it that draws nothing. -/
private theorem reply4_undrawn {cfg : HostConfig} {paths : HostPaths} {z : Zero} {c₀ : Config}
    {hop : PathKey → List UInt8 → Prop} (mtu : cfg.mtu4 = c₀.mtu.val) (alone : cfg.discover4 = false)
    (floor : 68 ≤ c₀.mtu.val) {owe : List StackBoundary.Frame} (some_ : owe ≠ [])
    (reply : ∃ full out x,
      Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 cfg (destination4 z.header)⟩
        .reassemblyTimeout full x ∧
      let limit := min cfg.mtu4 (paths.sendLimit cfg (key4Datagram full))
      (out = full ∨ QuoteCut limit z.invoking full out) ∧ Carries4Reply limit out owe ∧
      ∀ f ∈ owe, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧ hop (Whole.key4 f.bytes) f.nextHop) :
    ∃ f, Undrawn4 [f] ∧ ∃ full out x,
      Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 cfg (destination4 z.header)⟩
        .reassemblyTimeout full x ∧
      let limit := min cfg.mtu4 (paths.sendLimit cfg (key4Datagram full))
      (out = full ∨ QuoteCut limit z.invoking full out) ∧ Carries4Reply limit out [f] ∧
      ∀ g ∈ [f], g.bytes.length ≤ c₀.mtu.val ∧ g.tos = 0 ∧ hop (Whole.key4 g.bytes) g.nextHop := by
  obtain ⟨full, part, _, response, cut, carries, each⟩ := reply
  obtain ⟨g, inside⟩ := List.exists_mem_of_ne_nil owe some_
  obtain ⟨-, tos, first⟩ := each g inside
  rw [key4_of_carries4Reply carries inside tos, (ends_of_cut cut).1, (ends_of_cut cut).2] at first
  obtain ⟨whole, y, _, out, bytes, valid, -, -, sent, fits, o⟩ := timeExceeded4_atomic floor response
  have limit : min cfg.mtu4 (paths.sendLimit cfg (key4Datagram whole)) = c₀.mtu.val := by
    simp [HostPaths.sendLimit, discovers, key4Datagram, alone, mtu]
  have key : Whole.key4 bytes = ⟨false, natBytes 4 full.header.src.toNat, natBytes 4 full.header.dst.toNat, 0⟩ := by
    rw [Whole.key4, o.source, o.destination, o.tos]; rfl
  refine ⟨⟨g.nextHop, bytes, 0⟩, fun f same d is => ?_, whole, out, y, valid, limit ▸ sent,
    .inl ⟨_, rfl, ⟨o.encodes, (congrArg (·.tos.toNat) o.header).symm⟩, limit ▸ fits⟩, fun f same => ?_⟩
  · rw [List.mem_singleton.1 same] at is
    have four : ¬ (bytes.length ≥ 40 ∧ byteAt bytes 0 / 16 = 6) := fun six => by
      have version := o.version; unfold v4Version at version; omega
    have read : ipv4Meaning bytes false ipChoices.timestampOption = some out := o.meaning
    simp only [owedDatagram4, four, read, decide_false, Bool.false_eq_true, ↓reduceIte] at is
    rw [o.header] at is
    exact Option.some.inj is ▸ ⟨congrArg (·.df) o.header, congrArg (·.mf) o.header,
      congrArg (·.fragmentOffset.toNat) o.header⟩
  · rw [List.mem_singleton.1 same]
    exact ⟨fits, rfl, key ▸ first⟩

variable {c₀ : Config} {st : IpEvolvedState} {now : Nat} {z : Zero} {owe : List StackBoundary.Frame}

theorem OrderedExpire4ReplyOk.undrawn (floor : 68 ≤ c₀.mtu.val)
    (reply : OrderedExpire4ReplyOk c₀ (st.hostConfig c₀) st.tried4 st.routes6 st.q.paths now z owe) :
    ∃ f, Undrawn4 [f] ∧ OrderedExpire4ReplyOk c₀ (st.hostConfig c₀) st.tried4 st.routes6 st.q.paths now z [f] :=
  let ⟨some_, about, rest⟩ := reply
  let ⟨f, undrawn, valid⟩ := reply4_undrawn rfl rfl floor some_ rest
  ⟨f, undrawn, List.cons_ne_nil _ _, about, valid⟩

theorem TakenExpire4ReplyOk.undrawn {address : TakenAddress} {router : Option U32} (floor : 68 ≤ c₀.mtu.val)
    (reply : TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths address router z owe) :
    ∃ f, Undrawn4 [f] ∧ TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths address router z [f] :=
  let ⟨some_, about, rest⟩ := reply
  let ⟨f, undrawn, valid⟩ := reply4_undrawn rfl rfl floor some_ rest
  ⟨f, undrawn, List.cons_ne_nil _ _, about, valid⟩

end IpLayerTop
