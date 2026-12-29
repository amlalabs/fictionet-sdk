import Link.Facts.NoVlan
import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Eth.ArriveDecode
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Top.Told

/-! # The ARP packet `arrive` hears is the data of an ARP frame

`arrive` hands `Link::arp` no other octets than the packet a frame of type 0806 carries
(`Link.Eth.carried`). So it keeps what its steps keep when that one packet keeps it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerNdBridge

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `arrive` cuts out of a decoded frame on no VLAN is what the frame carries. -/
theorem typed_carried {b sub : Slice U8} {f : fictionet_proto_link.ethernet.Frame} {kind : U16}
    {span : fictionet_codec.parse.Span}
    (received : _root_.Link.Eth.Receives (b.val.map _root_.Link.ofWire) (LinkEthDecode.resultOf b.val (.Ok f)))
    (free : LinkEthDecode.onVlan f.tag = false) (typed : f.payload = .Typed kind span)
    (bounds : span.start.val ≤ span.end.val ∧ span.end.val ≤ b.val.length)
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b
      { start := span.start, «end» := span.end } = ok sub)
    (one : kind.val ≠ _root_.Link.Eth.tpidCTag) :
    _root_.Link.Eth.carried (b.val.map _root_.Link.ofWire) = some (kind.val, sub.val.map _root_.Link.ofWire) := by
  obtain ⟨_, run, octets⟩ := LinkLayerEthArrive.eth_slice_range_spec b span.start span.end bounds.1 bounds.2
  obtain rfl := Library.ok_inj (run.symm.trans cut)
  refine _root_.Link.Eth.carried_iff.mpr ⟨_, received, LinkEthDecode.noVlan_iff.mpr free, ?_, one⟩
  simp only [LinkEthDecode.frameOf, typed, LinkEthDecode.payloadOf, LinkEthDecode.span, octets]

/-- A frame that decodes is one the receive rules read so. -/
private theorem decode_received {b : Slice U8} {longest : Usize} {f : fictionet_proto_link.ethernet.Frame}
    (decode : fictionet_proto_link.ethernet.decode_up_to b longest = ok (.Ok f)) :
    _root_.Link.Eth.Receives (b.val.map _root_.Link.ofWire) (LinkEthDecode.resultOf b.val (.Ok f)) := by
  obtain ⟨_, run, meaning⟩ := LinkEthDecode.decode_up_to_refines b longest
  obtain rfl := Library.ok_inj (run.symm.trans decode)
  split at meaning
  · cases meaning
  · exact ⟨.envelope, false, .inl meaning.symm⟩

/-- `arrive` keeps what its steps keep, when the packet of an ARP frame keeps it. -/
theorem arrive_heard {P : lm.State → Prop} {heard : Slice U8 → Prop} (K : Keeper P heard) {s s_ : lm.State}
    {now : U64} {below : fictionet_interface_frames.Wire (Slice U8)}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    (start : P s)
    (said : ∀ p : Slice U8, _root_.Link.Eth.carried (below.bytes.val.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeArp, p.val.map _root_.Link.ofWire) → heard p)
    (ran : lm.takes.arrive s now below = ok (answer, s_)) : P s_ := by
  have hears {kind : U16} {sub : Slice U8}
      (is : kind.val ≠ _root_.Link.Eth.tpidCTag → _root_.Link.Eth.carried (below.bytes.val.map _root_.Link.ofWire) =
        some (kind.val, sub.val.map _root_.Link.ofWire))
      (arp : kind = ARP) : heard sub :=
    said sub (by rw [is (by rw [arp, LinkEffect.arp_eq]; decide), arp, LinkEffect.arp_eq]; rfl)
  have moved {now1 : U64} {s1 : lm.State} (med : s.medium = .Ethernet)
      (ran : Link.advance lm.mem { s with medium := .Ethernet } now1 = ok s1) : P s1 :=
    K.advanced start (LinkEffect.medium_same med ▸ ran)
  cases (LinkEffect.arrive_effect lm.mem s now below (answer, s_)).mp ran with
  | overLimitIp _ med _ | ip _ med _ _ => exact (LinkEffect.medium_same med).symm ▸ start
  | overLimitEth _ med advance _ | fast4 _ med advance _ _ _ => exact moved med advance
  | @short _ s1 _ _ med advance _ _ short run =>
    have after := moved med advance
    obtain ⟨out, dispatched, received, bounds⟩ := short_arrive_decoded s1 below.bytes (by
      have : (Slice.len below.bytes).val < MIN_FRAME.val := short
      simpa [LinkEffect.min_frame_eq] using this)
    rw [run] at dispatched
    generalize result : ok (answer, s_) = end_ at dispatched
    cases dispatched with
    | bad | tagged | other | llc => cases Library.ok_inj result; exact after
    | typed untagged _ _ typed =>
      obtain ⟨sub, cut, client⟩ := Library.bind_ok_inv result.symm
      exact client_preserves K after (hears (typed_carried received untagged typed (bounds _ _ _ rfl typed) cut)) client
  | @eth _ s1 _ _ med advance _ eth _ _ =>
    have after := moved med advance
    cases eth with
    | decodeErr | tagged | otherUnicast | llc => exact after
    | client decode untagged _ _ _ typed cut client =>
      obtain ⟨longest, _, decode⟩ := LinkEffect.decodeAt_inv decode
      have bounds := LinkLayerEthArrive.eth_decode_up_to_typed_bounds _ _ decode typed
      exact client_preserves K after (hears (typed_carried (decode_received decode) untagged typed bounds cut)) client

end LinkLayerArp
