import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Eth.ArriveDecode
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Top.Told

/-! # The ARP packet `arrive` hears is the data of an ARP frame

`arrive` hands `Link::arp` no other octets than those behind the 14-octet header of an untagged
frame of type 0806. So it keeps what its steps keep when that one packet keeps it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerNdBridge

set_option autoImplicit false

namespace LinkLayerArp

/-- The type and the data of an untagged frame with a type field. -/
theorem typed_received {w : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame} {kind : Nat} {data : _root_.Link.Bytes}
    (received : _root_.Link.Eth.Receives w (.ok f)) (untagged : f.tag = none) (typed : f.payload = .typed kind data) :
    kind = _root_.Link.be16At w 12 ∧ data = w.drop 14 := by
  obtain ⟨limit, enforce, read⟩ := received
  have read : ∃ least, _root_.Link.Eth.decodeLeast least limit enforce w = .ok f := read.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨least, read⟩ := read
  unfold _root_.Link.Eth.decodeLeast at read
  split at read
  · cases read
  by_cases tag : _root_.Link.be16At w 12 = _root_.Link.Eth.tpidCTag
  · simp only [tag, ↓reduceIte] at read
    split_ifs at read <;> cases read <;> cases untagged
  · simp only [tag, ↓reduceIte, Nat.reduceSub] at read
    split_ifs at read <;> cases read <;> cases typed
    exact ⟨rfl, rfl⟩

theorem word_eq (frame : List U8) (i : Nat) :
    word frame i = _root_.Link.be16At (frame.map _root_.Link.ofWire) i := by
  rw [LinkLayerReceive.be16At_map]
  simp only [word, octet, List.getD_eq_getElem?_getD]
  cases frame[i]? <;> cases frame[i + 1]? <;> rfl

/-- The data of an untagged typed frame is what is behind its header. -/
private theorem typed_data {b sub : Slice U8} {f : fictionet_proto_link.ethernet.Frame} {kind : U16}
    {span : fictionet_codec.parse.Span}
    (received : _root_.Link.Eth.Receives (b.val.map _root_.Link.ofWire) (LinkEthDecode.resultOf b.val (.Ok f)))
    (untagged : f.tag.isSome = false) (typed : f.payload = .Typed kind span)
    (bounds : span.start.val ≤ span.end.val ∧ span.end.val ≤ b.val.length)
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b
      { start := span.start, «end» := span.end } = ok sub) :
    kind.val = word b.val 12 ∧ sub.val = b.val.drop 14 := by
  have none_ : f.tag = none := by
    cases tag : f.tag with
    | none => rfl
    | some _ => rw [tag] at untagged; cases untagged
  obtain ⟨named, data⟩ := typed_received (f := LinkEthDecode.frameOf b.val f)
    (kind := kind.val) (data := LinkEthDecode.span b.val span) received
    (by simp only [LinkEthDecode.frameOf, none_, Option.map_none])
    (by simp only [LinkEthDecode.frameOf, typed, LinkEthDecode.payloadOf])
  obtain ⟨_, run, octets⟩ := LinkLayerEthArrive.eth_slice_range_spec b span.start span.end bounds.1 bounds.2
  obtain rfl := Library.ok_inj (run.symm.trans cut)
  refine ⟨named.trans (word_eq _ _).symm, octets.trans (LinkLayerReceive.map_ofWire_inj ?_)⟩
  rw [List.map_drop]
  exact data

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
theorem arrive_heard {P : ArrayLink → Prop} {heard : Slice U8 → Prop} (K : Keeper P heard) {s s_ : ArrayLink}
    {now : U64} {below : fictionet_interface_frames.Wire (Slice U8)}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    (start : P s)
    (said : ∀ p : Slice U8, _root_.Link.Eth.carried (below.bytes.val.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeArp, p.val.map _root_.Link.ofWire) → heard p)
    (ran : linkTakes.arrive s now below = ok (answer, s_)) : P s_ := by
  have hears {kind : U16} {sub : Slice U8} (is : kind.val = word below.bytes.val 12 ∧ sub.val = below.bytes.val.drop 14)
      (arp : kind = ARP) : heard sub :=
    said (by rw [← is.1, arp, LinkEffect.arp_eq]; rfl) sub is.2
  have moved {now1 : U64} {s1 : ArrayLink} (med : s.medium = .Ethernet)
      (ran : Link.advance Mem { s with medium := .Ethernet } now1 = ok s1) : P s1 :=
    K.advanced start (LinkEffect.medium_same med ▸ ran)
  cases (LinkEffect.arrive_effect Mem s now below (answer, s_)).mp ran with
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
      exact client_preserves K after (hears (typed_data received untagged typed (bounds _ _ _ rfl typed) cut)) client
  | @eth _ s1 _ _ med advance _ eth _ _ =>
    have after := moved med advance
    cases eth with
    | decodeErr | tagged | otherUnicast | llc => exact after
    | client decode untagged _ _ _ typed cut client =>
      obtain ⟨longest, _, decode⟩ := LinkEffect.decodeAt_inv decode
      have bounds := LinkLayerEthArrive.eth_decode_up_to_typed_bounds _ _ decode typed
      exact client_preserves K after (hears (typed_data (decode_received decode) untagged typed bounds cut)) client

end LinkLayerArp
