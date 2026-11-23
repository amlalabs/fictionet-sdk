import LinkArpDecode
import LinkArpEncode
import LinkEthDecode
import LinkEthEncode
import LinkNdPrefix
import LinkNdEmitRfc
import LinkNdOptionRfc
import LinkNdReceive
import LinkEthFcs
import LinkEthPort
import LinkArpFrame

/-! # The link codecs against `LinkProtoSpec`

The top theorems of `protocols/link`, each stated with nothing but the
translated Rust and the RFC spec (`rfc/link`, `LinkProtoSpec`). The map
from a translated value to the spec's value is written out in each
statement: an octet is `Link.ofWire` of the translated byte, a 16-bit
field is `core.num.U16.from_be_bytes` of its two octets, a span is the
octets of the input between its two ends.

What an emitter writes is spelled out as well (`writes⟦I, e, W⟧`): some
relation holds of the emitter state `e` and `W`, and every call to `emit`
from a state it holds of, with any room, writes the next octets of what is
left that fit, says it is done exactly when that was all of it, and leaves
a state the relation holds of with the rest. It is `CodecMeaning.Writes`,
in a form that needs no definition of this package (`writes_iff`).

Each theorem is proved from the package's proofs of the same facts
(`LinkArpDecode`, `LinkArpEncode`, `LinkEthDecode`, `LinkEthEncode`,
`LinkNdPrefix`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec

namespace LinkRfc

/-- `writes⟦I, e, W⟧`: the emitter state `e` of `I` writes `W`, whatever
rooms the calls get. -/
local syntax "writes⟦" term ", " term ", " term "⟧" : term

local macro_rules
  | `(writes⟦$I, $e, $W⟧) => `(
    ∃ R : type_of% $e → List U8 → Prop, R $e $W ∧ ∀ e₁ (W₁ : List U8), R e₁ W₁ → ∀ out : Slice U8,
      ∃ (n : Usize) (done : Bool) (e₂ : _) (out' : Slice U8),
        emit.Emit.emit $I e₁ out = ok ((n, done), e₂, out') ∧
        n.val = min out.val.length W₁.length ∧
        out'.val = W₁.take n.val ++ out.val.drop n.val ∧
        (done = true ↔ n.val = W₁.length) ∧
        R e₂ (W₁.drop n.val))

/-- `CodecMeaning.Writes` is the relation `writes⟦I, e, W⟧` spells out. -/
theorem writes_iff {S : Type} (I : emit.Emit S) (e : S) (W : List U8) :
    CodecMeaning.Writes I e W ↔ writes⟦I, e, W⟧ := by
  constructor
  · intro h
    exact ⟨CodecMeaning.Writes I, h, fun _ _ hw => hw.step⟩
  · rintro ⟨R, hR, step⟩
    exact CodecMeaning.writes_of_step R step hR

/-! ## ARP (RFC 826, Packet format) -/

/-- The ARP decoder, on every input: it refuses exactly the inputs RFC 826's
format refuses, and otherwise reads the fields and the four addresses the
spec reads (`Link.Arp.decode`), the octets after the target protocol
address left out. -/
theorem arp_decode_rfc (sl : Slice U8) :
    ∃ out, arp.decode sl = ok out ∧
      (match out with
        | .Ok p => .ok
            { hrd := (core.num.U16.from_be_bytes p.header.hardware).val
              pro := (core.num.U16.from_be_bytes p.header.protocol).val
              op := (core.num.U16.from_be_bytes p.header.operation).val
              sha := ((sl.val.drop p.sender_hardware.start.val).take
                (p.sender_hardware.end.val - p.sender_hardware.start.val)).map Link.ofWire
              spa := ((sl.val.drop p.sender_protocol.start.val).take
                (p.sender_protocol.end.val - p.sender_protocol.start.val)).map Link.ofWire
              tha := ((sl.val.drop p.target_hardware.start.val).take
                (p.target_hardware.end.val - p.target_hardware.start.val)).map Link.ofWire
              tpa := ((sl.val.drop p.target_protocol.start.val).take
                (p.target_protocol.end.val - p.target_protocol.start.val)).map Link.ofWire }
        | .Err _ => .error .truncated : Except Link.Arp.Error Link.Arp.Packet) =
        Link.Arp.decode (sl.val.map Link.ofWire) := by
  obtain ⟨out, h, hv⟩ := LinkArpDecode.arpDecode sl
  refine ⟨out, h, ?_⟩
  rw [← hv]
  cases out with
  | Ok p => rfl
  | Err e => cases e; rfl

/-- The ARP encoder, on every request: it refuses exactly the requests no
octets encode (`Link.Arp.Encodes`), and for every other request it returns
an emitter that writes the packet's octets. -/
theorem arp_encode_rfc (r : arp.Request) :
    let p : Link.Arp.Packet :=
      { hrd := r.hardware.val, pro := r.protocol.val, op := r.operation.val,
        sha := r.sender_hardware.val.map Link.ofWire,
        spa := r.sender_protocol.val.map Link.ofWire,
        tha := r.target_hardware.val.map Link.ofWire,
        tpa := r.target_protocol.val.map Link.ofWire }
    ∃ out, arp.encode r = ok out ∧
      match out with
      | none => ∀ b, ¬ Link.Arp.Encodes p b
      | some e => ∃ b, Link.Arp.Encodes p b ∧
          writes⟦parse.Seq.Insts.Fictionet_codecEmitEmit
            (emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
            (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
              (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
                (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
                  emit.PutBytes.Insts.Fictionet_codecEmitEmit))), e, b.map Link.toWire⟧ := by
  intro p
  obtain ⟨out, h, hv⟩ := LinkArpEncode.encode_refines r
  refine ⟨out, h, ?_⟩
  cases out with
  | none => exact fun b hb => hv hb.1
  | some e => exact ⟨Link.Arp.bytes p, ⟨hv.1, rfl⟩, (writes_iff _ _ _).mp hv.2⟩

/-- Every packet the spec lets a sender emit, some request encodes, and the
emitter writes exactly those octets. -/
theorem arp_encode_complete_rfc (p : Link.Arp.Packet) (b : Link.Bytes)
    (hb : Link.Arp.Encodes p b) :
    ∃ (r : arp.Request) (e : _),
      ({ hrd := r.hardware.val, pro := r.protocol.val, op := r.operation.val,
         sha := r.sender_hardware.val.map Link.ofWire,
         spa := r.sender_protocol.val.map Link.ofWire,
         tha := r.target_hardware.val.map Link.ofWire,
         tpa := r.target_protocol.val.map Link.ofWire } : Link.Arp.Packet) = p ∧
      arp.encode r = ok (some e) ∧
      writes⟦parse.Seq.Insts.Fictionet_codecEmitEmit
        (emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
        (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
          (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
            (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
              emit.PutBytes.Insts.Fictionet_codecEmitEmit))), e, b.map Link.toWire⟧ := by
  obtain ⟨hp, rfl⟩ := hb
  obtain ⟨r, e, hr, he, hw⟩ := LinkArpEncode.arpEncodeComplete p hp
  exact ⟨r, e, hr, he, (writes_iff _ _ _).mp hw⟩

/-! ## Ethernet (IEEE 802.3 clauses 3.2 and 4.2.4, IEEE 802.1Q 9.3 to 9.6) -/

/-- The Ethernet decoder, on every frame without FCS: it gives what the
spec's decoder at the envelope capacity gives (`Link.Eth.decode`), each
refusal with its reason, the addresses, the C-tag and the client data. -/
theorem eth_decode_rfc (sl : Slice U8) :
    ∃ out, ethernet.decode sl = ok out ∧
      (match out with
        | .Ok f => .ok
            { dst := Vector.ofFn fun i => Link.ofWire (f.destination.val.getD i.val 0#u8)
              src := Vector.ofFn fun i => Link.ofWire (f.source.val.getD i.val 0#u8)
              tag := f.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256)
              payload := match f.payload with
                | .Typed n s => .typed n.val
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire)
                | .Llc s => .llc
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire) }
        | .Err e => .error (match e with
            | .TooShort => .tooShort
            | .TooLong => .tooLong
            | .UndefinedLengthType => .undefinedLengthType
            | .LengthMismatch => .lengthMismatch
            | .ReservedVid => .reservedVid) : Except Link.Eth.Error Link.Eth.Frame) =
        Link.Eth.decode (sl.val.map Link.ofWire) := by
  obtain ⟨out, h, hv⟩ := LinkEthDecode.decode_refines sl
  refine ⟨out, h, ?_⟩
  rw [← hv]
  cases out with
  | Ok f =>
    rcases f with ⟨d, s, t, pl⟩
    cases pl <;> rfl
  | Err e => cases e <;> rfl

/-- What the Ethernet decoder answers is a result IEEE 802.3 permits a
receiver (`Link.Eth.Receives`). -/
theorem eth_receives_rfc (sl : Slice U8) :
    ∃ out, ethernet.decode sl = ok out ∧
      Link.Eth.Receives (sl.val.map Link.ofWire)
        (match out with
        | .Ok f => .ok
            { dst := Vector.ofFn fun i => Link.ofWire (f.destination.val.getD i.val 0#u8)
              src := Vector.ofFn fun i => Link.ofWire (f.source.val.getD i.val 0#u8)
              tag := f.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256)
              payload := match f.payload with
                | .Typed n s => .typed n.val
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire)
                | .Llc s => .llc
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire) }
        | .Err e => .error (match e with
            | .TooShort => .tooShort
            | .TooLong => .tooLong
            | .UndefinedLengthType => .undefinedLengthType
            | .LengthMismatch => .lengthMismatch
            | .ReservedVid => .reservedVid)) := by
  obtain ⟨out, h, hv⟩ := eth_decode_rfc sl
  exact ⟨out, h, .envelope, true, hv.symm⟩

/-- The pad `canonical` adds is zeros. -/
theorem canonical_zero_padded (r : ethernet.Request) :
    Link.Eth.ZeroPadded (LinkEthEncode.requestOf r) (LinkEthEncode.canonical r) :=
  ⟨_, fun _ hx => (List.eq_of_mem_replicate hx), rfl⟩

/-- The Ethernet encoder, on every request: it refuses exactly the requests
no frame encodes (`Link.Eth.Encodes`), and for every other request it
returns an emitter that writes a frame the request encodes, padded with
zeros (RFC 894), which fits every sender capacity at least its size
(`Link.Eth.EncodesFor`) and, for an IPv4 datagram of at most 1500 octets, is
the frame RFC 894 asks for (`Link.Eth.Ipv4Encodes`). -/
theorem eth_encode_rfc (r : ethernet.Request) :
    let q : Link.Eth.Request :=
      ⟨Vector.ofFn fun i => Link.ofWire (r.destination.val.getD i.val 0#u8),
        Vector.ofFn fun i => Link.ofWire (r.source.val.getD i.val 0#u8),
        r.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256),
        match r.body with
        | .Typed k => .typed k.val (r.data.val.map Link.ofWire)
        | .Llc => .llc (r.data.val.map Link.ofWire)⟩
    ∃ out, ethernet.encode r = ok out ∧
      match out with
      | none => ∀ b, ¬ Link.Eth.Encodes q b
      | some e => ∃ b, Link.Eth.Encodes q b ∧ Link.Eth.ZeroPadded q b ∧
          (∀ limit, (Link.Eth.header q).length + q.body.data.length ≤ limit.withoutFcs →
            Link.Eth.EncodesFor limit q b) ∧
          (∀ d, q.body = .typed Link.Eth.etherTypeIPv4 d → d.length ≤ Link.Eth.maxClientData →
            Link.Eth.Ipv4Encodes q.dst q.src q.tag d b) ∧
          writes⟦ethernet.FrameEmitter.Insts.Fictionet_codecEmitEmit, e, b.map Link.toWire⟧ := by
  intro q
  have hq : q = LinkEthEncode.requestOf r := rfl
  obtain ⟨out, h, hv⟩ := LinkEthEncode.encode_refines r
  refine ⟨out, h, ?_⟩
  cases out with
  | none => exact fun b hb => hv ⟨b, hb⟩
  | some e =>
    have henc : Link.Eth.Encodes q (LinkEthEncode.canonical r) :=
      LinkEthEncode.canonical_encodes r hv.1
    have hzero : Link.Eth.ZeroPadded q (LinkEthEncode.canonical r) := canonical_zero_padded r
    refine ⟨LinkEthEncode.canonical r, henc, hzero, fun _ hl => ⟨hl, henc⟩, ?_,
      (writes_iff _ _ _).mp hv.2⟩
    intro d hd hl
    have hr : q = ⟨q.dst, q.src, q.tag, .typed Link.Eth.etherTypeIPv4 d⟩ := by
      rw [← hd]
    show d.length ≤ Link.Eth.maxClientData ∧
      Link.Eth.Encodes ⟨q.dst, q.src, q.tag, .typed Link.Eth.etherTypeIPv4 d⟩ _ ∧
      Link.Eth.ZeroPadded ⟨q.dst, q.src, q.tag, .typed Link.Eth.etherTypeIPv4 d⟩ _
    refine ⟨hl, ?_, ?_⟩
    · rw [← hr]; exact henc
    · rw [← hr]; exact hzero

/-- Every request the spec lets a sender send, the encoder takes, and its
emitter writes a frame the request encodes, padded with zeros. -/
theorem eth_encode_complete_rfc (p : Link.Eth.Request) (b : Link.Bytes) (hb : Link.Eth.Encodes p b) :
    ∃ (r : ethernet.Request) (e : _) (b' : Link.Bytes),
      (⟨Vector.ofFn fun i => Link.ofWire (r.destination.val.getD i.val 0#u8),
        Vector.ofFn fun i => Link.ofWire (r.source.val.getD i.val 0#u8),
        r.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256),
        match r.body with
        | .Typed k => .typed k.val (r.data.val.map Link.ofWire)
        | .Llc => .llc (r.data.val.map Link.ofWire)⟩ : Link.Eth.Request) = p ∧
      ethernet.encode r = ok (some e) ∧
      Link.Eth.Encodes p b' ∧ Link.Eth.ZeroPadded p b' ∧
      writes⟦ethernet.FrameEmitter.Insts.Fictionet_codecEmitEmit, e, b'.map Link.toWire⟧ := by
  obtain ⟨r, e, b', hr, he, hp, hw⟩ := LinkEthEncode.ethEncodeComplete p ⟨b, hb⟩
  obtain ⟨out, ho, hv⟩ := LinkEthEncode.encode_refines r
  rw [he] at ho
  simp only [ok.injEq] at ho
  rw [← ho] at hv
  refine ⟨r, e, LinkEthEncode.canonical r, hr, he, ?_, ?_, (writes_iff _ _ _).mp hv.2⟩
  · rw [← hr]; exact LinkEthEncode.canonical_encodes r hv.1
  · rw [← hr]; exact canonical_zero_padded r

/-! ## Neighbor Discovery (RFC 4861) -/

/-- An IPv6 address read from its 16 octets is `LinkWire.ip6` of their
number. -/
theorem ip6At_beBytes (n : Nat) :
    Link.Nd.ip6At ((Wire.beBytes 16 n).map Link.ofWire) 0 = LinkWire.ip6 n := by
  apply Vector.ext
  intro i hi
  simp [Link.Nd.ip6At, LinkWire.ip6, List.getD_eq_getElem?_getD]

/-- A received Prefix Information option of a valid Prefix Length is
delivered with the prefix the receiver means: the bits after the Prefix
Length cleared (RFC 4861 section 4.6.2, `Link.Nd.maskPrefix`); its other
fields as received. -/
theorem nd_received_prefix_rfc (header : ndp.Header) (info : ndp.PrefixInformation)
    (valid : info.prefix_len.val ≤ 128) :
    ∃ value, ndp.received_option header (.PrefixInformation info) =
        ok (.Ok (.PrefixInformation { info with «prefix» := value })) ∧
      Link.Nd.ip6At ((Wire.beBytes 16 value.val).map Link.ofWire) 0 =
        Link.Nd.maskPrefix (Link.Nd.ip6At ((Wire.beBytes 16 info.prefix.val).map Link.ofWire) 0)
          info.prefix_len.val := by
  obtain ⟨value, h, hv⟩ := LinkNdPrefix.received_prefix_refines header info valid
  exact ⟨value, h, by rw [ip6At_beBytes, ip6At_beBytes]; exact hv⟩

/-- The fixed part of a message, as `fixed::emit` writes it into a room
that holds it: the type octet of the header's kind, Code zero, the
checksum it is given, every reserved field zero
(`Link.Nd.fixedReservedZero`, RFC 4861 sections 4.1 to 4.5), and the
octets read back as the header's fields (`Link.Nd.bodyOf`). The rest of
the room is kept. -/
theorem nd_fixed_emit_rfc (header : ndp.Header) (checksum : Std.U16) (room : Slice U8)
    (k : Link.Nd.Kind)
    (hk : (match header with
      | .RouterSolicitation => .routerSolicitation
      | .RouterAdvertisement .. => .routerAdvertisement
      | .NeighborSolicitation .. => .neighborSolicitation
      | .NeighborAdvertisement .. => .neighborAdvertisement
      | .Redirect .. => .redirect : Link.Nd.Kind) = k)
    (hroom : k.fixedLen ≤ room.val.length) :
    ∃ (n : Usize) (room' : Slice U8), ndp.fixed.emit header checksum room = ok (.Ok n, room') ∧
      n.val = k.fixedLen ∧ room'.val.drop n.val = room.val.drop n.val ∧
      let b := (room'.val.take n.val).map Link.ofWire
      Link.Nd.kindOf (Link.byteAt b 0) = some k ∧ Link.byteAt b 1 = 0 ∧
      Link.be16At b 2 = checksum.val ∧ Link.Nd.fixedReservedZero k b ∧
      Link.Nd.bodyOf k b = (match header with
        | .RouterSolicitation => .rs
        | .RouterAdvertisement hop managed other lifetime reachable retrans =>
          .ra (if hop.val = 0 then none else some hop.val) managed other lifetime.val
            (if reachable.val = 0 then none else some reachable.val)
            (if retrans.val = 0 then none else some retrans.val)
        | .NeighborSolicitation target =>
          .ns (Link.Nd.ip6At ((Wire.beBytes 16 target.val).map Link.ofWire) 0)
        | .NeighborAdvertisement router solicited overrides target =>
          .na router solicited overrides
            (Link.Nd.ip6At ((Wire.beBytes 16 target.val).map Link.ofWire) 0)
        | .Redirect target destination =>
          .redirect (Link.Nd.ip6At ((Wire.beBytes 16 target.val).map Link.ofWire) 0)
            (Link.Nd.ip6At ((Wire.beBytes 16 destination.val).map Link.ofWire) 0)) := by
  subst hk
  obtain ⟨n, room', he, hn, hd, hr⟩ :=
    LinkNdEmitRfc.emit_reads header checksum room (by cases header <;> exact hroom)
  refine ⟨n, room', he, ?_, hd, ?_⟩
  · cases header <;> exact hn
  · cases header <;> exact ⟨hr.kind, hr.code, hr.checksum, hr.reserved, hr.body⟩

/-- `addr⟦x⟧`: the IPv6 address whose 16 octets are `x` big-endian. -/
local syntax "addr⟦" term "⟧" : term

local macro_rules
  | `(addr⟦$x⟧) => `(Link.Nd.ip6At ((Wire.beBytes 16 ($x).val).map Link.ofWire) 0)

/-- `span⟦s, b⟧`: the octets of the span `s` of `b`. -/
local syntax "span⟦" term ", " term "⟧" : term

local macro_rules
  | `(span⟦$s, $b⟧) =>
    `(((($b).val.drop ($s).start.val).take (($s).end.val - ($s).start.val)).map Link.ofWire)

/-- An option encoder, on every option: `PutOption::new` returns an emitter
that writes one framed option, which meets RFC 4861 section 4.6's sender
rules (`Link.Nd.optionSenderOk`) and which a receiver reads back as the
option it was given (`Link.Nd.interpret`). It refuses a Prefix
Information option, a Redirected Header or an option of an unknown type
only when no option a sender may send means it, and never refuses the
others. -/
theorem nd_put_option_rfc (option : ndp.NdOption) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new option bytes = ok r ∧
      match r with
      | .Ok e => ∃ o : Link.Nd.RawOption,
          writes⟦ndp.PutOption.Insts.Fictionet_codecEmitEmit, e,
            (Link.Nd.RawOption.bytes o).map Link.toWire⟧ ∧
          match option with
          | .SourceLinkLayer mac => Link.Nd.optionSenderOk o ∧
              Link.Nd.interpret o = .sourceLinkAddr (mac.val.map Link.ofWire)
          | .TargetLinkLayer mac => Link.Nd.optionSenderOk o ∧
              Link.Nd.interpret o = .targetLinkAddr (mac.val.map Link.ofWire)
          | .PrefixInformation p => Link.Nd.optionSenderOk o ∧
              Link.Nd.interpret o = .prefixInfo
                { prefixLength := p.prefix_len.val, onLink := p.on_link,
                  autonomous := p.autonomous,
                  validLifetime := Link.Nd.lifetimeOf p.valid_lifetime.val,
                  preferredLifetime := Link.Nd.lifetimeOf p.preferred_lifetime.val,
                  prefixAddr := addr⟦p.prefix⟧ }
          | .RedirectedHeader s => Link.Nd.optionSenderOk o ∧
              Link.Nd.interpret o = .redirectedHeader span⟦s, bytes⟧
          | .Mtu m => Link.Nd.optionSenderOk o ∧ Link.Nd.interpret o = .mtu m.val
          | .Unknown k s => Link.Nd.optionSenderOk o ∧
              Link.Nd.interpret o = .unrecognized k.val span⟦s, bytes⟧
      | .Err _ =>
          match option with
          | .PrefixInformation p => ∀ o, Link.Nd.optionSenderOk o →
              Link.Nd.interpret o ≠ .prefixInfo
                { prefixLength := p.prefix_len.val, onLink := p.on_link,
                  autonomous := p.autonomous,
                  validLifetime := Link.Nd.lifetimeOf p.valid_lifetime.val,
                  preferredLifetime := Link.Nd.lifetimeOf p.preferred_lifetime.val,
                  prefixAddr := addr⟦p.prefix⟧ }
          | .RedirectedHeader s => s.start.val ≤ s.end.val → s.end.val ≤ bytes.val.length →
              ∀ o, Link.Nd.optionSenderOk o →
                Link.Nd.interpret o ≠ .redirectedHeader span⟦s, bytes⟧
          | .Unknown k s => s.start.val ≤ s.end.val → s.end.val ≤ bytes.val.length →
              ∀ o, Link.Nd.optionSenderOk o →
                Link.Nd.interpret o ≠ .unrecognized k.val span⟦s, bytes⟧
          | _ => False := by
  obtain ⟨r, h, hm⟩ := LinkNdOptionRfc.put_option option bytes
  refine ⟨r, h, ?_⟩
  cases r with
  | Ok e =>
    obtain ⟨o, hw, hmeet⟩ := hm
    exact ⟨o, (writes_iff _ _ _).mp hw, by cases option <;> exact hmeet⟩
  | Err _ => cases option <;> exact hm

/-! ## Receiving a whole ND message (RFC 4861 sections 4, 6.1, 7.1, 8.1, 9) -/

/-- `received⟦R, I, env, rcv, icmp⟧`: what a caller of `ndp::Message`, with
the receiver `rcv` of type `R` (methods `I`), gets for the whole ICMPv6
message `icmp` carried in the IPv6 envelope `env`: `Message::receiving`,
then each octet in order through `Bytewise::byte`, taking the waiting
event with `Source::next` whenever `Bytewise::full` says the parser is
full, and at the end `Parse::end` and `next` for the last event. It is
the events in order, or the first refusal (`LinkNdDrive.received`). -/
local syntax "received⟦" term ", " term ", " term ", " term ", " term "⟧" : term

local macro_rules
  | `(received⟦$R, $I, $env, $rcv, $icmp⟧) => `(
    (Std.bind (ndp.Message.receiving $I $env $rcv) fun r0 =>
      match r0 with
      | .Err e => ok (Except.error e)
      | .Ok s0 =>
        Std.bind (List.foldl
          (fun (acc : Result (Except ndp.Error (List ndp.Event × ndp.Message $R))) (b : U8) =>
            Std.bind acc fun a => match a with
            | .error e => ok (.error e)
            | .ok p =>
              Std.bind (ndp.Message.Insts.Fictionet_codecParseBytewise.byte $I p.2 b) fun t =>
              Std.bind (ndp.Message.Insts.Fictionet_codecParseBytewise.full $I t) fun f =>
              if f then
                Std.bind (ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next $I t)
                  fun q => match q.1 with
                  | some (.Ok (.More ev)) => ok (.ok (p.1 ++ [ev], q.2))
                  | some (.Ok (.Last ev)) => ok (.ok (p.1 ++ [ev], q.2))
                  | some (.Err e) => ok (.error e)
                  | none => ok (.ok (p.1, q.2))
              else ok (.ok (p.1, t)))
          (ok (.ok ([], s0))) $icmp) fun a =>
        match a with
        | .error e => ok (.error e)
        | .ok p =>
          Std.bind (ndp.Message.Insts.Fictionet_codecParseParseEventError.end $I p.2) fun q =>
          match q.1 with
          | .Err e => ok (.error e)
          | .Ok _ =>
            Std.bind (ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next $I q.2)
              fun q2 => match q2.1 with
              | some (.Ok (.Last ev)) => ok (.ok (p.1 ++ [ev]))
              | some (.Ok (.More ev)) => ok (.ok (p.1 ++ [ev]))
              | some (.Err e) => ok (.error e)
              | none => ok (.ok p.1) : Result (Except ndp.Error (List ndp.Event))))

/-- `body⟦H⟧`: the RFC 4861 message body a header event stands for. -/
local syntax "body⟦" term "⟧" : term

local macro_rules
  | `(body⟦$H⟧) => `((match ($H : ndp.Header) with
    | .RouterSolicitation => .rs
    | .RouterAdvertisement hop managed other lifetime reachable retrans =>
      .ra (if hop.val = 0 then none else some hop.val) managed other lifetime.val
        (if reachable.val = 0 then none else some reachable.val)
        (if retrans.val = 0 then none else some retrans.val)
    | .NeighborSolicitation target => .ns addr⟦target⟧
    | .NeighborAdvertisement router solicited overrides target =>
      .na router solicited overrides addr⟦target⟧
    | .Redirect target destination => .redirect addr⟦target⟧ addr⟦destination⟧ : Link.Nd.Body))

/-- `opt⟦o, icmp⟧`: the RFC 4861 option value an option event stands for,
its spans read from the message `icmp`. -/
local syntax "opt⟦" term ", " term "⟧" : term

local macro_rules
  | `(opt⟦$o, $D⟧) => `((match ($o : ndp.NdOption) with
    | .SourceLinkLayer m => .sourceLinkAddr (m.val.map Link.ofWire)
    | .TargetLinkLayer m => .targetLinkAddr (m.val.map Link.ofWire)
    | .PrefixInformation p => .prefixInfo
        { prefixLength := p.prefix_len.val, onLink := p.on_link, autonomous := p.autonomous,
          validLifetime := Link.Nd.lifetimeOf p.valid_lifetime.val,
          preferredLifetime := Link.Nd.lifetimeOf p.preferred_lifetime.val,
          prefixAddr := addr⟦p.prefix⟧ }
    | .RedirectedHeader sp =>
      .redirectedHeader (((($D).drop sp.start.val).take (sp.end.val - sp.start.val)).map Link.ofWire)
    | .Mtu m => .mtu m.val
    | .Unknown k sp =>
      .unrecognized k.val (((($D).drop sp.start.val).take (sp.end.val - sp.start.val)).map
        Link.ofWire) : Link.Nd.Option'))

theorem received_eq {R : Type} (I : ndp.ReceiverView R) (env : ndp.Envelope) (rcv : R)
    (icmp : List U8) : LinkNdDrive.received I env rcv icmp = received⟦R, I, env, rcv, icmp⟧ := rfl

theorem body_eq (H : ndp.Header) : LinkNdValidate.bodyView H = body⟦H⟧ := by
  cases H <;> simp [LinkNdValidate.bodyView, ip6At_beBytes]

theorem opt_eq (D : List U8) (o : ndp.NdOption) : LinkNdOptionRead.meaning D o = opt⟦o, D⟧ := by
  cases o <;> rfl

/-- The receiver's answers, and the envelope, in the spec's terms: what
`received_receives` and `received_rejects` take. -/
theorem receiver_calls {R : Type} (I : ndp.ReceiverView R) (rcv : R) (rx : Link.Nd.Receiver)
    (hrole : I.role rcv = ok (match rx.role with | .host => .Host | .router => .Router))
    (hvalid : ∀ a, I.valid rcv a = ok (rx.valid addr⟦a⟧))
    (hproxied : ∀ a, I.proxied rcv a = ok (rx.proxied addr⟦a⟧))
    (htentative : ∀ a, I.tentative rcv a = ok (rx.tentative addr⟦a⟧))
    (hfirst : ∀ d, ∃ hop, I.first_hop rcv d = ok hop ∧
      hop.map (fun x => addr⟦x⟧) = rx.firstHop addr⟦d⟧) :
    LinkNdHeader.ReceiverCalls I rcv rx where
  role := by rw [hrole]; cases rx.role <;> rfl
  valid a := by rw [hvalid, ip6At_beBytes]
  proxied a := by rw [hproxied, ip6At_beBytes]
  tentative a := by rw [htentative, ip6At_beBytes]
  firstHop d := by
    obtain ⟨hop, h1, h2⟩ := hfirst d
    refine ⟨hop, h1, ?_⟩
    rw [← ip6At_beBytes, ← h2]
    cases hop <;> simp [ip6At_beBytes]

theorem envelope_fields (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = addr⟦env.source⟧) (hdst : ip.dst = addr⟦env.destination⟧)
    (hext : ip.extensionHeaders.length = env.extension_length.val)
    (hcd : ip.checksumDestination = env.checksum_destination.map (fun x => addr⟦x⟧)) :
    ip.src = LinkWire.ip6 env.source.val ∧ ip.dst = LinkWire.ip6 env.destination.val ∧
      Wire.beBytes 16 env.source.val = ip.src.toList.map Link.toWire ∧
      Wire.beBytes 16 (LinkNdChecksum.destination env).val =
        ip.pseudoDestination.toList.map Link.toWire := by
  rw [ip6At_beBytes] at hsrc hdst
  refine ⟨hsrc, hdst, by rw [hsrc, LinkWire.ip6_bytes], ?_⟩
  unfold LinkNdChecksum.destination Link.Nd.IpFields.pseudoDestination
  by_cases he : env.extension_length = 0#usize
  · have hz : ip.extensionHeaders.isEmpty = true := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hext, he]; rfl
    simp [he, hz, hdst]
  · have hz : ip.extensionHeaders.isEmpty = false := by
      cases h : ip.extensionHeaders.isEmpty
      · rfl
      · rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hext] at h
        exact absurd (UScalar.eq_of_val_eq (by simpa using h)) he
    simp only [he, ↓reduceIte, hz, Bool.false_eq_true, hcd, hdst]
    cases env.checksum_destination <;> simp [ip6At_beBytes]

/-- The ND parser, on every message, against RFC 4861: what a caller of
`ndp::Message` gets for a whole ICMPv6 message is an outcome
`Link.Nd.Receives` allows. It is the header event, one event for each
option the message delivers and then `End`, and the receiver accepts the
body the header stands for with the options the events stand for (each
what `Link.Nd.interpret` reads, a Prefix Information prefix masked by
`Link.Nd.maskPrefix`); or it is a refusal, and the receiver discards the
message. The receiver's answers and the envelope are the spec's receiver
and IPv6 fields; the message is at most 2^32 - 1 octets, the most the
32-bit upper-layer length of the checksum pseudo-header carries. -/
theorem nd_receive_rfc {R : Type} (I : ndp.ReceiverView R) (rcv : R) (rx : Link.Nd.Receiver)
    (hwf : rx.WellFormed)
    (hrole : I.role rcv = ok (match rx.role with | .host => .Host | .router => .Router))
    (hvalid : ∀ a, I.valid rcv a = ok (rx.valid addr⟦a⟧))
    (hproxied : ∀ a, I.proxied rcv a = ok (rx.proxied addr⟦a⟧))
    (htentative : ∀ a, I.tentative rcv a = ok (rx.tentative addr⟦a⟧))
    (hfirst : ∀ d, ∃ hop, I.first_hop rcv d = ok hop ∧
      hop.map (fun x => addr⟦x⟧) = rx.firstHop addr⟦d⟧)
    (hmtu : ∃ m, I.configured_mtu rcv = ok m ∧ m.map (fun x => x.val) = rx.configuredMtu)
    (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = addr⟦env.source⟧) (hdst : ip.dst = addr⟦env.destination⟧)
    (hhop : ip.hopLimit = env.hop_limit.val)
    (hext : ip.extensionHeaders.length = env.extension_length.val)
    (hcd : ip.checksumDestination = env.checksum_destination.map (fun x => addr⟦x⟧))
    (icmp : List U8) (hlen : icmp.length ≤ 4294967295) :
    ∃ r, received⟦R, I, env, rcv, icmp⟧ = ok r ∧
      match r with
      | .ok evs => ∃ (H : ndp.Header) (os : List ndp.NdOption),
          evs = .Header H :: os.map .Option ++ [.End] ∧
          Link.Nd.Receives rx ip (icmp.map Link.ofWire)
            (.accept body⟦H⟧ (os.map fun o => opt⟦o, icmp⟧))
      | .error _ => Link.Nd.Receives rx ip (icmp.map Link.ofWire) .discard := by
  obtain ⟨hs, hd, hsb, hdb⟩ := envelope_fields env ip hsrc hdst hext hcd
  obtain ⟨r, hr, hm⟩ := LinkNdReceive.received_receives I rx hwf rcv
    (receiver_calls I rcv rx hrole hvalid hproxied htentative hfirst) hmtu env ip hs hd hhop hsb
    hdb icmp hlen
  refine ⟨r, by rw [← received_eq]; exact hr, ?_⟩
  cases r with
  | ok evs =>
    obtain ⟨H, os, he, hrec⟩ := hm
    refine ⟨H, os, he, ?_⟩
    rw [body_eq] at hrec
    have hfun : LinkNdOptionRead.meaning icmp = fun o => opt⟦o, icmp⟧ := funext (opt_eq icmp)
    rw [hfun] at hrec
    exact hrec
  | error e => exact hm

/-- The ND parser refuses exactly what RFC 4861 lets a receiver discard:
a message of an ND type it refuses breaks a rule (`Link.Nd.Rejects`), or
is valid (`Link.Nd.Valid`) with a used option the receiver cannot use on
Ethernet; a message it takes breaks no rule. A Redirect received by a
router, which the router may discard privately (section 8.2), is the one
exception to the first. -/
theorem nd_rejects_rfc {R : Type} (I : ndp.ReceiverView R) (rcv : R) (rx : Link.Nd.Receiver)
    (hwf : rx.WellFormed)
    (hrole : I.role rcv = ok (match rx.role with | .host => .Host | .router => .Router))
    (hvalid : ∀ a, I.valid rcv a = ok (rx.valid addr⟦a⟧))
    (hproxied : ∀ a, I.proxied rcv a = ok (rx.proxied addr⟦a⟧))
    (htentative : ∀ a, I.tentative rcv a = ok (rx.tentative addr⟦a⟧))
    (hfirst : ∀ d, ∃ hop, I.first_hop rcv d = ok hop ∧
      hop.map (fun x => addr⟦x⟧) = rx.firstHop addr⟦d⟧)
    (hmtu : ∃ m, I.configured_mtu rcv = ok m ∧ m.map (fun x => x.val) = rx.configuredMtu)
    (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = addr⟦env.source⟧) (hdst : ip.dst = addr⟦env.destination⟧)
    (hhop : ip.hopLimit = env.hop_limit.val)
    (hext : ip.extensionHeaders.length = env.extension_length.val)
    (hcd : ip.checksumDestination = env.checksum_destination.map (fun x => addr⟦x⟧))
    (icmp : List U8) (hlen : icmp.length ≤ 4294967295) :
    ∃ r, received⟦R, I, env, rcv, icmp⟧ = ok r ∧
      match r with
      | .ok _ => ∀ e, ¬ Link.Nd.Rejects rx ip (icmp.map Link.ofWire) e
      | .error _ => ∀ k, Link.Nd.kindOf (Link.byteAt (icmp.map Link.ofWire) 0) = some k →
          ¬ (rx.role = .router ∧ k = .redirect) →
          (∃ e, Link.Nd.Rejects rx ip (icmp.map Link.ofWire) e) ∨
            ∃ m, Link.Nd.Valid rx ip (icmp.map Link.ofWire) m ∧
              (Link.Nd.usedOptions m).any Link.Nd.unusableOnEthernet = true := by
  obtain ⟨hs, hd, hsb, hdb⟩ := envelope_fields env ip hsrc hdst hext hcd
  obtain ⟨r, hr, hm⟩ := LinkNdReceive.received_rejects I rx hwf rcv
    (receiver_calls I rcv rx hrole hvalid hproxied htentative hfirst) hmtu env ip hs hd hhop hsb
    hdb icmp hlen
  exact ⟨r, by rw [← received_eq]; exact hr, hm⟩

/-! ## The frame check sequence (IEEE 802.3 clauses 3.2.9, 3.4, 4.2.4.2.1, 4.2.9) -/

/-- The FCS of a frame of at least four octets (every frame has 60): the
four octets of clause 3.2.9's CRC, x^31 first in transmission order. -/
theorem eth_fcs_rfc (frame : Slice U8) (h : 4 ≤ frame.val.length) :
    ∃ a, ethernet.fcs frame = ok a ∧
      a.val.map Link.ofWire = Link.Eth.fcsOctets (frame.val.map Link.ofWire) :=
  LinkEthFcs.fcs_spec frame h

/-- The decoder of frames that end with their FCS, on every input: it gives
what the spec's decoder with FCS at the envelope capacity gives
(`Link.Eth.decodeWithFcs`): too short, too long, a bad FCS, in that order,
and then the frame before the FCS as `Link.Eth.decode` reads it. A span is
the octets of the input between its two ends. -/
theorem eth_decode_with_fcs_rfc (sl : Slice U8) :
    ∃ out, ethernet.decode_with_fcs sl = ok out ∧
      (match out with
        | .Ok f => .ok
            { dst := Vector.ofFn fun i => Link.ofWire (f.destination.val.getD i.val 0#u8)
              src := Vector.ofFn fun i => Link.ofWire (f.source.val.getD i.val 0#u8)
              tag := f.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256)
              payload := match f.payload with
                | .Typed n s => .typed n.val
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire)
                | .Llc s => .llc
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire) }
        | .Err e => .error (match e with
            | .Frame .TooShort => .tooShort
            | .Frame .TooLong => .tooLong
            | .Frame .UndefinedLengthType => .undefinedLengthType
            | .Frame .LengthMismatch => .lengthMismatch
            | .Frame .ReservedVid => .reservedVid
            | .BadFcs => .badFcs) : Except Link.Eth.Error Link.Eth.Frame) =
        Link.Eth.decodeWithFcs (sl.val.map Link.ofWire) := by
  obtain ⟨out, h, hv⟩ := LinkEthFcs.decode_with_fcs_refines sl
  refine ⟨out, h, ?_⟩
  rw [← hv]
  cases out with
  | Ok f =>
    rcases f with ⟨d, s, t, pl⟩
    cases pl <;> rfl
  | Err e => rcases e with (e | _) <;> try cases e
             all_goals rfl

/-- What the decoder of frames with FCS answers is a result IEEE 802.3
permits a receiver (`Link.Eth.ReceivesWithFcs`). -/
theorem eth_receives_with_fcs_rfc (sl : Slice U8) :
    ∃ out, ethernet.decode_with_fcs sl = ok out ∧
      Link.Eth.ReceivesWithFcs (sl.val.map Link.ofWire)
        (match out with
        | .Ok f => .ok
            { dst := Vector.ofFn fun i => Link.ofWire (f.destination.val.getD i.val 0#u8)
              src := Vector.ofFn fun i => Link.ofWire (f.source.val.getD i.val 0#u8)
              tag := f.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256)
              payload := match f.payload with
                | .Typed n s => .typed n.val
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire)
                | .Llc s => .llc
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire) }
        | .Err e => .error (match e with
            | .Frame .TooShort => .tooShort
            | .Frame .TooLong => .tooLong
            | .Frame .UndefinedLengthType => .undefinedLengthType
            | .Frame .LengthMismatch => .lengthMismatch
            | .Frame .ReservedVid => .reservedVid
            | .BadFcs => .badFcs)) := by
  obtain ⟨out, h, hv⟩ := eth_decode_with_fcs_rfc sl
  exact ⟨out, h, .envelope, true, hv.symm⟩

/-- The encoder with FCS, on every request: it refuses exactly the requests
no frame with FCS encodes (`Link.Eth.EncodesWithFcs`), and for every other
request it returns an emitter that writes a frame the request encodes,
followed by that frame's FCS. -/
theorem eth_encode_with_fcs_rfc (r : ethernet.Request) :
    let q : Link.Eth.Request :=
      ⟨Vector.ofFn fun i => Link.ofWire (r.destination.val.getD i.val 0#u8),
        Vector.ofFn fun i => Link.ofWire (r.source.val.getD i.val 0#u8),
        r.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256),
        match r.body with
        | .Typed k => .typed k.val (r.data.val.map Link.ofWire)
        | .Llc => .llc (r.data.val.map Link.ofWire)⟩
    ∃ out, ethernet.encode_with_fcs r = ok out ∧
      match out with
      | none => ∀ b, ¬ Link.Eth.EncodesWithFcs q b
      | some e => ∃ b, Link.Eth.EncodesWithFcs q b ∧
          writes⟦ethernet.FcsEmitter.Insts.Fictionet_codecEmitEmit, e, b.map Link.toWire⟧ := by
  intro q
  obtain ⟨out, h, hv⟩ := LinkEthFcs.encode_with_fcs_refines r
  refine ⟨out, h, ?_⟩
  cases out with
  | none => exact fun b ⟨f, hf, _⟩ => hv ⟨f, hf⟩
  | some e =>
    obtain ⟨hvalid, hw⟩ := hv
    exact ⟨_, ⟨_, LinkEthEncode.canonical_encodes r hvalid, rfl⟩, (writes_iff _ _ _).mp hw⟩

/-! ## The DEI at a port (IEEE 802.1Q-2014 clause 6.9.3) -/

/-- The encoder at a port whose Use_DEI is `useDei`, for a service request
whose drop_eligible is `de`, on every request: it refuses exactly the
requests no frame encodes at the port (`Link.Eth.EncodesAtPort`), and for
every other request it returns an emitter that writes a frame the request
encodes at the port: the addresses, the client and the PCP and VID of the
tag are the request's, and the DEI is drop_eligible when Use_DEI is true
and zero when it is false. -/
theorem eth_encode_at_port_rfc (r : ethernet.Request) (useDei de : Bool) :
    let fits : Link.Eth.Request → Prop := fun q =>
      q.dst = Vector.ofFn (fun i => Link.ofWire (r.destination.val.getD i.val 0#u8)) ∧
      q.src = Vector.ofFn (fun i => Link.ofWire (r.source.val.getD i.val 0#u8)) ∧
      q.body = (match r.body with
        | .Typed k => .typed k.val (r.data.val.map Link.ofWire)
        | .Llc => .llc (r.data.val.map Link.ofWire)) ∧
      q.tag.map (fun t => (t.pcp, t.vid)) =
        r.tag.map (fun v => ((Link.Eth.tciOf (v.val / 256) (v.val % 256)).pcp,
          (Link.Eth.tciOf (v.val / 256) (v.val % 256)).vid))
    ∃ out, ethernet.encode_at_port r useDei de = ok out ∧
      match out with
      | none => ∀ q b, fits q → ¬ Link.Eth.EncodesAtPort de q b useDei
      | some e => ∃ q b, fits q ∧ Link.Eth.EncodesAtPort de q b useDei ∧
          writes⟦ethernet.FrameEmitter.Insts.Fictionet_codecEmitEmit, e, b.map Link.toWire⟧ := by
  intro fits
  have hm : ∀ q, fits q ↔ LinkEthPort.Matches r q := by
    intro q
    simp only [fits, LinkEthPort.Matches, LinkEthEncode.requestOf, Option.map_map]
    rfl
  obtain ⟨out, h, hv⟩ := LinkEthPort.encode_at_port_refines r useDei de
  refine ⟨out, h, ?_⟩
  cases out with
  | none => exact fun q b hq => hv q b ((hm q).mp hq)
  | some e =>
    obtain ⟨q, b, hq, he, hw⟩ := hv
    exact ⟨q, b, (hm q).mpr hq, he, (writes_iff _ _ _).mp hw⟩

/-! ## ARP on Ethernet (RFC 826 Packet format, RFC 7042 appendix B) -/

/-- The Ethernet request `arp::ethernet_request` builds for an ARP packet,
for every station address `sender`, destination and packet octets: from
`sender`, to the broadcast address when no destination is given (a
request) or to the given requester's address (a reply), of type 0x0806
and untagged, carrying the octets of every packet they spell
(`Link.Arp.EthFrameFor`). -/
theorem arp_eth_frame_rfc (sender : Array U8 6#usize) (toHw : Option (Array U8 6#usize))
    (packet : Slice U8) :
    ∃ r, arp.ethernet_request sender toHw packet = ok r ∧ r.tag = none ∧
      ∀ p : Link.Arp.Packet, Link.Arp.bytes p = packet.val.map Link.ofWire →
        Link.Arp.EthFrameFor (sender.val.map Link.ofWire) p
          (toHw.map fun h => h.val.map Link.ofWire)
          ⟨Vector.ofFn fun i => Link.ofWire (r.destination.val.getD i.val 0#u8),
            Vector.ofFn fun i => Link.ofWire (r.source.val.getD i.val 0#u8),
            r.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256),
            match r.body with
            | .Typed k => .typed k.val (r.data.val.map Link.ofWire)
            | .Llc => .llc (r.data.val.map Link.ofWire)⟩ :=
  LinkArpFrame.ethernet_request_refines sender toHw packet


end LinkRfc
