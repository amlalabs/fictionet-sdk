import DnsEncoder
import DnsFraming

/-! # Per-rule rows of the encoder

Each theorem states one rule of `rfc/dns` over `Message::emitter` and
`WriteMessage::emit` for borrowed fields that stand for a message `m` (the
hypotheses of `DnsEncoder.emitter_rfc`, written out in full), and is
`emitter_rfc` applied to that rule. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncRows

open DnsEncoder

/-- A list is related to itself by a reflexive relation. -/
theorem forall₂_self {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) :
    ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (hR a) (forall₂_self hR l)

/-- Every RR of a message within the RFCs' limits is one that fits. -/
theorem records_fit {m : Dns.Message} (hm : Dns.Wire.MessageFits m) :
    ∀ r ∈ m.records, Dns.Wire.RRFits r := by
  obtain ⟨-, han, hns, har, -⟩ := hm
  intro r hr
  simp only [Dns.Message.records, List.mem_append] at hr
  rcases hr with (h | h) | h
  · exact han r h
  · exact hns r h
  · simp only [Dns.Message.additionalRRs, List.mem_filterMap] at h
    obtain ⟨a, ha, hx⟩ := h
    cases a with
    | rr x =>
      simp only [Option.some.injEq] at hx
      subst hx
      exact har _ ha
    | opt o => simp at hx

/-- An RR that fits is valid on the wire, in any message within the RFCs'
limits that meets the sender rules and holds it. -/
theorem wireValid_of_fits {m : Dns.Message} (hm : Dns.Wire.MessageFits m)
    (hs : Dns.SenderRules m) {r : Dns.RR} (hr : r ∈ m.records) : r.WireValid := by
  have hf := records_fit hm r hr
  obtain ⟨-, -, hfit, -⟩ := hf
  obtain ⟨tbl', hd⟩ := Dns.Wire.decodeRData_enc (Dns.flatRData r.rdata) false []
    (Dns.rdataFormat r.type.val r.rclass.val) r.rdata hfit (Dns.Wire.at_whole _)
  refine ⟨⟨Dns.flatRData r.rdata, [], 0, 0 + (Dns.flatRData r.rdata).length, ?_⟩,
    m, Dns.Encode.message m, Dns.Spelling.encodes_message hm hs, hr⟩
  rw [hd]
  simp

/-- RFC 1035 4.1.1-4.1.3: what the encoder writes for a message it accepts is
its full encoding (`Dns.FullEncoding m (some b)`). -/
theorem emitter_fullEncoding (msg : dns_message.Message) (bytes : Slice U8) (sc : dns_message.Scratch)
    (m : Dns.Message) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hh : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val))
    (hq : List.Forall₂ (fun (q : dns_message.Question) (x : Dns.Question) =>
      q.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        q.name.wire.end.val q.name.wire.start.val = .ok (x.qname, q.name.wire.end.val, t)) ∧
      x.qtype.val = q.kind.val ∧ x.qclass.val = q.class.val) msg.questions.val m.question)
    (han : List.Forall₂ (fun (r : dns_message.Record) (x : Dns.RR) =>
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
      x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
      Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
        (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata) msg.answers.val m.answer)
    (hns : List.Forall₂ (fun (r : dns_message.Record) (x : Dns.RR) =>
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
      x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
      Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
        (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata) msg.authorities.val m.authority)
    (har : List.Forall₂ (fun (r : dns_message.Record) (a : Dns.AdditionalRecord) =>
      match a with
      | .rr x => r.kind.val ≠ 41 ∧
        r.name.wire.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
          r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
        x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
        r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
          (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val =
            .ok (x.rdata, t)) ∧
        Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
          (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata
      | .opt o => r.kind.val = 41 ∧ r.name.wire.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
          r.name.wire.end.val r.name.wire.start.val = .ok ([], r.name.wire.end.val, t)) ∧
        o.udpPayloadSize.val = r.class.val ∧ o.extendedRcode.val = r.ttl.val / 2 ^ 24 ∧
        o.version.val = r.ttl.val / 2 ^ 16 % 2 ^ 8 ∧ o.dnssecOk = (r.ttl.val / 2 ^ 15 % 2 == 1) ∧
        o.z.val = r.ttl.val % 2 ^ 15 ∧
        r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
        Dns.decodeOptions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val)
          r.data.end.val r.data.start.val = .ok o.options) msg.additionals.val m.additional) :
    ∃ res sc', dns_message.Message.emitter msg bytes sc = ok (res, sc') ∧
      match res with
      | .Ok w => ∀ out : Slice U8, (Dns.Encode.message m).length ≤ out.length →
          out.length + 65600 ≤ Usize.max →
          ∃ (n : Usize) (w' : dns_message.WriteMessage) (out' : Slice U8),
            dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out = ok ((n, true), w', out') ∧
            Dns.FullEncoding m (some ((List.map (fun b : U8 => UInt8.ofBitVec b.bv) out'.val).take n.val))
      | .Err _ => ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m) := by
  obtain ⟨res, sc', hem, h⟩ := emitter_rfc msg bytes sc m hmax hh hq han hns har
  refine ⟨res, sc', hem, ?_⟩
  cases res with
  | Ok w =>
    obtain ⟨-, -, hw⟩ := h
    intro out hroom hmo
    obtain ⟨n, w', out', he, -, -, henc, -⟩ := hw out hroom hmo
    exact ⟨n, w', out', he, henc⟩
  | Err e => exact h

/-- RFC 1035 3.2.1, 4.1.3: every RR of a message the encoder accepts is
valid on the wire (`Dns.RR.WireValid`): its RDATA is the format's, and it
is sent in an encoding the spec allows. -/
theorem emitter_wireValid (msg : dns_message.Message) (bytes : Slice U8) (sc : dns_message.Scratch)
    (m : Dns.Message) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hh : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val))
    (hq : List.Forall₂ (fun (q : dns_message.Question) (x : Dns.Question) =>
      q.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        q.name.wire.end.val q.name.wire.start.val = .ok (x.qname, q.name.wire.end.val, t)) ∧
      x.qtype.val = q.kind.val ∧ x.qclass.val = q.class.val) msg.questions.val m.question)
    (han : List.Forall₂ (fun (r : dns_message.Record) (x : Dns.RR) =>
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
      x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
      Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
        (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata) msg.answers.val m.answer)
    (hns : List.Forall₂ (fun (r : dns_message.Record) (x : Dns.RR) =>
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
      x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
      Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
        (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata) msg.authorities.val m.authority)
    (har : List.Forall₂ (fun (r : dns_message.Record) (a : Dns.AdditionalRecord) =>
      match a with
      | .rr x => r.kind.val ≠ 41 ∧
        r.name.wire.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
          r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
        x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
        r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
          (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val =
            .ok (x.rdata, t)) ∧
        Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
          (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata
      | .opt o => r.kind.val = 41 ∧ r.name.wire.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
          r.name.wire.end.val r.name.wire.start.val = .ok ([], r.name.wire.end.val, t)) ∧
        o.udpPayloadSize.val = r.class.val ∧ o.extendedRcode.val = r.ttl.val / 2 ^ 24 ∧
        o.version.val = r.ttl.val / 2 ^ 16 % 2 ^ 8 ∧ o.dnssecOk = (r.ttl.val / 2 ^ 15 % 2 == 1) ∧
        o.z.val = r.ttl.val % 2 ^ 15 ∧
        r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
        Dns.decodeOptions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val)
          r.data.end.val r.data.start.val = .ok o.options) msg.additionals.val m.additional) :
    ∃ res sc', dns_message.Message.emitter msg bytes sc = ok (res, sc') ∧
      match res with
      | .Ok _ => ∀ r ∈ m.records, r.WireValid
      | .Err _ => ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m) := by
  obtain ⟨res, sc', hem, h⟩ := emitter_rfc msg bytes sc m hmax hh hq han hns har
  refine ⟨res, sc', hem, ?_⟩
  cases res with
  | Ok w =>
    obtain ⟨hfits, hsend, -⟩ := h
    exact fun r hr => wireValid_of_fits hfits hsend hr
  | Err e => exact h

/-- RFC 3597 3: the RDATA of every record the encoder writes, read back by the
spec's decoder, is the RDATA it was given (`Dns.RDataTransparent`), in every
section. -/
theorem emitter_transparent (msg : dns_message.Message) (bytes : Slice U8) (sc : dns_message.Scratch)
    (m : Dns.Message) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hh : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val))
    (hq : List.Forall₂ (fun (q : dns_message.Question) (x : Dns.Question) =>
      q.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        q.name.wire.end.val q.name.wire.start.val = .ok (x.qname, q.name.wire.end.val, t)) ∧
      x.qtype.val = q.kind.val ∧ x.qclass.val = q.class.val) msg.questions.val m.question)
    (han : List.Forall₂ (fun (r : dns_message.Record) (x : Dns.RR) =>
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
      x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
      Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
        (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata) msg.answers.val m.answer)
    (hns : List.Forall₂ (fun (r : dns_message.Record) (x : Dns.RR) =>
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
      x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
      Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
        (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata) msg.authorities.val m.authority)
    (har : List.Forall₂ (fun (r : dns_message.Record) (a : Dns.AdditionalRecord) =>
      match a with
      | .rr x => r.kind.val ≠ 41 ∧
        r.name.wire.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
          r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
        x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
        r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
          (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val =
            .ok (x.rdata, t)) ∧
        Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
          (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata
      | .opt o => r.kind.val = 41 ∧ r.name.wire.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
          r.name.wire.end.val r.name.wire.start.val = .ok ([], r.name.wire.end.val, t)) ∧
        o.udpPayloadSize.val = r.class.val ∧ o.extendedRcode.val = r.ttl.val / 2 ^ 24 ∧
        o.version.val = r.ttl.val / 2 ^ 16 % 2 ^ 8 ∧ o.dnssecOk = (r.ttl.val / 2 ^ 15 % 2 == 1) ∧
        o.z.val = r.ttl.val % 2 ^ 15 ∧
        r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
        Dns.decodeOptions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val)
          r.data.end.val r.data.start.val = .ok o.options) msg.additionals.val m.additional) :
    ∃ res sc', dns_message.Message.emitter msg bytes sc = ok (res, sc') ∧
      match res with
      | .Ok w => ∀ out : Slice U8, (Dns.Encode.message m).length ≤ out.length →
          out.length + 65600 ≤ Usize.max →
          ∃ (n : Usize) (w' : dns_message.WriteMessage) (out' : Slice U8) (actual : Dns.Message),
            dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out = ok ((n, true), w', out') ∧
            Dns.decode ((List.map (fun b : U8 => UInt8.ofBitVec b.bv) out'.val).take n.val) = .ok actual ∧
            List.Forall₂ Dns.RDataTransparent m.answer actual.answer ∧
            List.Forall₂ Dns.RDataTransparent m.authority actual.authority ∧
            List.Forall₂ Dns.RDataTransparent m.additionalRRs actual.additionalRRs
      | .Err _ => ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m) := by
  obtain ⟨res, sc', hem, h⟩ := emitter_rfc msg bytes sc m hmax hh hq han hns har
  refine ⟨res, sc', hem, ?_⟩
  cases res with
  | Ok w =>
    obtain ⟨hfits, -, hw⟩ := h
    intro out hroom hmo
    obtain ⟨n, w', out', he, -, ht, -, -⟩ := hw out hroom hmo
    refine ⟨n, w', out', m, he, ?_,
      forall₂_self (R := Dns.RDataTransparent) (fun _ => rfl) _,
      forall₂_self (R := Dns.RDataTransparent) (fun _ => rfl) _,
      forall₂_self (R := Dns.RDataTransparent) (fun _ => rfl) _⟩
    rw [ht]
    exact Dns.Wire.decode_message false hfits
  | Err e => exact h

/-- RFC 1035 4.2.2, RFC 7766 8: what the encoder writes, framed by
`StreamMessage::write_to_prefix`, is a TCP encoding of the message
(`Dns.TcpEncodes`). -/
theorem emitter_tcpEncodes (msg : dns_message.Message) (bytes : Slice U8) (sc : dns_message.Scratch)
    (m : Dns.Message) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hh : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val))
    (hq : List.Forall₂ (fun (q : dns_message.Question) (x : Dns.Question) =>
      q.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        q.name.wire.end.val q.name.wire.start.val = .ok (x.qname, q.name.wire.end.val, t)) ∧
      x.qtype.val = q.kind.val ∧ x.qclass.val = q.class.val) msg.questions.val m.question)
    (han : List.Forall₂ (fun (r : dns_message.Record) (x : Dns.RR) =>
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
      x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
      Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
        (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata) msg.answers.val m.answer)
    (hns : List.Forall₂ (fun (r : dns_message.Record) (x : Dns.RR) =>
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
        r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
      x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
      Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
        (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata) msg.authorities.val m.authority)
    (har : List.Forall₂ (fun (r : dns_message.Record) (a : Dns.AdditionalRecord) =>
      match a with
      | .rr x => r.kind.val ≠ 41 ∧
        r.name.wire.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
          r.name.wire.end.val r.name.wire.start.val = .ok (x.name, r.name.wire.end.val, t)) ∧
        x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
        r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) false []
          (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val =
            .ok (x.rdata, t)) ∧
        Dns.slice (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) r.data.start.val
          (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata
      | .opt o => r.kind.val = 41 ∧ r.name.wire.end.val ≤ bytes.length ∧
        (∃ t, Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val) []
          r.name.wire.end.val r.name.wire.start.val = .ok ([], r.name.wire.end.val, t)) ∧
        o.udpPayloadSize.val = r.class.val ∧ o.extendedRcode.val = r.ttl.val / 2 ^ 24 ∧
        o.version.val = r.ttl.val / 2 ^ 16 % 2 ^ 8 ∧ o.dnssecOk = (r.ttl.val / 2 ^ 15 % 2 == 1) ∧
        o.z.val = r.ttl.val % 2 ^ 15 ∧
        r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
        Dns.decodeOptions (List.map (fun b : U8 => UInt8.ofBitVec b.bv) bytes.val)
          r.data.end.val r.data.start.val = .ok o.options) msg.additionals.val m.additional) :
    ∃ res sc', dns_message.Message.emitter msg bytes sc = ok (res, sc') ∧
      match res with
      | .Ok w => ∀ out : Slice U8, (Dns.Encode.message m).length ≤ out.length →
          out.length + 65600 ≤ Usize.max →
          ∃ (n : Usize) (w' : dns_message.WriteMessage) (out' : Slice U8),
            dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out = ok ((n, true), w', out') ∧
            ∀ (sm : dns_framing.StreamMessage) (frame : Slice U8),
              sm.message.val = out'.val.take n.val → n.val < 2 ^ 16 → n.val + 2 ≤ frame.length →
              ∃ (k : Usize) (frame' : Slice U8),
                dns_framing.StreamMessage.write_to_prefix sm frame = ok (.Ok k, frame') ∧
                Dns.TcpEncodes m
                  ((List.map (fun b : U8 => UInt8.ofBitVec b.bv) frame'.val).take k.val)
      | .Err _ => ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m) := by
  obtain ⟨res, sc', hem, h⟩ := emitter_rfc msg bytes sc m hmax hh hq han hns har
  refine ⟨res, sc', hem, ?_⟩
  cases res with
  | Ok w =>
    obtain ⟨-, -, hw⟩ := h
    intro out hroom hmo
    obtain ⟨n, w', out', he, hn, ht, henc, -⟩ := hw out hroom hmo
    refine ⟨n, w', out', he, fun sm frame hsm h16 hroom2 => ?_⟩
    have hlen : sm.message.length = n.val := by
      have h1 : sm.message.length = sm.message.val.length := rfl
      rw [h1, hsm, List.length_take]
      have h2 : (List.map (fun b : U8 => UInt8.ofBitVec b.bv) out'.val).take n.val =
          Dns.Encode.message m := ht
      have h3 := congrArg List.length h2
      rw [List.length_take, List.length_map, hn] at h3
      omega
    obtain ⟨r, frame', hwr, hok, -, -⟩ := DnsFraming.write_tcpFrame sm frame
    obtain ⟨k, rfl, -, hk, -⟩ := hok (by omega) (by omega)
    refine ⟨k, frame', hwr, _, ?_, ?_, by rw [List.map_take] at hk; exact hk⟩
    · rw [hsm, List.map_take]; exact henc
    · rw [hsm]; simp only [List.length_map, List.length_take]; omega
  | Err e => exact h

end DnsEncRows
