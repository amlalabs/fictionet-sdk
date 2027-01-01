import DnsEncCheck
import DnsEncLogic
import DnsEncWrite
import Dns.Facts.Spelling

/-! # The whole-message encoder against the RFC spec

`Message::emitter` and `WriteMessage::emit` (crates/protocols/dns/src/dns/message.rs)
against `Dns.Encodes` (rfc/dns), the encoder's counterpart of the reader's
`DnsMessage.read_message_rfc`.

`emitter_rfc`: take borrowed fields that stand for a message `m` of the RFC
spec: the ID and flag word give `m`'s header as the spec reads it; each
question, record and OPT record is a span of the caller's octets the spec
reads, with no table of prior occurrences, as `m`'s entry, RDATA lying
written in full. The emitter returns, and

* it accepts exactly when `m` is within the RFCs' field limits
  (`Dns.Wire.MessageFits`) and meets the sender rules (`Dns.SenderRules`):
  the encoder checks them, nothing assumes them;
* what it accepts, its writer writes in one call into any room that holds
  it: the spec's uncompressed encoding of `m`, which `Dns.Encodes m`
  allows: it decodes back to `m`, keeps every literal label's spelling,
  and meets the sender rules. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncoder

open DnsEncAccept DnsEncWalk

/-- Every entry of the left list of a `Forall₂` is related to one of the right. -/
theorem forall₂_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b
  | _, _, .nil, a, ha => nomatch ha
  | _, _, .cons hab h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hab⟩
    · exact forall₂_left h a ha

/-- For fields that stand for a message, what the encoder answers is `accepts`. -/
theorem emitter_mean {msg : dns_message.Message} {bytes : Slice U8} {m : Dns.Message} (sc : dns_message.Scratch)
    (hmax : bytes.length + 65600 ≤ Usize.max) (hm : Mean msg bytes m) :
    ∃ res sc', dns_message.Message.emitter msg bytes sc = ok (res, sc') ∧
      (accepts msg bytes = true → ∃ (c0 c1 c2 c3 : U16) (h : dns_message.Header)
          (p : dns_message.Pieces),
        c0.val = msg.questions.length ∧ c1.val = msg.answers.length ∧
        c2.val = msg.authorities.length ∧ c3.val = msg.additionals.length ∧
        dns_message.Header.new msg.id msg.flags c0 c1 c2 c3 = ok h ∧
        dns_message.Pieces.new h = ok p ∧
        res = .Ok { questions := msg.questions, answers := msg.answers,
                    authorities := msg.authorities, additionals := msg.additionals, bytes,
                    chains := sc'.chains, pieces := p, current := none, «at» := 0#usize }) ∧
      (accepts msg bytes = false → ∃ err, res = .Err err) := by
  have hq' : ∀ q ∈ msg.questions.val, q.name.wire.end.val ≤ bytes.length ∧
      ∃ n t, Dns.decodeName (spec bytes) [] q.name.wire.end.val q.name.wire.start.val =
        .ok (n, q.name.wire.end.val, t) := by
    intro q hmem
    obtain ⟨x, hl, ⟨t, hd⟩, -⟩ := forall₂_left hm.2.1 q hmem
    exact ⟨hl, x.qname, t, hd⟩
  have hrr : ∀ (r : dns_message.Record) (x : Dns.RR), RMean bytes r x →
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ n t, Dns.decodeName (spec bytes) [] r.name.wire.end.val r.name.wire.start.val =
        .ok (n, r.name.wire.end.val, t)) ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      ∃ rd t, Dns.decodeRData (spec bytes) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (rd, t) ∧
        Dns.slice (spec bytes) r.data.start.val (r.data.end.val - r.data.start.val) =
          Dns.flatRData rd := by
    intro r x hx
    obtain ⟨hl, ⟨t, hd⟩, -, -, -, hse, he, ⟨t', hr⟩, hf⟩ := hx
    exact ⟨hl, ⟨x.name, t, hd⟩, hse, he, x.rdata, t', hr, hf⟩
  have hr' : ∀ (sec : Nat) (rs : Slice dns_message.Record),
      (sec = 1 ∧ rs = msg.answers ∨ sec = 2 ∧ rs = msg.authorities ∨
        sec = 3 ∧ rs = msg.additionals) → ∀ r ∈ rs.val,
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ n t, Dns.decodeName (spec bytes) [] r.name.wire.end.val r.name.wire.start.val =
        .ok (n, r.name.wire.end.val, t) ∧ (r.kind.val = 41 → sec = 3 → n = [])) ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (r.kind.val = 41 → sec = 3 → ∃ os,
        Dns.decodeOptions (spec bytes) r.data.end.val r.data.start.val = .ok os) ∧
      (r.kind.val ≠ 41 → ∃ rd t, Dns.decodeRData (spec bytes) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (rd, t) ∧
        Dns.slice (spec bytes) r.data.start.val (r.data.end.val - r.data.start.val) =
          Dns.flatRData rd) := by
    intro sec rs hsec r hmem
    rcases hsec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨x, hx⟩ := forall₂_left hm.2.2.1 r hmem
      obtain ⟨hl, ⟨n, t, hd⟩, hse, he, hrd⟩ := hrr r x hx
      exact ⟨hl, ⟨n, t, hd, fun _ h => absurd h (by decide)⟩, hse, he,
        fun _ h => absurd h (by decide), fun _ => hrd⟩
    · obtain ⟨x, hx⟩ := forall₂_left hm.2.2.2.1 r hmem
      obtain ⟨hl, ⟨n, t, hd⟩, hse, he, hrd⟩ := hrr r x hx
      exact ⟨hl, ⟨n, t, hd, fun _ h => absurd h (by decide)⟩, hse, he,
        fun _ h => absurd h (by decide), fun _ => hrd⟩
    · obtain ⟨a, ha⟩ := forall₂_left hm.2.2.2.2 r hmem
      cases a with
      | rr x =>
        obtain ⟨hk, hx⟩ := ha
        obtain ⟨hl, ⟨n, t, hd⟩, hse, he, hrd⟩ := hrr r x hx
        exact ⟨hl, ⟨n, t, hd, fun h => absurd h hk⟩, hse, he,
          fun h => absurd h hk, fun _ => hrd⟩
      | opt o =>
        obtain ⟨hk, hl, ⟨t, hd⟩, -, -, -, -, -, hse, he, hopts⟩ := ha
        exact ⟨hl, ⟨[], t, hd, fun _ _ => rfl⟩, hse, he, fun _ _ => ⟨o.options, hopts⟩,
          fun h => absurd hk h⟩
  exact emitter_accepts msg bytes sc hmax hq' hr'

theorem emitter_rfc (msg : dns_message.Message) (bytes : Slice U8) (sc : dns_message.Scratch)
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
      | .Ok w => Dns.Wire.MessageFits m ∧ Dns.SenderRules m ∧
        ∀ out : Slice U8, (Dns.Encode.message m).length ≤ out.length →
          out.length + 65600 ≤ Usize.max →
          ∃ (n : Usize) (w' : dns_message.WriteMessage) (out' : Slice U8),
            dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out =
              ok ((n, true), w', out') ∧
            n.val = (Dns.Encode.message m).length ∧
            (List.map (fun b : U8 => UInt8.ofBitVec b.bv) out'.val).take n.val =
              Dns.Encode.message m ∧
            Dns.Encodes m ((List.map (fun b : U8 => UInt8.ofBitVec b.bv) out'.val).take n.val) ∧
            out'.length = out.length
      | .Err _ => ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m) := by
  have hm : Mean msg bytes m := ⟨hh, hq, han, hns, har⟩
  obtain ⟨res, sc', hem, hok, herr⟩ := emitter_mean sc hmax hm
  refine ⟨res, sc', hem, ?_⟩
  have hiff := accepts_iff msg bytes m hmax hm
  cases hacc : accepts msg bytes with
  | true =>
    obtain ⟨c0, c1, c2, c3, h, p, hc0, hc1, hc2, hc3, hh', hp, rfl⟩ := hok hacc
    obtain ⟨hfits, hsend⟩ := hiff.mp hacc
    refine ⟨hfits, hsend, fun out hroom hmo => ?_⟩
    obtain ⟨n, w', out', he, hn, ht, hlen⟩ := write_message msg bytes m hmax hm hacc c0 c1 c2 c3 h p
      ⟨hc0, hc1, hc2, hc3⟩ hh' hp sc'.chains out hroom hmo
    refine ⟨n, w', out', he, hn, ht, ?_, hlen⟩
    have ht' : (List.map (fun b : U8 => UInt8.ofBitVec b.bv) out'.val).take n.val =
        Dns.Encode.message m := ht
    rw [ht']
    exact Dns.Spelling.encodes_message hfits hsend
  | false =>
    obtain ⟨err, rfl⟩ := herr hacc
    intro hms
    have h1 := hiff.mpr hms
    rw [hacc] at h1
    exact absurd h1 (by decide)

end DnsEncoder
