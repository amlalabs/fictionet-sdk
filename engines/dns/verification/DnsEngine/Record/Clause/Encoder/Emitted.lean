import DnsEncoder

/-! # The encoder's answer (`DnsEncoder.emitter_rfc`), by name

`DnsEncoder.emitter_rfc` states the emitter's answer as a `match` on the
writer it returns, and what the writer writes as a conjunction. `EmitWrites`
names what `emit` wrote; `Emitted` names the two answers, a writer or a
refusal; `emitted_of` reads `emitter_rfc`'s answer into `Emitted`. The
resolver's query writer and the responder's error writer read the encoder
through these. -/

open Aeneas Aeneas.Std Result

namespace DnsEncoderFields

/-- What `emit` wrote of the message `m` into `out`: `n` octets, its encoding,
which `Dns.Encodes` allows, in a buffer of the same length. -/
@[mk_iff emitWrites_iff]
structure EmitWrites (m : Dns.Message) (w : fictionet_proto_dns.dns_message.WriteMessage)
    (out : Slice Std.U8) (n : Std.Usize) (w' : fictionet_proto_dns.dns_message.WriteMessage)
    (out' : Slice Std.U8) : Prop where
  run : fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out =
    ok ((n, true), w', out')
  len : n.val = (Dns.Encode.message m).length
  take : (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) out'.val).take n.val = Dns.Encode.message m
  encodes : Dns.Encodes m ((List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) out'.val).take n.val)
  same_len : out'.length = out.length

/-- What the encoder answered for the message `m` (`DnsEncoder.emitter_rfc`):
a writer, for a message within the limits that keeps the sender rules, that
writes its encoding into any buffer that holds it; or a refusal otherwise. -/
inductive Emitted (m : Dns.Message) :
    core.result.Result fictionet_proto_dns.dns_message.WriteMessage fictionet_proto_dns.dns_message.Error →
      Prop
  | wrote {w : fictionet_proto_dns.dns_message.WriteMessage}
      (fits : Dns.Wire.MessageFits m) (rules : Dns.SenderRules m)
      (writes : ∀ out : Slice Std.U8, (Dns.Encode.message m).length ≤ out.length →
        out.length + 65600 ≤ Usize.max → ∃ n w' out', EmitWrites m w out n w' out') :
      Emitted m (.Ok w)
  | refused {e : fictionet_proto_dns.dns_message.Error}
      (no : ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m)) : Emitted m (.Err e)

/-- `DnsEncoder.emitter_rfc`'s answer, named. -/
theorem emitted_of {m : Dns.Message}
    {res : core.result.Result fictionet_proto_dns.dns_message.WriteMessage
      fictionet_proto_dns.dns_message.Error}
    (h : match res with
      | .Ok w => Dns.Wire.MessageFits m ∧ Dns.SenderRules m ∧
        ∀ out : Slice Std.U8, (Dns.Encode.message m).length ≤ out.length →
          out.length + 65600 ≤ Usize.max →
          ∃ (n : Std.Usize) (w' : fictionet_proto_dns.dns_message.WriteMessage) (out' : Slice Std.U8),
            fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out =
              ok ((n, true), w', out') ∧
            n.val = (Dns.Encode.message m).length ∧
            (List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) out'.val).take n.val = Dns.Encode.message m ∧
            Dns.Encodes m ((List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) out'.val).take n.val) ∧
            out'.length = out.length
      | .Err _ => ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m)) :
    Emitted m res := by
  cases res with
  | Ok w =>
    obtain ⟨fits, rules, writes⟩ := h
    exact .wrote fits rules fun out h1 h2 => (writes out h1 h2).imp fun n =>
      Exists.imp fun w' => Exists.imp fun out' hw => (emitWrites_iff ..).mpr hw
  | Err e => exact .refused h

end DnsEncoderFields
