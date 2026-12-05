import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Facts.Wire
import DnsEncoder
import DnsEncAccept

/-! # What the encoder states, by name

`Dns.Wire.MessageFits` and `DnsEncoder.emitter_rfc` state their facts as
conjunctions, and the emitter's answer as a `match` on the writer it returns.
Here: `MsgFitsFields` (an iff with `Dns.Wire.MessageFits`), `EmitWrites` (what
`emit` wrote), and `Emitted` (the emitter's answer, its two cases named),
with `emitted_of` reading `emitter_rfc`'s answer into it. The resolver's query
writer and the responder's error writer read the encoder through these. -/

open Aeneas Aeneas.Std Result

namespace DnsEncoderFields

/-- The facts of `Dns.Wire.MessageFits m`, by name. -/
@[mk_iff msgFitsFields_iff]
structure MsgFitsFields (m : Dns.Message) : Prop where
  questions : ∀ q ∈ m.question, q.qname.Valid
  answers : ∀ r ∈ m.answer, Dns.Wire.RRFits r
  authorities : ∀ r ∈ m.authority, Dns.Wire.RRFits r
  additionals : ∀ a ∈ m.additional, Dns.Wire.AddFits a
  opt_count : Dns.optCount m.additional ≤ 1
  counts : Dns.CountsFit m

theorem messageFits_iff {m : Dns.Message} : Dns.Wire.MessageFits m ↔ MsgFitsFields m :=
  (msgFitsFields_iff m).symm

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
  | refused {e : fictionet_proto_dns.dns_message.Error} (no : ¬ (Dns.Wire.MessageFits m ∧ Dns.SenderRules m)) : Emitted m (.Err e)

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

/-- The facts of `DnsEncAccept.Mean msg bytes m` (what the message view `msg`
over `bytes` stands for), by name. -/
@[mk_iff meanFields_iff]
structure MeanFields (msg : fictionet_proto_dns.dns_message.Message) (bytes : Slice Std.U8)
    (m : Dns.Message) : Prop where
  header : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val)
  questions : List.Forall₂ (DnsEncAccept.QMean bytes) msg.questions.val m.question
  answers : List.Forall₂ (DnsEncAccept.RMean bytes) msg.answers.val m.answer
  authorities : List.Forall₂ (DnsEncAccept.RMean bytes) msg.authorities.val m.authority
  additionals : List.Forall₂ (DnsEncAccept.AMean bytes) msg.additionals.val m.additional

theorem mean_iff {msg : fictionet_proto_dns.dns_message.Message} {bytes : Slice Std.U8}
    {m : Dns.Message} : DnsEncAccept.Mean msg bytes m ↔ MeanFields msg bytes m :=
  (meanFields_iff msg bytes m).symm

end DnsEncoderFields
