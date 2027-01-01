import DnsEncoder
import ProtoDnsWork.Emit

/-! # The work to write a message that was checked -/

open Aeneas Aeneas.Std Result Counted DnsEncAccept DnsEncEmit

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

/-- What the spec writes for the message pays for writing it, into any room. -/
theorem dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit.written {msg : dns_message.Message} {bytes : Slice U8} {m : Dns.Message}
    (most : bytes.length + 65600 ≤ Usize.max) (means : Mean msg bytes m) {scratch after : dns_message.Scratch} {writer : dns_message.WriteMessage}
    (run : fictionet_proto_dns.dns_message.Message.emitter msg bytes scratch = ok (.Ok writer, after)) (out : Slice U8) :
    Bounded (dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit writer out) (102 * (Dns.Encode.message m).length + 90) := by
  obtain ⟨_, _, same, yes, no⟩ := DnsEncoder.emitter_mean scratch most means
  simp only [run, ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  cases accepted : accepts msg bytes with
  | false => simpa using no accepted
  | true =>
  obtain ⟨_, _, _, _, header, pieces, q, a, u, d, head, new, ⟨⟩⟩ := yes accepted
  obtain ⟨found, last, advance, stop, whole, encoded⟩ :=
    message_pieces msg bytes m most means accepted _ _ _ _ header pieces ⟨q, a, u, d⟩ head new after.chains
  have begun : pieces.header = some header := (pieces_new_fields header pieces new).2.2.2
  have whole : Whole bytes (.Header header :: found) := .append (ps := [_]) ⟨by simp [PieceOk], by simp [announced]⟩ whole
  have paid := writing_le bytes whole
  have left : waiting pieces ≤ 7 := by grind [waiting]
  refine (emit.work _ out (.Header header :: found) rfl ⟨_, next_header _ _ _ _ _ _ _ _ begun, ?_⟩).mono ?_
  · exact finds_of_adv _ _ _ _ _ _ stop advance rfl
  · rw [encoded] at paid
    dsimp only
    omega

end fictionet_proto_dns.Counted
