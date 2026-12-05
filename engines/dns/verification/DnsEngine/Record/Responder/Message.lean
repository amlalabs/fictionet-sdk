import FictionetEngineDns

/-! # The records `emit` hands the encoder

`responder::write::Server::emit` builds the question it echoes and the
message it hands the codec's encoder. Proofs name each by the values of its
fields, so a field Rust adds does not break them. -/

open Aeneas Aeneas.Std fictionet_engine_dns

namespace DnsResponderMessage

/-- `a` is the question `emit` echoes for `reply`: its name is the stage's
first `qname_len` octets, with the reply's QTYPE and QCLASS. -/
structure QuestionAt (reply : responder.write.Reply) (a : fictionet_proto_dns.dns_message.Question) :
    Prop where
  start : a.name.wire.start = 0#usize
  «end» : a.name.wire.«end» = reply.qname_len
  kind : a.kind = reply.qtype
  «class» : a.class = reply.qclass

/-- The message `msg` has the ID, flag word and four sections given. -/
structure MessageAt (id flags : Std.U16) (questions : Slice fictionet_proto_dns.dns_message.Question)
    (answers authorities additionals : Slice fictionet_proto_dns.dns_message.Record)
    (msg : fictionet_proto_dns.dns_message.Message) : Prop where
  id : msg.id = id
  flags : msg.flags = flags
  questions : msg.questions = questions
  answers : msg.answers = answers
  authorities : msg.authorities = authorities
  additionals : msg.additionals = additionals

end DnsResponderMessage
