module

public import CodecMeaning.Command
public import FictionetProtoDns

@[expose] public section

/-! # The DNS framing and option records

`layout_record` proves from `layout!`'s field lists
(`protocols/dns/src/dns/framing.rs`, `protocols/dns/src/dns/options.rs`) what the
parser, `Layout::read` and the emitter do. A UDP datagram is the message to the end;
a TCP message is the message after its two-byte length (RFC 1035 4.2.2); an EDNS
option is its code, then its data after a two-byte length (RFC 6891 6.1.2). -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_dns CodecInputProofs Wire

namespace Layouts.Dns.Datagram

layout_record datagram : dns_framing.Datagram {
  message: bytes,
}

#print axioms datagram_reads
#print axioms datagram_read_sound
#print axioms datagram_emits

end Layouts.Dns.Datagram

namespace Layouts.Dns.StreamMessage

layout_record message : dns_framing.StreamMessage {
  message: bytes(u16 be),
}

#print axioms message_reads
#print axioms message_read_sound
#print axioms message_emits

end Layouts.Dns.StreamMessage

namespace Layouts.Dns.EdnsOption

layout_record option : dns_options.EdnsOption {
  code: u16 be,
  data: bytes(u16 be),
}

#print axioms option_reads
#print axioms option_read_sound
#print axioms option_emits

end Layouts.Dns.EdnsOption
