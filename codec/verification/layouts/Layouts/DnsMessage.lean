module

public import CodecMeaning.Command
public import FictionetProtoDns

@[expose] public section

/-! # The DNS address records

`layout_record` proves from each struct's field list in `layout!` (`protocols/dns/src/dns/message.rs`)
what its parser, `Layout::read` and emitter do: `<name>_reads`, `<name>_read_sound`
and `<name>_emits`, against `<name>Reads`, the record theorem's verdict for the
field list. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_dns CodecInputProofs Wire

namespace Layouts.Dns.A

layout_record a : dns_message.A {
  «address»: [u8; 4],
}

end Layouts.Dns.A

namespace Layouts.Dns.Aaaa

layout_record aaaa : dns_message.Aaaa {
  «address»: [u8; 16],
}

end Layouts.Dns.Aaaa
