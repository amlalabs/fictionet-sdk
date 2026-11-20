module

public import CodecMeaning.Command
public import FictionetProtoQuic

@[expose] public section

/-! # The QUIC fixed records

`layout_record` proves from each struct's field list in `layout!` (`protocols/quic/src/quic.rs`)
what its parser, `Layout::read` and emitter do: `<name>_reads`, `<name>_read_sound`
and `<name>_emits`, against `<name>Reads`, the record theorem's verdict for the
field list. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_quic CodecInputProofs Wire

namespace Layouts.Quic.PathData

layout_record path_data : quic.PathData {
  «data»: [u8; 8],
}

end Layouts.Quic.PathData

namespace Layouts.Quic.Version

layout_record version : quic.Version {
  «value»: u32 be,
}

end Layouts.Quic.Version
