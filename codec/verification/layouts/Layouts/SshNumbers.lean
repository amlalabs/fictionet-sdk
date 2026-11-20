module

public import CodecMeaning.Command
public import FictionetProtoSsh

@[expose] public section

/-! # The SSH numbers and boolean

`layout_record` proves from `layout!`'s field lists (`protocols/ssh/src/ssh.rs`) what
the parser, `Layout::read` and the emitter do for RFC 4251 5's `boolean`, `uint32`
and `uint64`: one byte, and four and eight bytes big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_ssh CodecInputProofs Wire

namespace Layouts.Ssh.Boolean

layout_record boolean : ssh.Boolean {
  value: u8,
}

#print axioms boolean_read_sound

end Layouts.Ssh.Boolean

namespace Layouts.Ssh.Uint32

layout_record uint32 : ssh.Uint32 {
  value: u32 be,
}

#print axioms uint32_read_sound

end Layouts.Ssh.Uint32

namespace Layouts.Ssh.Uint64

layout_record uint64 : ssh.Uint64 {
  value: u64 be,
}

#print axioms uint64_read_sound
#print axioms uint64_emits

end Layouts.Ssh.Uint64
