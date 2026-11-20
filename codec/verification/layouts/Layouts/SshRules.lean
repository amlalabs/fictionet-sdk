module

public import CodecMeaning.Command
public import FictionetProtoSsh

@[expose] public section

/-! # The SSH terminal mode

`layout_record` proves from each struct's field list in `layout!` (`protocols/ssh/src/ssh/connection.rs`)
what its parser, `Layout::read` and emitter do: `<name>_reads`, `<name>_read_sound`
and `<name>_emits`, against `<name>Reads`, the record theorem's verdict for the
field list. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_ssh CodecInputProofs Wire

namespace Layouts.Ssh.TerminalMode

layout_record terminal_mode : ssh_connection.TerminalMode else ssh.Error (ssh.Error.Shape) {
  «opcode»: u8 where { 1 ≤ «opcode».val ∧ «opcode».val ≤ 159, else .Name },
  «value»: u32 be,
}

end Layouts.Ssh.TerminalMode
