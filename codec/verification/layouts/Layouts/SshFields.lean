module

public import CodecMeaning.Command
public import FictionetProtoSsh

@[expose] public section

/-! # The SSH fixed records

`layout_record` proves from each struct's field list in `layout!` (`protocols/ssh/src/ssh.rs and ssh/connection.rs`)
what its parser, `Layout::read` and emitter do: `<name>_reads`, `<name>_read_sound`
and `<name>_emits`, against `<name>Reads`, the record theorem's verdict for the
field list. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_ssh CodecInputProofs Wire

namespace Layouts.Ssh.Byte

layout_record byte : ssh.Byte {
  «value»: u8,
}

end Layouts.Ssh.Byte

namespace Layouts.Ssh.Unimplemented

layout_record unimplemented : ssh.Unimplemented {
  «sequence»: u32 be,
}

end Layouts.Ssh.Unimplemented

namespace Layouts.Ssh.Dimensions

layout_record dimensions : ssh_connection.Dimensions {
  «columns»: u32 be,
  «rows»: u32 be,
  «pixel_width»: u32 be,
  «pixel_height»: u32 be,
}

end Layouts.Ssh.Dimensions

namespace Layouts.Ssh.OpenHead

layout_record open_head : ssh_connection.OpenHead {
  «sender»: u32 be,
  «window»: u32 be,
  «max_packet»: u32 be,
}

end Layouts.Ssh.OpenHead

namespace Layouts.Ssh.ExitStatus

layout_record exit_status : ssh_connection.ExitStatus {
  «status»: u32 be,
}

end Layouts.Ssh.ExitStatus

namespace Layouts.Ssh.WindowAdjust

layout_record window_adjust : ssh_connection.WindowAdjust {
  «recipient»: u32 be,
  «bytes»: u32 be,
}

end Layouts.Ssh.WindowAdjust

namespace Layouts.Ssh.Channel

layout_record channel : ssh_connection.Channel {
  «recipient»: u32 be,
}

end Layouts.Ssh.Channel

namespace Layouts.Ssh.ForwardingSuccess

layout_record forwarding_success : ssh_connection.ForwardingSuccess {
  «port»: u32 be,
}

end Layouts.Ssh.ForwardingSuccess
