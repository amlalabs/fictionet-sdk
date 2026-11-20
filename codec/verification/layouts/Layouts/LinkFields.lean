module

public import CodecMeaning.Command
public import FictionetProtoLink

@[expose] public section

/-! # The Neighbor Discovery option bodies

`layout_record` proves from each struct's field list in `layout!` (`protocols/link/src/ndp/option_fixed.rs`)
what its parser, `Layout::read` and emitter do: `<name>_reads`, `<name>_read_sound`
and `<name>_emits`, against `<name>Reads`, the record theorem's verdict for the
field list. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire

namespace Layouts.Link.LinkBody

layout_record link_body : ndp.option_fixed.LinkBody {
  «address»: [u8; 6],
}

end Layouts.Link.LinkBody

namespace Layouts.Link.PrefixBody

layout_record prefix_body : ndp.option_fixed.PrefixBody {
  «prefix_len»: u8,
  «flags»: u8,
  «valid_lifetime»: u32 be,
  «preferred_lifetime»: u32 be,
  «reserved»: u32 be,
  «prefix»: [u8; 16],
}

end Layouts.Link.PrefixBody

namespace Layouts.Link.MtuBody

layout_record mtu_body : ndp.option_fixed.MtuBody {
  «reserved»: u16 be,
  «mtu»: u32 be,
}

end Layouts.Link.MtuBody

namespace Layouts.Link.RedirectBody

layout_record redirect_body : ndp.option_fixed.RedirectBody {
  «reserved»: u16 be,
  «reserved_more»: u32 be,
}

end Layouts.Link.RedirectBody
