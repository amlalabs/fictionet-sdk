import CodecWork.Blocks
import FictionetCodecCounted.checksum_Internet_Insts_Fictionet_codecParseBytewise_run

/-! # The work of adding octets to a checksum that has begun

Each octet is read once: at most one step for each, and a number. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_codec.Counted.checksum.total_le

namespace fictionet_codec.Counted

theorem checksum.Internet.take.work (self : checksum.Internet) (bytes : Slice U8) (how : checksum.Run) :
    Bounded (checksum.Internet.take self bytes how) (bytes.length + 110) := by
  unfold checksum.Internet.take
  bound_done_split

end fictionet_codec.Counted

counted_work fictionet_codec.Counted.checksum.Internet.take_long
counted_work fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
