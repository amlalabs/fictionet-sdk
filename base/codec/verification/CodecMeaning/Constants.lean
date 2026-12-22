module

public import FictionetCodec.Groups.ascii_WIDE
public import FictionetCodec.Groups.checksum_BLOCK_BYTES
public import FictionetCodec.Groups.checksum_SHORT_BYTES
public import FictionetCodec.Groups.checksum_vector_BATCH_BYTES
import all FictionetCodec.Groups.ascii_WIDE
import all FictionetCodec.Groups.checksum_BLOCK_BYTES
import all FictionetCodec.Groups.checksum_SHORT_BYTES
import all FictionetCodec.Groups.checksum_vector_BATCH_BYTES

@[expose] public section

/-! # The values of the codec's constants

The one place that reads their definitions. -/

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecMeaning

theorem ascii_WIDE_eq : ascii.WIDE = 64#usize := by unfold ascii.WIDE; rfl

theorem checksum_BLOCK_BYTES_eq : checksum.BLOCK_BYTES = 1073741824#usize := by
  unfold checksum.BLOCK_BYTES; rfl

theorem checksum_SHORT_BYTES_eq : checksum.SHORT_BYTES = 128#usize := by
  unfold checksum.SHORT_BYTES; rfl

theorem checksum_vector_BATCH_BYTES_eq : checksum.vector.BATCH_BYTES = 65536#usize := by
  unfold checksum.vector.BATCH_BYTES; rfl

end CodecMeaning
