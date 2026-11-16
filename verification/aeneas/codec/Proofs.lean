import FictionetCodec

open Aeneas

namespace CodecProofs

theorem leb128_reset_preserves_limits (s : fictionet_codec.leb128.Leb128) :
    fictionet_codec.leb128.Leb128.Insts.Fictionet_codecParseParseU64Leb128Error.reset s =
      fictionet_codec.leb128.Leb128.new s.most_bytes s.most := by
  rfl

theorem leb128_output_is_taken_once (s : fictionet_codec.leb128.Leb128) :
    fictionet_codec.leb128.Leb128.Insts.Fictionet_coreSourceResultFedU64Leb128Error.next s =
      Std.Result.ok (s.out, { s with out := none }) := by
  rfl

theorem leb128_stops_when_given {I : Type}
    (source : fictionet_codec.fictionet_core.Source I Std.U8)
    (s : fictionet_codec.leb128.Leb128) (now : fictionet_codec.fictionet_core.Time)
    (input : I) (given : s.given = true) :
    fictionet_codec.leb128.Leb128.Insts.Fictionet_coreSMU8.step source s now input =
      Std.Result.ok (none, s, input) := by
  simp [fictionet_codec.leb128.Leb128.Insts.Fictionet_coreSMU8.step,
    fictionet_codec.parse.pull,
    fictionet_codec.leb128.Leb128.Insts.Fictionet_codecParseBytewise,
    fictionet_codec.leb128.Leb128.Insts.Fictionet_codecParseBytewise.full, given]
  rw [fictionet_codec.parse.pull_loop]
  simp

#print axioms leb128_reset_preserves_limits
#print axioms leb128_output_is_taken_once
#print axioms leb128_stops_when_given
#print axioms fictionet_codec.leb128.Leb128.Insts.Fictionet_coreSMU8.step

end CodecProofs


