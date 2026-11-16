import CodecLayouts

open Aeneas

namespace LayoutProofs

theorem output_is_taken_once (s : codec_layouts.Split.CODEC.Parser) :
    codec_layouts.Split.CODEC.Parser.Insts.Fictionet_coreSourceResultFedSplitFlaw.next s =
      Std.Result.ok (s.out, { s with out := none }) := by
  rfl

theorem stops_when_given {I : Type}
    (source : codec_layouts.fictionet_core.Source I Std.U8)
    (s : codec_layouts.Split.CODEC.Parser) (now : codec_layouts.fictionet_core.Time)
    (input : I) (given : s.given = true) :
    codec_layouts.Split.CODEC.Parser.Insts.Fictionet_coreSMU8.step source s now input =
      Std.Result.ok (none, s, input) := by
  simp [codec_layouts.Split.CODEC.Parser.Insts.Fictionet_coreSMU8.step,
    codec_layouts.fictionet_codec.parse.pull,
    codec_layouts.Split.CODEC.Parser.Insts.Fictionet_codecParseBytewise,
    codec_layouts.Split.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full, given]
  rw [codec_layouts.fictionet_codec.parse.pull_loop]
  simp

#print axioms output_is_taken_once
#print axioms stops_when_given
#print axioms codec_layouts.Split.CODEC.Parser.advance_byte

end LayoutProofs


