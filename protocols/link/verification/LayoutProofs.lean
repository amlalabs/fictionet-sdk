import FictionetProtoLink

open Aeneas

namespace LayoutProofs

open fictionet_proto_link

theorem output_is_taken_once (s : ethernet.TagControl.CODEC.Parser) :
    ethernet.TagControl.CODEC.Parser.Insts.Fictionet_coreSourceResultFedTagControlFlaw.next s =
      Std.Result.ok (s.out, { s with out := none }) := by
  rfl

theorem stops_when_given {I : Type}
    (source : fictionet_core.Source I Std.U8)
    (s : ethernet.TagControl.CODEC.Parser) (now : fictionet_core.Time)
    (input : I)
    (given : ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseBytewise.full s =
      Std.Result.ok true) :
    ethernet.TagControl.CODEC.Parser.Insts.Fictionet_coreSMU8.step source s now input =
      Std.Result.ok (none, s, input) := by
  simp [ethernet.TagControl.CODEC.Parser.Insts.Fictionet_coreSMU8.step,
    fictionet_codec.parse.pull,
    ethernet.TagControl.CODEC.Parser.Insts.Fictionet_codecParseBytewise, given]
  rw [fictionet_codec.parse.pull_loop]
  simp

#print axioms output_is_taken_once
#print axioms stops_when_given

end LayoutProofs
