import FictionetProtocols

open Aeneas

namespace LayoutProofs

open fictionet_protocols

theorem output_is_taken_once (s : udp.Header.CODEC.Parser) :
    udp.Header.CODEC.Parser.Insts.Fictionet_coreSourceResultFedHeaderFlaw.next s =
      Std.Result.ok (s.out, { s with out := none }) := by
  rfl

theorem stops_when_given {I : Type}
    (source : fictionet_core.Source I Std.U8)
    (s : udp.Header.CODEC.Parser) (now : fictionet_core.Time)
    (input : I) (given : s.given = true) :
    udp.Header.CODEC.Parser.Insts.Fictionet_coreSMU8.step source s now input =
      Std.Result.ok (none, s, input) := by
  simp [udp.Header.CODEC.Parser.Insts.Fictionet_coreSMU8.step, given]

#print axioms output_is_taken_once
#print axioms stops_when_given

end LayoutProofs
