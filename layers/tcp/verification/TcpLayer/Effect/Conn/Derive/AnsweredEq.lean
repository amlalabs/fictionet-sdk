import FictionetLayerTcp.Groups.conn_Answered_Insts_CoreCmpPartialEqAnswered_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Answered.eq_eq (left right : conn.Answered) :
    conn.Answered.Insts.CoreCmpPartialEqAnswered.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Answered.Insts.CoreCmpPartialEqAnswered.eq
  rfl

end fictionet_layer_tcp
