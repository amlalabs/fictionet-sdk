import FictionetLayerTcp.Groups.conn_Bound_Insts_CoreCmpPartialEqBound_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of Bound values follows the translated field comparisons. -/
theorem conn.Bound.eq_eq (left right : conn.Bound) :
    conn.Bound.Insts.CoreCmpPartialEqBound.eq left right =
      (do
    let leftTag := read_discriminant left
    let rightTag := read_discriminant right
    if leftTag = rightTag
    then
      match left with
      | conn.Bound.Any => ok true
      | conn.Bound.V4 leftPayload =>
        match right with
        | conn.Bound.Any => ok true
        | conn.Bound.V4 rightPayload =>
          lift (core.cmp.impls.PartialEqU32.eq leftPayload rightPayload)
        | conn.Bound.V6 _ => ok true
      | conn.Bound.V6 leftPayload =>
        match right with
        | conn.Bound.Any => ok true
        | conn.Bound.V4 _ => ok true
        | conn.Bound.V6 rightPayload =>
          lift (core.cmp.impls.PartialEqU128.eq leftPayload rightPayload)
    else ok false) := by
  unfold conn.Bound.Insts.CoreCmpPartialEqBound.eq
  rfl

end fictionet_layer_tcp
