import FictionetLayerTcp.Groups.conn_Fin_Insts_CoreCmpPartialEqFin_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of Fin values follows the translated field comparisons. -/
theorem conn.Fin.eq_eq (left right : conn.Fin) :
    conn.Fin.Insts.CoreCmpPartialEqFin.eq left right =
      (do
    let leftTag := read_discriminant left
    let rightTag := read_discriminant right
    if leftTag = rightTag
    then
      match left with
      | conn.Fin.None => ok true
      | conn.Fin.Queued => ok true
      | conn.Fin.Sent leftPayload =>
        match right with
        | conn.Fin.None => ok true
        | conn.Fin.Queued => ok true
        | conn.Fin.Sent rightPayload =>
          lift (core.cmp.impls.PartialEqU64.eq leftPayload rightPayload)
    else ok false) := by
  unfold conn.Fin.Insts.CoreCmpPartialEqFin.eq
  rfl

end fictionet_layer_tcp
