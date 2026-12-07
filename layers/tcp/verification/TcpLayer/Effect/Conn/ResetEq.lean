import FictionetLayerTcp.Groups.conn_Reset_Insts_CoreCmpPartialEqReset_eq

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Reset equality compares the destination, sequence, traffic class, hop
limit, and timestamp presence and values on owed resets. -/
theorem conn.Reset.eq_eq (left right : conn.Reset) :
    conn.Reset.Insts.CoreCmpPartialEqReset.eq left right = (do
      match left, right with
      | .None, .None => ok true
      | .Owed leftEnds leftSeq leftTos leftLimit leftStamped leftTsval leftTsecr,
        .Owed rightEnds rightSeq rightTos rightLimit rightStamped rightTsval rightTsecr =>
        let sameEnds ← conn.Ends.Insts.CoreCmpPartialEqEnds.eq leftEnds rightEnds
        let sameLimit ← conn.opt_u8_eq leftLimit rightLimit
        ok (sameEnds && (leftSeq = rightSeq) && (leftTos = rightTos) &&
          sameLimit && (leftStamped = rightStamped) && (leftTsval = rightTsval) &&
          (leftTsecr = rightTsecr))
      | _, _ => ok false) := by
  unfold conn.Reset.Insts.CoreCmpPartialEqReset.eq
  cases left <;> cases right <;> rfl

end fictionet_layer_tcp
