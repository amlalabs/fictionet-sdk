import FictionetLayerTcp.Groups.conn_Resend_Insts_CoreCmpPartialEqResend_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Resend.eq_eq (left right : conn.Resend) :
    conn.Resend.Insts.CoreCmpPartialEqResend.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Resend.Insts.CoreCmpPartialEqResend.eq
  rfl

end fictionet_layer_tcp
