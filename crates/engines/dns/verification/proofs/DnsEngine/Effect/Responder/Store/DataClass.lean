import DnsEngine.Effect.Responder.Store.Scan

/-! # `store::data_class`, the one place proofs read it

`data_class` is whether a zone may have the CLASS, and so whether a query
in it is looked up (`DataClass`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- A CLASS of data: 0 and 65535 are reserved, 254 (NONE) and 255 (ANY) are
QCLASSes (RFC 6895 3.2). -/
def DataClass (cls : Nat) : Prop := cls ∉ [0, 254, 255, 65535]

instance (cls : Nat) : Decidable (DataClass cls) := inferInstanceAs (Decidable (cls ∉ _))

theorem DataClass.ne_any {cls : Nat} (data : DataClass cls) : cls ≠ 255 := by
  rintro rfl
  simp [DataClass] at data

/-- The effect of `store::data_class`. -/
theorem data_class_eq (cls : U16) : responder.store.data_class cls = ok (decide (DataClass cls.val)) := by
  simp [responder.store.data_class, DataClass, UScalar.eq_equiv, and_assoc]

end DnsEffect.Responder.Store
