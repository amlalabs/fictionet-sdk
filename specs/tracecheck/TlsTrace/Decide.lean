import TlsTraceSnoc

namespace TlsTrace
open Tls

instance (es : List Extension) (kind : UInt16) : Decidable (HasExt es kind) :=
  inferInstanceAs (Decidable (∃ e ∈ es, e.etype = kind))

instance (kind : UInt8) : Decidable (MustEndRecord kind) := by
  unfold MustEndRecord
  infer_instance

instance (x : UInt8) : Decidable (Alert.IsError x) := by
  unfold Alert.IsError Alert.IsClosure
  infer_instance

instance (a : AlertMsg) : Decidable (AlertSendOk a) := by
  unfold AlertSendOk
  infer_instance

instance (initial : Bool) (r : TLSPlaintext) : Decidable (PlainRecordOk initial r) := by
  unfold PlainRecordOk ContentType.Defined
  infer_instance

end TlsTrace
