import LinkLayer.Top.CacheSteps
import LinkLayer.Top.LookupOwed
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.WaitsOnRecord6

/-! # What waits for a lookup, and which addresses are assigned, do not depend on the receive limit -/

open Aeneas.Std

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {s : lm.State} {limit : Usize}

theorem Waits4.any_limit {address : U32} {t : U64} : Waits4 (limited limit s) address t ↔ Waits4 s address t := by
  rw [limited]; rfl

theorem RowsDue.any_limit : RowsDue (limited limit s) ↔ RowsDue s := by
  rw [limited]; rfl

theorem NoneAssigned6.any_limit : NoneAssigned6 (limited limit s) ↔ NoneAssigned6 s := by
  rw [limited]; rfl

theorem Resolved6.any_limit {address : U128} : Resolved6 (limited limit s) address ↔ Resolved6 s address := by
  rw [limited]; rfl

end LinkLayerTop
