import StackProofs.Top.Glue.PollLowerRun
import IpLayer.Top.Join.Retries
import LayerRfc.Form

/-! Recover the joined receipts of a returned lower step. -/

open Aeneas Aeneas.Std Result fictionet_stack
open StackDriven.Prepare (chainPrepare ifaceEmit ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}

/-- A returned lending call identifies the actual buffer and the writeback
closure. A short buffer is passed back untouched, just like a declined loan. -/
inductive TransmitReceipt (driver : device.Device D) (dev : D) (now : fictionet_core.Time) (len : Usize) :
    Option (Slice U8) → (Option (Slice U8) → D) → Prop
  | denied {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len) :
      TransmitReceipt driver dev now len none (fun _ => back raw)
  | granted {buf : Slice U8} {back : Option (Slice U8) → D}
      (transmit : driver.transmit dev now len = ok (some buf, back))
      (enough : len ≤ buf.len) :
      TransmitReceipt driver dev now len (some buf)
        (fun result => back (some (match result with | some bytes => bytes | none => buf)))

theorem transmit_receipt_of_lent {dev : D} {len : Usize} {grant : Option (Slice U8)}
    {done : Option (Slice U8) → D}
    (returned : iface.egress.lent driver dev now len = ok (grant, done)) :
    TransmitReceipt driver dev now len grant done := by
  have lent := returned
  unfold iface.egress.lent at returned
  obtain ⟨⟨raw, back⟩, transmit, returned⟩ := Library.bind_ok_inv returned
  cases raw with
  | none =>
    cases Library.ok_inj returned
    exact .denied transmit (.inl rfl)
  | some buf =>
    by_cases enough : len ≤ buf.len
    · have lens := lent_granted driver dev now len buf back transmit enough
      cases Library.ok_inj (lens.symm.trans lent)
      exact .granted transmit enough
    · have short := lt_of_not_ge enough
      have lens := lent_short driver dev now len buf back transmit short
      cases Library.ok_inj (lens.symm.trans lent)
      exact .denied transmit (.inr ⟨buf, rfl, short⟩)

#print axioms transmit_receipt_of_lent
end StackGlue.Poll
