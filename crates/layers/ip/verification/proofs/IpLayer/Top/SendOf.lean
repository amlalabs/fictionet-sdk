import RfcFormIpReading

/-! # A request to IP, read as the `Send` of `rfc/ip`: the options in front of its unit, and the payload behind them -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSend

/-- A translated `IpSend` with its payload octets, read as `rfc/ip`'s `Send`.
Definitionally equal to `RfcFormIpReading.ipSendOf`. -/
noncomputable abbrev sendOf := RfcFormIpReading.ipSendOf

/-- Without options as a header holds them the whole unit is the payload. -/
theorem sendOf_bare {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {unit : List UInt8} (bare : Whole.optionsLength rq.options.len.val unit = 0) :
    sendOf rq unit = { sendOf rq [] with payload := unit } := by
  simp [sendOf, RfcFormIpReading.ipSendOf, bare, Whole.optionsTaken]

/-- The options and the payload are the unit. -/
theorem sendOf_length (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (unit : List UInt8) : (sendOf rq unit).options.length + (sendOf rq unit).payload.length = unit.length := by
  have : Whole.optionsLength rq.options.len.val unit ≤ unit.length := by
    unfold Whole.optionsLength; split <;> omega
  have taken (six : Bool) (front : List UInt8) : (Whole.optionsTaken six front).length = front.length := by
    unfold Whole.optionsTaken; split <;> simp
  show (Whole.optionsTaken _ (unit.take _)).length + (unit.drop _).length = _
  rw [taken, List.length_take, List.length_drop]
  omega

theorem sendOf_none (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :
    (sendOf rq []).options = [] := by
  have := sendOf_length rq []
  rw [List.length_nil] at this
  exact List.length_eq_zero_iff.mp (by omega)

/-- The request with nothing behind its options. -/
theorem sendOf_front (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (unit : List UInt8) : sendOf rq (unit.take (Whole.optionsLength rq.options.len.val unit)) =
      { sendOf rq unit with payload := [] } := by
  have same : Whole.optionsLength rq.options.len.val (unit.take (Whole.optionsLength rq.options.len.val unit)) =
      Whole.optionsLength rq.options.len.val unit := by
    simp only [Whole.optionsLength]; split <;> simp_all
  simp [sendOf, RfcFormIpReading.ipSendOf, same, List.take_take]

/-- So the request with nothing behind its options is that of no unit when it has none. -/
theorem sendOf_empty {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (bare : rq.options.len = 0#u8) (unit : List UInt8) : { sendOf rq unit with payload := [] } = sendOf rq [] :=
  (sendOf_front rq unit).symm.trans (by simp [Whole.optionsLength, bare])

end IpLayerSend
