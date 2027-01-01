import UdpLayer.Effect.Send
import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.Sendable
import UdpLayer.Top.LengthAllowed
import UdpLayer.Top.Settings

/-! # The IP options of a send

The octets that a send queues are its IP options, padded as an IPv4 header asks (RFC 791 3.1), and its data behind
them. They fit a datagram exactly when `rfc/udp`'s `SendFits` says so. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpEffect
open fictionet_interface_datagrams (Leading Options4)
open fictionet_interface_datagrams_with_ports (SendRequest)

set_option autoImplicit false

namespace UdpLayerSim

variable {req : SendRequest (Slice U8)} {options : Options4} {count : Leading}
  {front : Slice U8}

/-- Options toward an IPv6 address are none. -/
theorem no_options6 {remote : Std.Array U8 16#usize} (toward4 : optionsToward6 req = false)
    (named : req.destination = .V6 remote) : req.options.val = [] := by
  simp only [optionsToward6, named, Bool.not_eq_false', decide_eq_true_eq] at toward4
  exact List.eq_nil_of_length_eq_zero toward4

/-- The options as the layer pads them are those that `rfc/udp` sends. -/
private theorem octs_padded (toward4 : optionsToward6 req = false) :
    octs (DatagramsEffect.padded req.options.val) = Udp.Host.optionOctets (sendOf req) := by
  cases named : req.destination with
  | V4 _ =>
    simp [DatagramsEffect.padded, Udp.Host.optionOctets, Udp.Host.paddedOptionLen, sendOf, named, toAddress,
      Udp.Host.Address.isV4]
  | V6 _ =>
    simp [DatagramsEffect.padded, Udp.Host.optionOctets, Udp.Host.paddedOptionLen, sendOf, named, toAddress,
      Udp.Host.Address.isV4, no_options6 toward4 named]

/-- The octets `front` of the options of a send, and their `count`. -/
structure OptionsFront (req : SendRequest (Slice U8)) (count : Leading) (front : Slice U8) : Prop where
  /-- They are the options that `rfc/udp` sends. -/
  octets : octs front.val = Udp.Host.optionOctets (sendOf req)
  /-- An IPv4 header holds them. -/
  short : req.options.length ≤ 40
  /-- They are `count`. -/
  counted : count.len.val = front.length

theorem options_front (toward4 : optionsToward6 req = false)
    (padded : Options4.padded req.options = ok (some (options, count))) :
    ∃ front, Options4.bytes options = ok front ∧ OptionsFront req count front := by
  obtain ⟨front, ran, value, short, counted⟩ := Library.ok_of_spec (DatagramsEffect.Options4.bytes_of_padded padded)
  exact ⟨front, ran, value ▸ octs_padded toward4, short, counted⟩

/-- `unit` is what a send queues: its options `front` and its data behind them. -/
structure SendUnit (req : SendRequest (Slice U8)) (count : Leading) (front unit : Slice U8) : Prop
    extends OptionsFront req count front where
  whole : unit.val = front.val ++ req.data.val
  /-- They are no longer than the Length fields can say. -/
  allowed : LengthAllowed req.destination (Slice.len unit)

/-- They are as many as `rfc/udp` counts for the send. -/
theorem SendUnit.length {unit : Slice U8} (is : SendUnit req count front unit) :
    unit.length = Udp.Host.paddedOptionLen (sendOf req).destination.isV4 (sendOf req).options.length +
      (sendOf req).data.length := by
  rw [← Udp.Host.length_optionOctets, ← is.octets]
  simp [Slice.length, is.whole, sendOf]

theorem _root_.UdpEffect.SendFitsLayer.unit (takes : SendFitsLayer req options count front) :
    ∃ unit, SendUnit req count front unit := by
  obtain ⟨other, ran, facts⟩ := options_front takes.toward4 takes.padded
  obtain rfl : other = front := Library.ok_inj (ran.symm.trans takes.octets)
  have counted := facts.counted
  have small := takes.fits.small
  have sum := Library.usize_sat_add_val (UScalar.cast .Usize count.len) (Slice.len req.data)
  rw [U8.cast_Usize_val_eq, Slice.len_val, show core.num.Usize.saturating_add _ _ = sendLen req count from rfl] at sum
  have len : (other.val ++ req.data.val).length = (sendLen req count).val := by
    simp only [Slice.length, List.length_append, Udp.maxLength] at counted small sum ⊢
    scalar_tac
  refine ⟨.from _ ((len.trans sum).trans_le (Nat.min_le_left ..)), { facts with whole := Slice.from_val .., allowed := ?_ }⟩
  rw [show Slice.len _ = sendLen req count from UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Slice.from_val, len])]
  exact takes.fits

/-- The options and the data are no longer than the Length fields can say exactly when `rfc/udp`'s `SendFits` holds. -/
theorem sendLen_allowed {c : Cfg} (toward4 : optionsToward6 req = false)
    (padded : Options4.padded req.options = ok (some (options, count))) (ports boots : List Udp.Host.ReceivePort) :
    LengthAllowed req.destination (sendLen req count) ↔
      Udp.Host.SendFits (sendFactsOf c ports boots (sendOf req)) (sendOf req) := by
  obtain ⟨front, -, facts⟩ := options_front toward4 padded
  have counted : (Udp.Host.optionOctets (sendOf req)).length = count.len.val := by
    rw [← facts.octets, octs_length]; exact facts.counted.symm
  have data : (sendOf req).data.length = req.data.length := by simp [sendOf]
  have len : (sendLen req count).val = min Usize.max (count.len.val + req.data.length) := by
    simp [sendLen, Library.usize_sat_add_val]
  by_cases small : count.len.val + req.data.length ≤ Usize.max
  · exact lengthAllowed_iff rfl (by omega) (fun _ => by simpa [sendOf] using facts.short) rfl
      (by simp only [sendOf]; scalar_tac) (by simp only [sendOf]; scalar_tac) rfl
  · have large : Udp.maxLength + 40 < Usize.max := by simp only [Udp.maxLength]; scalar_tac
    have few := facts.short
    have more := facts.counted
    refine iff_of_false (fun allowed => by have := allowed.small; omega) fun sends => ?_
    have := (UdpClause.datagramFits_iff.mp (UdpClause.sendFits_iff.mp sends).datagram).length
    have whole := Udp.Host.length_optionOctets (sendOf req)
    simp only [data, Udp.headerLen] at this
    simp only [Udp.Host.paddedOptionLen, sendOf, octs_length] at whole counted
    split at whole <;> simp only [Slice.length] at few <;> omega

end UdpLayerSim
