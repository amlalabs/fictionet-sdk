import FictionetStack.Groups.arena_mtu
import IpLayer.Top.ArenaParts
import IpLayer.Top.LimitsNew
import StackProofs.Lemmas.IpLayerNew

/-! # When `ip_layer` makes the IP layer, and the MTU its arenas take

The stack cuts its two arenas, `R` octets of reassembly and `MB` octets of
ICMP messages, in four parts each. `arena_mtu` is the largest link MTU the
parts take, and `ip_layer` makes the layer exactly where the parts suit the
MTU. -/

open Aeneas Aeneas.Std Result fictionet_stack
open IpLayerLimitsValid (RoomsSuit)

set_option autoImplicit false

namespace StackDifftest

/-- The largest link MTU a stack with these arenas uses: a reassembled datagram and an ICMP message hold it. -/
def arenaMtu (R MB : Usize) : Nat := min (IpEffect.dataIn R.val + 20) (MB.val / 4)

private theorem message_val (MB : Usize) :
    ∃ message, MB / fictionet_layer_ip.icmp.QUEUE = ok message ∧ message.val = MB.val / 4 := by
  rw [IpLayerTop.icmp_queue_eq]
  exact ok_of_spec (Usize.div_spec (x := MB) (y := 4#usize) (by decide))

/-- `arena_mtu` always answers, and answers `arenaMtu`. -/
theorem arena_mtu_val (R MB : Usize) : ∃ most, arena_mtu R MB = ok most ∧ most.val = arenaMtu R MB := by
  obtain ⟨data, dataRun, dataVal⟩ := IpEffect.data_in_val R
  obtain ⟨message, messageRun, messageVal⟩ := message_val MB
  have few : data.val ≤ 65472 := dataVal ▸ IpEffect.dataIn_le _
  obtain ⟨whole, wholeRun, wholeVal⟩ := ok_of_spec (Usize.add_spec (x := data) (y := 20#usize) (by scalar_tac))
  replace wholeVal : whole.val = data.val + 20 := wholeVal
  unfold arena_mtu arenaMtu
  rw [dataRun, Std.bind_ok, IpLayerTop.v4_header_eq, wholeRun, Std.bind_ok, messageRun, Std.bind_ok, ← dataVal, ← wholeVal,
    ← messageVal]
  by_cases less : whole < message
  · have less' : whole.val < message.val := less
    exact ⟨whole, by simp only [less, ↓reduceIte], by omega⟩
  · have less' : ¬ whole.val < message.val := less
    exact ⟨message, by simp only [less, ↓reduceIte], by omega⟩

/-- `ip_layer` always answers, and makes the layer exactly at an MTU of 68 octets or more that the message
and the data room of its arenas suit. -/
theorem ip_layer_answers (R MB mtu : Usize) (ipv4Key : Std.Array U8 32#usize) :
    ∃ made, ip_layer R MB mtu ipv4Key = ok made ∧
      (made.isSome ↔ 68 ≤ mtu.val ∧ RoomsSuit (MB.val / 4) (IpEffect.dataIn R.val) mtu.val) := by
  obtain ⟨data, dataRun, dataVal⟩ := IpEffect.data_in_val R
  obtain ⟨message, messageRun, messageVal⟩ := message_val MB
  obtain ⟨limits, valid, limitsRun, validRun, suits⟩ := IpLayerLimitsValid.limits_new_valid (message := message)
    (data := data) mtu (dataVal ▸ IpEffect.dataIn_whole _) (dataVal ▸ IpEffect.dataIn_le _)
  rw [messageVal, dataVal] at suits
  by_cases low : 68 ≤ mtu.val
  swap
  · exact ⟨none, ip_layer_none_below R MB mtu message data limits messageRun dataRun limitsRun (by omega) ipv4Key,
      by simp [low]⟩
  cases valid with
  | false =>
    exact ⟨none, ip_layer_none_of_limits_invalid R MB mtu message data limits messageRun dataRun limitsRun validRun ipv4Key,
      by simpa [low] using suits⟩
  | true =>
    obtain ⟨ip, _, run, _⟩ := ip_layer_some_of_limits_valid R MB mtu message data limits messageRun dataRun limitsRun
      validRun low ipv4Key
    exact ⟨some ip, run, by simpa [low] using suits⟩

end StackDifftest
