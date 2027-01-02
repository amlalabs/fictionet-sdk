import CoreProofs.Effect.Sizes.SatMulUsize
import FictionetLayerIp.Groups.memory_first_messages_bytes
import FictionetLayerIp.Groups.memory_messages_bytes
import IpLayer.Effect.Constants
import IpLayer.Inv.Packed
import IpLayer.Top.HeaderSizes
import Library

/-! # How many octets the ICMP messages have, the one place proofs read it

The longest reply (`memory::reply_bytes`) is as long as the longest datagram a reassembly slot
puts back together: the data of the slot and the IPv6 header, 40 octets. A Time Exceeded
(`memory::error_bytes`) is no longer than that and than 1280 octets. `memory::messages_bytes`
and `memory::first_messages_bytes` count all the octets there can be and those there are from
the start. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerQueue (errorLong)

set_option autoImplicit false

namespace IpEffect

/-- `reply_bytes` answers the data and 40 octets, or `usize::MAX` when a `usize` does not hold them. -/
theorem reply_bytes_sat (data : Usize) :
    ∃ place, memory.reply_bytes data = ok place ∧ place.val = min (data.val + 40) Usize.max := by
  have most : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  obtain ⟨least, leastRun, leastVal⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := core.num.Usize.MAX) (y := 40#usize) (by scalar_tac))
  unfold memory.reply_bytes
  rw [IpLayerTop.v6_header_eq, leastRun, Std.bind_ok]
  by_cases over : data > least
  · exact ⟨_, by simp only [over, ↓reduceIte]; rfl, by scalar_tac⟩
  · obtain ⟨place, placeRun, placeVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := data) (y := 40#usize) (by scalar_tac))
    exact ⟨place, by simp only [over, ↓reduceIte, placeRun], by scalar_tac⟩

/-- `reply_bytes` answers the data and 40 octets, if a `usize` holds them. -/
theorem reply_bytes_val (data : Usize) (room : data.val + 40 ≤ Usize.max) :
    ∃ place, memory.reply_bytes data = ok place ∧ place.val = data.val + 40 := by
  obtain ⟨place, run, value⟩ := reply_bytes_sat data
  exact ⟨place, run, value.trans (Nat.min_eq_left room)⟩

/-- `error_bytes` answers the octets of the longest Time Exceeded. -/
theorem error_bytes_val (data : Usize) :
    ∃ octets, memory.error_bytes data = ok octets ∧ octets.val = errorLong (data.val + 40) := by
  obtain ⟨reply, run, value⟩ := reply_bytes_sat data
  unfold memory.error_bytes errorLong
  rw [run, Std.bind_ok, v6_MTU_MIN_eq]
  split <;> exact ⟨_, rfl, by scalar_tac⟩

/-- `messages_bytes` answers the octets of the longest reply for each place but `slots`, and of a Time Exceeded for each of
those, or `usize::MAX` when a `usize` does not hold them. -/
theorem messages_bytes_val (data slots messages : Usize) :
    ∃ octets, memory.messages_bytes data slots messages = ok octets ∧ octets.val =
      min ((messages.val - slots.val) * (data.val + 40) + slots.val * errorLong (data.val + 40)) Usize.max := by
  obtain ⟨reply, replyRun, replyVal⟩ := reply_bytes_sat data
  obtain ⟨error, errorRun, errorVal⟩ := error_bytes_val data
  refine ⟨_, by simp only [memory.messages_bytes, lift, replyRun, errorRun, CoreEffect.sat_mul_usize_eq, Std.bind_ok]; rfl, ?_⟩
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, CoreEffect.satMul_val, CoreEffect.satMul_val, replyVal, errorVal,
    Library.usize_saturating_sub_val]
  rcases Nat.eq_zero_or_pos (messages.val - slots.val) with none_ | some_
  · rw [none_, Nat.zero_mul, Nat.zero_mul]; omega
  rcases le_total (data.val + 40) Usize.max with fits | over
  · rw [Nat.min_eq_left fits]; omega
  · have := Nat.le_mul_of_pos_left (data.val + 40) some_
    have := Nat.le_mul_of_pos_left Usize.max some_
    rw [Nat.min_eq_right over]; omega

/-- `first_messages_bytes` answers the octets of a Time Exceeded for each of the `slots` and of four IPv4 errors, or
`usize::MAX`. -/
theorem first_messages_bytes_val (data slots : Usize) :
    ∃ octets, memory.first_messages_bytes data slots = ok octets ∧
      octets.val = min (slots.val * errorLong (data.val + 40) + 4 * 576) Usize.max := by
  obtain ⟨error, errorRun, errorVal⟩ := error_bytes_val data
  obtain ⟨four, fourRun, fourVal⟩ := Library.ok_of_spec
    (Usize.mul_spec (x := 4#usize) (y := 576#usize) (by scalar_tac))
  have fourVal : four.val = 4 * 576 := fourVal
  refine ⟨_, by simp only [memory.first_messages_bytes, errorRun, CoreEffect.sat_mul_usize_eq, v4_ERROR_MAX_eq, fourRun,
    Std.bind_ok]; rfl, ?_⟩
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, CoreEffect.satMul_val, errorVal, fourVal]
  omega

end IpEffect
