import FictionetStack.Groups.message_arena
import FictionetStack.Groups.reassembly_arena
import IpLayer.Top.ArenaSizes
import IpLayer.Top.ReplyBytes

/-! # `reassembly_arena` and `message_arena`: how long the memory for IP packets is

The one place their bodies are opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open IpLayerTop (packetData slotsBytes)

set_option autoImplicit false

namespace StackTop

/-- `reassembly_arena` always answers: the octets of four reassembly slots, or `usize::MAX` when a `usize` does not hold
them. -/
theorem reassembly_arena_answers (mtu : Usize) :
    ∃ octets, reassembly_arena mtu = ok octets ∧ octets.val = min (slotsBytes (packetData mtu.val)) Usize.max := by
  obtain ⟨data, dataRun, dataVal⟩ := IpLayerTop.reassembly_data_answers mtu
  unfold reassembly_arena
  rw [dataRun, Std.bind_ok, ← dataVal]
  exact IpLayerTop.reassembly_bytes_answers data

/-- `message_arena` always answers: for each message the data of the longest datagram and an IPv6 header, or `usize::MAX`
when a `usize` does not hold them. -/
theorem message_arena_answers (mtu messages : Usize) :
    ∃ octets, message_arena mtu messages = ok octets ∧
      octets.val = min (messages.val * (packetData mtu.val + 40)) Usize.max := by
  obtain ⟨data, dataRun, dataVal⟩ := IpLayerTop.reassembly_data_answers mtu
  obtain ⟨place, placeRun, placeVal⟩ := IpEffect.reply_bytes_sat data
  unfold message_arena
  rw [dataRun, Std.bind_ok, placeRun, Std.bind_ok, CoreEffect.sat_mul_usize_eq, ← dataVal]
  refine ⟨_, rfl, ?_⟩
  rw [CoreEffect.satMul_val, placeVal]
  rcases Nat.eq_zero_or_pos messages.val with none_ | some_
  · simp [none_]
  · rcases le_total (data.val + 40) Usize.max with fits | over
    · rw [Nat.min_eq_left fits]
    · rw [Nat.min_eq_right over, Nat.min_eq_right (Nat.le_mul_of_pos_left _ some_),
        Nat.min_eq_right (over.trans (Nat.le_mul_of_pos_left _ some_))]

end StackTop
