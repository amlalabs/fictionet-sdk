import FictionetStack.Groups.first_message_arena
import FictionetStack.Groups.message_arena
import FictionetStack.Groups.reassembly_arena
import IpLayer.Top.ArenaParts
import IpLayer.Top.ArenaSizes
import IpLayer.Top.ReplyBytes

/-! # `reassembly_arena`, `message_arena` and `first_message_arena`: how long the memory for IP packets is

The one place their bodies are opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open IpLayerQueue (errorLong)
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

/-- `message_arena` always answers: for each message but four the data of the longest datagram and an IPv6 header, and a Time
Exceeded for each of those four; or `usize::MAX` when a `usize` does not hold them. -/
theorem message_arena_answers (mtu messages : Usize) :
    ∃ octets, message_arena mtu messages = ok octets ∧ octets.val =
      min ((messages.val - 4) * (packetData mtu.val + 40) + 4 * errorLong (packetData mtu.val + 40)) Usize.max := by
  obtain ⟨data, dataRun, dataVal⟩ := IpLayerTop.reassembly_data_answers mtu
  unfold message_arena
  rw [dataRun, Std.bind_ok, IpLayerTop.reasm_slots_eq, ← dataVal]
  exact IpEffect.messages_bytes_val data 4#usize messages

/-- `first_message_arena` always answers: a Time Exceeded for each of the four, and four IPv4 errors. -/
theorem first_message_arena_answers (mtu : Usize) :
    ∃ octets, first_message_arena mtu = ok octets ∧ octets.val = 4 * errorLong (packetData mtu.val + 40) + 4 * 576 := by
  obtain ⟨data, dataRun, dataVal⟩ := IpLayerTop.reassembly_data_answers mtu
  obtain ⟨octets, run, value⟩ := IpEffect.first_messages_bytes_val data 4#usize
  unfold first_message_arena
  rw [dataRun, Std.bind_ok, IpLayerTop.reasm_slots_eq, ← dataVal]
  have most : errorLong (data.val + 40) ≤ 1280 := Nat.min_le_right _ _
  exact ⟨octets, run, value.trans (Nat.min_eq_left (by scalar_tac))⟩

end StackTop
