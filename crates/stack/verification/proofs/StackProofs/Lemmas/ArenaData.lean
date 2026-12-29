import FictionetStack.Groups.ip_limits
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Top.ArenaParts
import IpLayer.Top.DataIn
import IpLayer.Top.ReplyBytes

/-! # What the stack's two arenas take

`arena_messages R MB`: the ICMP messages the stack keeps in the `MB` octets, 4 to 16. `arena_data R MB`: what a
reassembly slot of the `R` octets holds, and no more than a message place answers an Echo Request with (RFC 4443
section 4.2). `ip_limits R MB` asks IP for both. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- The messages that `MB` octets have room for, each the reply to what a slot of the `R` octets holds; 4 at least
and 16 at most. -/
def arenaMessages (R MB : Usize) : Nat := max 4 (min (MB.val / (IpEffect.dataIn R.val + 40)) 16)

theorem arenaMessages_bounds (R MB : Usize) : 4 ≤ arenaMessages R MB ∧ arenaMessages R MB ≤ 16 := by
  unfold arenaMessages
  omega

/-- `arena_messages` always answers, and answers `arenaMessages`. -/
theorem arena_messages_val (R MB : Usize) :
    ∃ messages, arena_messages R MB = ok messages ∧ messages.val = arenaMessages R MB := by
  obtain ⟨held, heldRun, heldVal⟩ := IpEffect.data_in_val R
  have few := IpEffect.dataIn_le R.val
  obtain ⟨place, placeRun, placeVal⟩ := IpEffect.reply_bytes_val held (by scalar_tac)
  obtain ⟨places, placesRun, placesVal⟩ := Library.ok_of_spec
    (Usize.div_spec (x := MB) (y := place) (by omega))
  replace placesVal : places.val = MB.val / (IpEffect.dataIn R.val + 40) := by rw [← heldVal, ← placeVal]; exact placesVal
  unfold arena_messages arenaMessages
  rw [heldRun, Std.bind_ok, placeRun, Std.bind_ok, placesRun, Std.bind_ok, IpLayerTop.reasm_slots_eq,
    IpLayerTop.icmp_queue_eq, ← placesVal]
  split
  · exact ⟨_, rfl, by scalar_tac⟩
  · split <;> exact ⟨_, rfl, by scalar_tac⟩

/-- The data octets of a datagram arenas of `R` and `MB` octets take. -/
def arenaData (R MB : Usize) : Nat :=
  min (IpEffect.dataIn R.val) (IpEffect.dataAnswered MB.val (arenaMessages R MB))

theorem arenaData_le (R MB : Usize) : arenaData R MB ≤ 65536 :=
  (Nat.min_le_left _ _).trans (IpEffect.dataIn_le _)

theorem arenaData_whole (R MB : Usize) : arenaData R MB % 8 = 0 := by
  have := IpEffect.dataIn_whole R.val
  have := IpEffect.dataAnswered_whole MB.val (arenaMessages R MB)
  unfold arenaData
  omega

/-- `arena_data` always answers, and answers `arenaData`. -/
theorem arena_data_val (R MB : Usize) : ∃ data, arena_data R MB = ok data ∧ data.val = arenaData R MB := by
  obtain ⟨held, heldRun, heldVal⟩ := IpEffect.data_in_val R
  obtain ⟨messages, messagesRun, messagesVal⟩ := arena_messages_val R MB
  obtain ⟨answered, answeredRun, answeredVal⟩ := IpEffect.data_answered_val MB (places := messages)
    (by have := arenaMessages_bounds R MB; omega)
  unfold arena_data arenaData
  rw [heldRun, Std.bind_ok, messagesRun, Std.bind_ok, answeredRun, Std.bind_ok, ← heldVal, ← messagesVal,
    ← answeredVal]
  by_cases less : held < answered
  · have less' : held.val < answered.val := less
    exact ⟨held, by simp only [less, ↓reduceIte], by omega⟩
  · have less' : ¬ held.val < answered.val := less
    exact ⟨answered, by simp only [less, ↓reduceIte], by omega⟩

/-- The arenas hold four slots and all the messages of that data, if there is any. -/
theorem arenaData_fits {R MB : Usize} (some : arenaData R MB ≠ 0) :
    4 * IpLayerReassemble.slotBytesNat (arenaData R MB) ≤ R.val ∧
      arenaMessages R MB * (arenaData R MB + 40) ≤ MB.val := by
  have place : arenaData R MB + 40 ≤ MB.val / arenaMessages R MB := by
    unfold arenaData IpEffect.dataAnswered at *
    omega
  refine ⟨?_, (Nat.mul_le_mul_left _ place).trans (Nat.mul_div_le ..)⟩
  unfold arenaData IpEffect.dataIn at *
  unfold IpLayerReassemble.slotBytesNat IpLayerReassemble.ceilDiv8
  omega

/-- What the stack asks IP for on arenas of `R` and `MB` octets. -/
structure ArenaLimits (R MB : Usize) (limits : fictionet_layer_ip.memory.Limits) : Prop where
  data : limits.data_max.val = arenaData R MB
  messages : limits.messages.val = arenaMessages R MB
  slots : limits.slots = 4#usize
  addresses4 : limits.addresses4 = 4#usize
  addresses6 : limits.addresses6 = 4#usize
  routes4 : limits.routes4 = 8#usize
  routes6 : limits.routes6 = 8#usize
  paths : limits.path_mtu_entries = (61#usize, 61#usize)

/-- `ip_limits` always answers, and asks for `ArenaLimits`. -/
theorem ip_limits_val (R MB : Usize) : ∃ limits, ip_limits R MB = ok limits ∧ ArenaLimits R MB limits := by
  obtain ⟨data, dataRun, dataVal⟩ := arena_data_val R MB
  obtain ⟨messages, messagesRun, messagesVal⟩ := arena_messages_val R MB
  unfold ip_limits
  rw [dataRun, Std.bind_ok, IpLayerTop.limits_new, Std.bind_ok, messagesRun, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  exact ⟨dataVal, messagesVal, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem arenaLimits_of {R MB : Usize} {limits : fictionet_layer_ip.memory.Limits} (run : ip_limits R MB = ok limits) :
    ArenaLimits R MB limits := by
  obtain ⟨_, made, asked⟩ := ip_limits_val R MB
  exact Library.ok_inj (made.symm.trans run) ▸ asked

end StackDifftest
