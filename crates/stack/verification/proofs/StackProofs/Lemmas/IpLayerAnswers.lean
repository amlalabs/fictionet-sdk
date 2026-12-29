import FictionetStack.Groups.arena_mtu
import FictionetStack.Groups.iface_held_mtu
import IpLayer.Top.ArenaParts
import IpLayer.Top.LimitsSuit
import StackProofs.Lemmas.IpLayerNew

/-! # When `ip_layer` makes the IP layer, and the MTU its arenas take

The stack cuts its two arenas, `R` octets of reassembly and `MB` octets of
ICMP messages, in four parts and in 4 to 16. `arena_mtu` is the largest link MTU the
parts take, and `ip_layer` makes the layer exactly where the data they take
suits the MTU. -/

open Aeneas Aeneas.Std Result fictionet_stack
open IpLayerLimitsValid (RoomSuits)

set_option autoImplicit false

namespace StackDifftest

/-- The largest link MTU a stack with these arenas uses: that of the longest IPv4 datagram they take, 65,535 at
most. -/
def arenaMtu (R MB : Usize) : Nat := min (arenaData R MB + 20) 65535

/-- `arena_mtu` always answers, and answers `arenaMtu`. -/
theorem arena_mtu_val (R MB : Usize) : ∃ most, arena_mtu R MB = ok most ∧ most.val = arenaMtu R MB := by
  obtain ⟨data, dataRun, dataVal⟩ := arena_data_val R MB
  have few : data.val ≤ 65536 := dataVal ▸ arenaData_le R MB
  obtain ⟨most, run, value⟩ := ok_of_spec (Usize.add_spec (x := data) (y := 20#usize) (by scalar_tac))
  unfold arena_mtu arenaMtu
  rw [dataRun, Std.bind_ok, IpLayerTop.v4_header_eq, run, Std.bind_ok, IpLayerTop.length_max_eq, ← dataVal]
  split <;> exact ⟨_, rfl, by scalar_tac⟩

/-- `held_mtu` always answers: the MTU given, up to what the arenas take. -/
theorem held_mtu_val (mtu R MB : Usize) :
    ∃ used, iface.held_mtu mtu R MB = ok used ∧ used.val = min mtu.val (arenaMtu R MB) := by
  obtain ⟨most, run, value⟩ := arena_mtu_val R MB
  unfold iface.held_mtu
  rw [run, Std.bind_ok, ← value]
  split
  · next less => exact ⟨mtu, rfl, (Nat.min_eq_left (Nat.le_of_lt less)).symm⟩
  · next more => exact ⟨most, rfl, (Nat.min_eq_right (Nat.le_of_not_lt more)).symm⟩

/-- `ip_layer` always answers, and makes the layer exactly at an MTU of 68 octets or more that the data
room of its arenas suits. -/
theorem ip_layer_answers (R MB mtu : Usize) (ipv4Key : Std.Array U8 32#usize) :
    ∃ made, ip_layer R MB mtu ipv4Key = ok made ∧
      (made.isSome ↔ 68 ≤ mtu.val ∧ RoomSuits (arenaData R MB) mtu.val) := by
  obtain ⟨limits, limitsRun, asked⟩ := ip_limits_val R MB
  have places := arenaMessages_bounds R MB
  obtain ⟨valid, validRun, suits⟩ := IpLayerLimitsValid.limits_valid_iff_suits mtu
    asked.slots (by rw [asked.messages]; omega) (asked.messages ▸ places.2)
    (asked.data ▸ arenaData_whole R MB) (asked.data ▸ arenaData_le R MB)
  rw [asked.data] at suits
  by_cases low : 68 ≤ mtu.val
  swap
  · exact ⟨none, ip_layer_none_below R MB mtu limits limitsRun (by omega) ipv4Key,
      by simp [low]⟩
  cases valid with
  | false =>
    exact ⟨none, ip_layer_none_of_limits_invalid R MB mtu limits limitsRun validRun ipv4Key,
      by simpa [low] using suits⟩
  | true =>
    obtain ⟨ip, _, run, _⟩ := ip_layer_some_of_limits_valid R MB mtu limits limitsRun
      validRun low ipv4Key
    exact ⟨some ip, run, by simpa [low] using suits⟩

end StackDifftest
