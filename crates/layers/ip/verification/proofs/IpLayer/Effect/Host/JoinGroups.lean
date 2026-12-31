import FictionetLayerIp
import Library

/-! `Host.join_group4` and `Host.join_group6` refuse a group for which there is no place for a report, and
`Host.join_group6` every group on a link under the IPv6 minimum MTU. Else they change the table of the groups, and
nothing else. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem reported : reports.REPORTED = ok 16#usize := by
  obtain ⟨n, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 8#usize) (by scalar_tac))
  rw [reports.REPORTED, multicast.GROUPS, run, UScalar.eq_of_val_eq (show n.val = (16#usize : Usize).val from value)]

/-- A join when the host is in the group (`held`), or the groups joined and `left` groups left have places for one more. -/
def placed {α : Type} (held : Bool) (joined : Usize) (left : Result Usize) (refused join : Result α) : Result α := do
  if held then join
  else
    let left ← left
    let taken ← joined + left
    if taken >= 16#usize then refused else join

theorem placed_eq {α : Type} {held : Bool} {joined n : Usize} {left : Result Usize} {refused join : Result α} (counted : left = ok n)
    (few : joined.val + n.val ≤ Usize.max) :
    placed held joined left refused join = if held = false ∧ 16 ≤ joined.val + n.val then refused else join := by
  obtain ⟨taken, sum, value⟩ := Library.ok_of_spec (Usize.add_spec few)
  unfold placed
  cases held <;> simp [counted, sum, ← value]

theorem placed_cases {α : Type} {held : Bool} {joined : Usize} {left : Result Usize} {refused join : Result α} {out : α}
    (run : placed held joined left refused join = ok out) : refused = ok out ∨ join = ok out := by
  unfold placed at run
  split at run
  · exact .inr run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact .inl run
    · exact .inr run

theorem join_group4_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U32) :
    Host.join_group4 mem host group = (do
      let held ← multicast.has_group4 host.groups4.to_slice host.groups4_len group
      placed held host.groups4_len (reports.GroupReports.left4 host.reports group) (ok (false, host)) (do
        let (joined, table, len) ← multicast.join_group4 host.groups4.to_slice host.groups4_len group
        ok (joined, { host with groups4_len := len, groups4 := Array.from_slice host.groups4 table }))) := by
  unfold Host.join_group4 Host.has_group4 placed
  simp only [lift, Array.to_slice_mut, bind_ok, reported]
  rfl

theorem join_group6_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U128) :
    Host.join_group6 mem host group = (do
      if host.config.mtu < v6.MTU_MIN then ok (false, host)
      else
        let held ← multicast.has_group6 host.groups6.to_slice host.groups6_len group
        placed held host.groups6_len (reports.GroupReports.left6 host.reports group) (ok (false, host)) (do
          let (joined, table, len) ← multicast.join_group6 host.groups6.to_slice host.groups6_len group
          ok (joined, { host with groups6_len := len, groups6 := Array.from_slice host.groups6 table }))) := by
  unfold Host.join_group6 Host.has_group6 placed
  simp only [lift, Array.to_slice_mut, bind_ok, reported]
  rfl

/-- Only the table of IPv4 groups changes. -/
theorem join_group4_frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {group : U32} {joined : Bool}
    (run : Host.join_group4 mem host group = ok (joined, after)) :
    ∃ groups len, after = { host with groups4_len := len, groups4 := groups } := by
  rw [join_group4_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases placed_cases run with run | run
  · obtain rfl := (Library.ok_pair_inj run).2; exact ⟨host.groups4, host.groups4_len, rfl⟩
  · obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := (Library.ok_pair_inj run).2; exact ⟨_, _, rfl⟩

/-- Only the table of IPv6 groups changes. -/
theorem join_group6_frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {group : U128} {joined : Bool}
    (run : Host.join_group6 mem host group = ok (joined, after)) :
    ∃ groups len, after = { host with groups6_len := len, groups6 := groups } := by
  rw [join_group6_eq] at run
  split at run
  · obtain rfl := (Library.ok_pair_inj run).2; exact ⟨host.groups6, host.groups6_len, rfl⟩
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases placed_cases run with run | run
  · obtain rfl := (Library.ok_pair_inj run).2; exact ⟨host.groups6, host.groups6_len, rfl⟩
  · obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := (Library.ok_pair_inj run).2; exact ⟨_, _, rfl⟩

end IpEffect
