import StackProofs.Top.Glue.PollEntryIpConfigureSix
import StackProofs.Top.Driven.Call
import IpLayer.Effect.Apply6
import IpLayer.Lemmas.NativeOwedAnswers

/-! `Ip::apply6` on the stack's own IP host, for any table of configured
addresses, with static routes installed and `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerSend IpLayerSix IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What `Ip::apply6` leaves: the addresses `installedSix` names, the router configured or
else the one the link named, no IPv6 route kept from the last lookup, and of the owed messages
those the IPv6 recheck keeps, read on the host as it is after. Nothing else changes. -/
structure ApplySixPost (before : StackDriven.IpState R MB) (now : U64)
    (frames : List StackBoundary.Frame) (after : StackDriven.IpState R MB) : Prop where
  run : Ip.apply6 (ipMem R MB) before now = ok after
  frame : after = { before with host :=
    { before.host with
      v6 := after.host.v6, v6_len := after.host.v6_len,
      config := { before.host.config with gateway6 := gatewayOf before.host.six },
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX,
      icmp := after.host.icmp,
      six := { before.host.six with
        changes := core.num.U64.wrapping_add before.host.six.changes 1#u64 } } }
  addresses : after.host.v6.val.take after.host.v6_len.val =
    installedSix before.host.six (min 4 before.host.address_limits.2.val)
  room : after.host.v6_len.val ≤ 4
  count : after.host.icmp.count = before.host.icmp.count
  size : after.host.icmp.size = before.host.icmp.size
  start : after.host.icmp.start = before.host.icmp.start
  owes : Owes (ipMem R MB) after.host.icmp (nativeRechecked (ipMem R MB)
    { after.host with icmp := before.host.icmp } .V6
    (core.cmp.impls.OrdU64.max now before.host.now) frames)

theorem ip_apply6_answers (before : StackDriven.IpState R MB) (now : U64)
    (laws : MemLaws (ipMem R MB)) (small : before.host.six.len.val ≤ 8)
    (frames : List StackBoundary.Frame) (owed : Owes (ipMem R MB) before.host.icmp frames)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max) :
    ∃ after, ApplySixPost before now frames after := by
  let mem := ipMem R MB
  obtain ⟨v6a, na, s6a, runA, a1, a2, a3, a3b, a4⟩ := hold6_installs mem laws false
    { before.host with v6_len := 0#usize } before.host.v6.to_slice small rfl (Nat.zero_le _)
  have capA : v6CapOf { before.host with v6_len := 0#usize } before.host.v6.to_slice =
      min 4 before.host.address_limits.2.val := by simp [v6CapOf]
  rw [capA] at a3 a3b a4
  have capB : v6CapOf { before.host with v6 := v6a, v6_len := na } s6a =
      min 4 before.host.address_limits.2.val := by simp [v6CapOf, a2]
  obtain ⟨v6b, nb, s6b, runB, b1, b2, b3, b3b, b4⟩ := hold6_installs mem laws true
    { before.host with v6 := v6a, v6_len := na } s6a small a1 (by rw [capB]; exact a3b)
  rw [capB] at b3 b3b b4
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.zero_add, Nat.sub_zero, List.take_zero,
    List.nil_append] at a3 a4
  have sliceB : s6b = v6b.to_slice := Result.ok_injective b1.symm
  have held : v6b.val.take nb.val = installedSix before.host.six (min 4 before.host.address_limits.2.val) := by
    have read : s6b.val = v6b.val := by rw [sliceB, Array.val_to_slice]
    rw [← read, b4, a4, installedSix, assignedFrom, List.filter_append, List.take_append]
    congr 2
    rw [a3]
    omega
  have fits : nb.val ≤ 4 := b3b.trans (Nat.min_le_left _ _)
  let routed : Host _ _ _ _ _ _ _ _ _ _ _ :=
    { before.host with
      v6 := v6b, v6_len := nb,
      config := { before.host.config with gateway6 := gatewayOf before.host.six },
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  have gateway : (if before.host.six.gateway != 0#u128 then ok before.host.six.gateway
      else ok before.host.six.router : Result U128) = ok (gatewayOf before.host.six) := by
    unfold gatewayOf; split <;> rfl
  by_cases empty : before.host.icmp.len = 0#usize
  · have none : frames = [] := List.eq_nil_of_length_eq_zero (by rw [owed.frames_len, empty]; rfl)
    subst none
    refine ⟨{ before with host := { routed with six := { before.host.six with
      changes := core.num.U64.wrapping_add before.host.six.changes 1#u64 } } },
      { run := ?_, frame := rfl, addresses := held, room := fits, count := rfl, size := rfl,
        start := rfl, owes := owed }⟩
    unfold Ip.apply6
    rw [runA, bind_ok, runB, bind_ok]
    simp only [bind_ok, gateway, empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift]
    rfl
  · obtain ⟨rechecked, recheck, same, count, size, start, owes⟩ := native_revalidate6_answers mem laws
      routed v6b.to_slice before.host.routes6.to_slice rfl
      (by simpa [Array.to_slice, Slice.length, routed] using fits) rfl now frames owed countBound
    have sixSame : rechecked.six = before.host.six := by rw [same]
    refine ⟨{ before with host := { rechecked with six := { rechecked.six with
      changes := core.num.U64.wrapping_add before.host.six.changes 1#u64 } } },
      { run := ?_, frame := ?_, addresses := ?_, room := ?_, count := count, size := size,
        start := start, owes := ?_ }⟩
    · unfold Ip.apply6
      rw [runA, bind_ok, runB, bind_ok]
      have some' : (before.host.icmp.len != 0#usize) = true := by simpa using empty
      simp only [bind_ok, gateway, some', ↓reduceIte, lift]
      rw [recheck, bind_ok, sixSame]
    · generalize rechecked.icmp = ring at same
      subst same
      rfl
    · show rechecked.v6.val.take rechecked.v6_len.val = _
      rw [same]; exact held
    · show rechecked.v6_len.val ≤ 4
      rw [same]; exact fits
    · generalize rechecked.icmp = ring at same owes ⊢
      subst same
      exact owes

#print axioms ip_apply6_answers

end StackGlue.Poll
