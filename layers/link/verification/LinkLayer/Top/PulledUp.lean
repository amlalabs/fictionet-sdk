import LinkLayer.Effect.Pull
import LinkLayer.Top.TellsNone

/-! # The notice a pull hands up

A pull that hands up a notice runs its timers, takes the first item from the queue to IP, and may queue a report of the
router in the place that is free now, if the queue was full (`pull_owed_up`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {now : U64}

/-- `popped` is `mid` without `item`, the first item of its queue to IP. -/
structure TookNotice (mid : ArrayLink) (item : OwedUp) (popped : ArrayLink) : Prop where
  parts : popped = { mid with owed_up_start := popped.owed_up_start, owed_up_len := popped.owed_up_len }
  told : toldUp mid = item :: toldUp popped
  ready : LinkReady popped

private theorem retried {before popped : ArrayLink} (kept : popped.medium = before.medium)
    (run : retryAfterPop Mem before popped = ok b) : TellsNone popped b := by
  cases media : before.medium with
  | Ip =>
    rw [retryAfterPop_bare Mem media kept] at run
    exact Library.ok_inj run ▸ .refl popped
  | Ethernet =>
    rw [retryAfterPop_ethernet Mem media kept] at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · exact .owe_parameters run
      · exact Library.ok_inj run ▸ .refl popped
    · exact Library.ok_inj run ▸ .refl popped

theorem pull_owed_up {up : fictionet_interface_packets.ToIp (Slice U8)} (run : Link.pull_owed Mem a now = ok (.Up up, b)) :
    ∃ timed mid item popped, Swept Mem a now timed mid ∧ up = queuedNotice item ∧
      (LinkReady mid → TookNotice mid item popped) ∧ TellsNone popped b ∧ b.nd.cache = popped.nd.cache ∧
        b.nd.routers = popped.nd.routers ∧ popped.nd = mid.nd ∧ popped.now = mid.now ∧
          (mid.owed_up_len ≠ mid.upward_notices → b = popped) := by
  cases (pull_owed_effect Mem _ _ _ _).mp run with
  | @up timed mid _ _ item capacity start used passes read found places next count retry =>
    refine ⟨timed, mid, item, _, passes, rfl, fun ready => ?_, retried (by rfl) retry,
      by rw [retryAfterPop_fields Mem (by rfl) retry], by rw [retryAfterPop_fields Mem (by rfl) retry], rfl, rfl,
      fun room => Library.ok_inj (retry.symm.trans (ite_eq_right room))⟩
    obtain rfl := Library.ok_inj ((up_capacity_spec mid).symm.trans places)
    obtain ⟨_, ran, value⟩ := after_spec mid.owed_up_start 32#usize ready.owed_up_start (by clear * -; scalar_tac)
    obtain rfl := Library.ok_inj (next.symm.trans ran)
    refine ⟨rfl, ?_, { ready with owed_up_start := ?_, owed_up_len := ?_ }⟩
    · obtain rfl := Library.ok_inj read
      have first : mid.owed_up.val.getD (mid.owed_up_start.val % 32) default = item := by
        have inside : mid.owed_up_start.val < mid.owed_up.val.length := mid.owed_up.property.symm ▸ ready.owed_up_start
        rw [Nat.mod_eq_of_lt ready.owed_up_start, LinkStationSend.getD_eq _ _ _ inside]
        obtain ⟨_, ran, value⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec mid.owed_up.to_slice mid.owed_up_start
          (by simpa [Slice.length] using inside))
        simp only [Std.Array.val_to_slice] at value
        exact value.symm.trans (Library.ok_inj (ran.symm.trans found))
      unfold toldUp
      rw [← count, ringElems_pop _ _ _ _ (by decide), first]
      dsimp only
      rw [value]
      rfl
    · change start.val < 32
      rw [value]
      exact Nat.mod_lt _ (by decide)
    · have := ready.owed_up_len
      change used.val ≤ 32
      omega

end LinkLayerTop
