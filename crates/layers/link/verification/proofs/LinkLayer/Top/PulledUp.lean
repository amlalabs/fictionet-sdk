import LinkLayer.Effect.Pull
import LinkLayer.Top.TellsNone

/-! # The notice a pull hands up

A pull that hands up a notice runs its timers, takes the first item from the queue to IP, and may queue a report of the
router in the place that is free now, if the queue was full (`pull_owed_up`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {now : U64}

/-- `popped` is `mid` without `item`, the first item of its queue to IP. -/
structure TookNotice (mid : lm.State) (item : OwedUp) (popped : lm.State) : Prop where
  parts : popped = { mid with owed_up_start := popped.owed_up_start, owed_up_len := popped.owed_up_len }
  told : toldUp mid = item :: toldUp popped
  ready : LinkReady popped

private theorem retried {before popped : lm.State} (kept : popped.medium = before.medium)
    (run : retryAfterPop lm.mem before popped = ok b) : TellsNone popped b := by
  cases media : before.medium with
  | Ip =>
    rw [retryAfterPop_bare lm.mem media kept] at run
    exact Library.ok_inj run ▸ .refl popped
  | Ethernet =>
    rw [retryAfterPop_ethernet lm.mem media kept] at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · exact .owe_parameters run
      · exact Library.ok_inj run ▸ .refl popped
    · exact Library.ok_inj run ▸ .refl popped

theorem pull_owed_up {up : fictionet_interface_packets.ToIp (Slice U8)} (run : Link.pull_owed lm.mem a now = ok (.Up up, b)) :
    ∃ timed mid item popped, Swept lm.mem a now timed mid ∧ up = queuedNotice item ∧
      (LinkReady mid → TookNotice mid item popped) ∧ TellsNone popped b ∧ b.nd.cache = popped.nd.cache ∧
        b.nd.routers = popped.nd.routers ∧ popped.nd = mid.nd ∧ popped.now = mid.now ∧
          (mid.owed_up_len ≠ mid.upward_notices → b = popped) := by
  cases (pull_owed_effect lm.mem _ _ _ _).mp run with
  | @up timed mid _ _ item capacity start used passes read found places next count retry =>
    refine ⟨timed, mid, item, _, passes, rfl, fun ready => ?_, retried (by rfl) retry,
      by rw [retryAfterPop_fields lm.mem (by rfl) retry], by rw [retryAfterPop_fields lm.mem (by rfl) retry], rfl, rfl,
      fun room => Library.ok_inj (retry.symm.trans (ite_eq_right room))⟩
    obtain rfl := Library.ok_inj ((up_capacity_spec mid).symm.trans places)
    obtain ⟨_, ran, value, inside⟩ := up_next_spec mid ready.owed_up_start
    obtain rfl := Library.ok_inj (next.symm.trans ran)
    refine ⟨rfl, ?_, { ready with
      owed_up_start := ?_, owed_up_len := ?_, enough_places := ready.enough_places.same rfl }⟩
    · obtain rfl := Library.ok_inj ((mem_owed_up_ref _).symm.trans read)
      obtain ⟨_, ran, first⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec mid.owed_up.to_slice mid.owed_up_start
        (by simpa [Slice.length, up_slice_val] using ready.owed_up_start))
      obtain rfl := Library.ok_inj (ran.symm.trans found)
      exact up_pop ready.owed_up_start count.symm value (by simpa [up_slice_val] using first)
    · exact inside
    · have := ready.owed_up_len
      change used.val ≤ mid.owed_up.val.length
      omega

end LinkLayerTop
