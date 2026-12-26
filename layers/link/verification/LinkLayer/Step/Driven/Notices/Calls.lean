import LinkLayer.Step.Driven.Notices.Arp
import LinkLayer.Step.Driven.Notices.Frames
import LinkLayer.Step.Driven.Notices.Sending6
import LinkLayer.Effect.Entry.Sending

/-! # No call of the sending side raises the notices left

`countKeeper`: at one time, the calls that send leave no more notices to hand up than there were. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReady LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkDriven

/-- What the count needs holds, and at most `n` notices are left at `now`. -/
structure Counted (now : U64) (n : Nat) (s : ArrayLink) : Prop where
  cache : CacheCounted s
  left : pullsLeft now s ≤ n

/-- A change to parts the count does not read, whatever the clock. -/
theorem Counted.unread {now : U64} {n : Nat} {a b : ArrayLink} (old : Counted now n a)
    (kept : LinkRecord.Keeps uncounted a b) (advanced : LinkRecord.Keeps uncounted (advancedLink a now) (advancedLink b now))
    (ready : LinkReady b) : Counted now n b where
  cache := (CountKept.unread kept fun _ => ready).counted old.cache
  left := (noticesDue_unread advanced).trans_le old.left

theorem send_count_kept {a b : ArrayLink} (step : SendStep a b) : CountKept a b := by
  cases step with
  | quiet step =>
    cases step with
    | medium | due => exact .unread (by frame_same) (·.unread)
    | timers run => exact timers_kept run
    | prune run => exact prune_owed_kept run
    | sending6 run => exact sending6_kept run
    | resolve6 run => exact resolve6_kept run
    | writeNd run => exact write_nd_ready_kept run
    | popOwed run => exact pop_owed_kept run
    | dadRefused run => exact dad_refused_kept run
  | resolve4 run => exact resolve4_kept run
  | requestHeader run => exact request_header_kept run
  | writeRequest run => exact write_request_kept run
  | failDueArp clock run => exact fail_due_arp_kept clock run

theorem countKeeper (now : U64) (n : Nat) : SendKeeper now (Counted now n) where
  advance {s} old := ⟨old.cache.carry (old.cache.ready.unread rfl) old.cache.next rfl rfl rfl old.cache.ownNonzero, by
    unfold pullsLeft; rw [advancedLink_at (advancedLink_reaches s now)]; exact old.left⟩
  medium _ old := old.unread (by frame_same) (by frame_same [advancedLink]) (old.cache.ready.unread rfl)
  dfs old run := by
    have frame := destination_for_send_frame run
    exact old.unread (by frame_same [frame]) (by rw [frame]; frame_same [advancedLink]) (destination_for_send_ready old.cache.ready run)
  step {a b} clock old step := by
    have kept := send_count_kept step
    refine ⟨kept.counted old.cache, ?_⟩
    have left := old.left
    unfold pullsLeft at left ⊢
    rw [advancedLink_at clock] at left
    rw [advancedLink_at (by rw [kept.now old.cache]; exact clock)]
    exact (kept.due old.cache).trans left

end LinkDriven
