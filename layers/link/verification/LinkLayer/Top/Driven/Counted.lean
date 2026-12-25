import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.BareIp.Def
import LinkLayer.Step.DisabledV6Eth.ModelProjection
import LinkLayer.Step.Driven.Plan.PullsEnd
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.WantRetry

/-! # After its frames came, no call of a poll raises the notices a link has left

`Counted now n s`: at most `n` notices are left to hand up at `now`. Every call the stack makes at `now` but the
arrival of a frame keeps it, and a `pull` that hands a notice up leaves one less. What the count needs holds of every
related link, on each medium. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerReady LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace LinkDriven

variable {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}

/-- Of an Ethernet link with IPv6 disabled. -/
theorem CacheCounted.of_disabled (inv : LinkLayerDisabledV6Eth.DisabledV6EthInv c s q) : CacheCounted s :=
  have shadow := CacheCounted.of_inv inv.shadow
  shadow.carry (shadow.ready.unread rfl) shadow.next rfl rfl rfl

/-- Of a link on bare IP. -/
theorem CacheCounted.of_bare {ahead : Prop} (ready : LinkReady s) (inv : LinkLayerBareIp.BareIpInv c s q ahead) :
    CacheCounted s where
  ready := ready
  next := by rw [inv.router_next_zero]; decide
  distinct _ _ _ _ _ a _ here _ held := absurd (inv.cache_empty a (List.mem_of_getElem? here)) held
  failed row member held := absurd (inv.cache_empty row member) held
  retrans := inv.s_retrans_pos
  reachable := inv.s_reachable_pos

theorem CacheCounted.counted (counted : CacheCounted s) (now : U64) : Counted now (pullsLeft now s) s := ⟨counted, le_rfl⟩

/-- A pull that hands nothing up finds no notice held, and leaves none. -/
theorem CacheCounted.pull_nothing {now : U64} {s' : ArrayLink} (counted : CacheCounted s)
    (ran : linkTakes.pull s now = ok (.Nothing, s')) :
    s.owed_up_len = 0#usize ∧ s'.owed_up_len = 0#usize := by
  rcases pull_nothing_read Mem s now ran with ⟨empty, _, rfl⟩ | owed
  · exact ⟨empty, empty⟩
  cases (pull_owed_effect Mem _ _ _ _).mp owed with
  | @nothing timed _ passes empty =>
    have K := countKeeper now (pullsLeft now s)
    have ready := (K.timed (K.start (counted.counted now) (advance_eq Mem s now)) passes.timers).holds.cache.ready
    have first : s.owed_up_len.val ≤ timed.owed_up_len.val := by
      have timers := passes.timers
      split at timers
      · exact (timers_step_kept timers).notices
      · rw [← Library.ok_inj timers]; exact le_rfl
    have second : timed.owed_up_len.val ≤ s'.owed_up_len.val := by
      have arp := passes.arp
      split at arp
      · obtain ⟨_, _, read, trace⟩ := fail_due_arp_read timed (advancedLink s now).now ready.owed_up_start ready.owed_up_len
        cases Library.ok_inj (read.symm.trans arp)
        exact (LinkLayerNdCore.arp_scan_keeps_upper_queue trace).1
      · rw [← Library.ok_inj arp]
    refine ⟨UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero ?_), empty⟩
    exact ((first.trans second).trans_eq (by rw [empty]; rfl))

/-- The count reads only the ND state of a link whose lengths are in range. -/
theorem CacheCounted.same_nd {other : ArrayLink} (counted : CacheCounted s) (ready : LinkReady other)
    (nd : other.nd = s.nd) : CacheCounted other :=
  counted.carry ready (nd ▸ counted.next) (by rw [nd]) (by rw [nd]) (by rw [nd])

namespace Counted

variable {now : U64} {n : Nat} {a b : ArrayLink} {out out' : Slice U8}

theorem advance (old : Counted now n a) (ran : Link.advance Mem a now = ok b) : Counted now n b :=
  ((countKeeper now n).start old ran).holds

theorem pull {answer} (old : Counted now n a) (ran : linkTakes.pull a now = ok (answer, b)) : Counted now n b := by
  cases answer with
  | Up _ =>
    have ⟨cache, lower⟩ := old.cache.pull_lowers ran
    exact ⟨cache, lower.le.trans old.left⟩
  | Taken => exact absurd ran (pull_ne_taken a now b)
  | Nothing =>
    rcases pull_nothing_read Mem a now ran with ⟨_, _, rfl⟩ | owed
    · exact old
    · cases (pull_owed_effect Mem _ _ _ _).mp owed with
      | nothing passes _ => exact (swept_advanced (countKeeper now n) old passes).holds

theorem prepare {answer} (old : Counted now n a) (ran : linkLayer.prepare a now = ok (answer, b)) : Counted now n b :=
  prepare_preserves (countKeeper now n) old ran

theorem emit (old : Counted now n a) (ran : linkLayer.emit a now out = ok (b, out')) : Counted now n b :=
  emit_preserves (countKeeper now n) old ran

theorem want {request} (old : Counted now n a) (ran : linkLayer.want a now request = ok b) : Counted now n b :=
  want_preserves (countKeeper now n) old ran

theorem want_retry {request answer} (old : Counted now n a) (ran : linkLayer.want_retry a now request = ok (answer, b)) :
    Counted now n b :=
  old.want (want_of_want_retry Mem ran)

theorem header {request answer} (old : Counted now n a) (ran : linkLayer.header a request = ok (answer, b)) :
    Counted now n b := by
  rw [header_frame Mem ran]
  exact old.unread (by frame_same) (by frame_same [advancedLink]) (old.cache.ready.unread rfl)

theorem send_to {request answer} (old : Counted now n a) (ran : Link.send_to Mem a request = ok (answer, b)) :
    Counted now n b :=
  old.header (header_of_send_to Mem _ _ _ _ ran).choose_spec

theorem wrap {request} (old : Counted now n a) (ran : linkLayer.wrap a now request out = ok (b, out')) : Counted now n b :=
  wrap_preserves (countKeeper now n) old ran

theorem wrap_resolved {request mac} (old : Counted now n a)
    (ran : Link.wrap_resolved Mem a now request mac out = ok (b, out')) : Counted now n b :=
  wrap_resolved_preserves (countKeeper now n) old ran

end Counted

end LinkDriven
