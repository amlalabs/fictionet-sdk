import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.BareIp.Def
import LinkLayer.Step.Called
import LinkLayer.Step.DisabledV6Eth.ModelProjection
import LinkLayer.Step.Driven.Plan.PullsEnd
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.WantRetry

/-! # After its frames came, no call of a poll raises the notices a link has left

`NoticesLeft now n s`: at most `n` notices are left to hand up at `now`. Every call the stack makes at `now` but the
arrival of a frame keeps it, and a `pull` that hands a notice up leaves one less. It holds of every related link that
calls lead to, on each medium. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerReady LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- At most `n` notices are left to hand up at `now`, and what the count rests on holds. -/
def NoticesLeft (now : U64) (n : Nat) (s : lm.State) : Prop := Counted now n s

namespace NoticesLeft

variable {c : _root_.Link.Calls.Config} {s t : lm.State} {q : _root_.Link.Calls.State} {config : memory.Config} {defers : Prop}

/-- Of an Ethernet link. The count reads only the ND state of the related link. -/
theorem of_ethernet (called : LinkCalled config defers s) (inv : StateInv c t q) (nd : s.nd = t.nd) (now : U64) :
    NoticesLeft now (pullsLeft now s) s :=
  have counted := CacheCounted.of_inv inv
  ⟨counted.carry called.ready.1 (nd ▸ counted.next) (by rw [nd]) (by rw [nd])
    (by rw [nd]; exact counted.ownNonzero), le_rfl⟩

/-- Of an Ethernet link with IPv6 disabled. -/
theorem of_disabled (called : LinkCalled config defers s) (inv : LinkLayerDisabledV6Eth.DisabledV6EthInv c t q)
    (nd : s.nd = t.nd) (now : U64) : NoticesLeft now (pullsLeft now s) s :=
  have shadow := CacheCounted.of_inv inv.shadow
  ⟨shadow.carry called.ready.1 (nd ▸ shadow.next) (by rw [nd]; rfl) (by rw [nd]; rfl)
    (by rw [nd]; exact shadow.ownNonzero), le_rfl⟩

/-- Of a link on bare IP. -/
theorem of_bare {ahead : Prop} (called : LinkCalled config defers s) (inv : LinkLayerBareIp.BareIpInv c t q ahead)
    (nd : s.nd = t.nd) (now : U64) : NoticesLeft now (pullsLeft now s) s where
  left := le_rfl
  cache := {
    ready := called.ready.1
    next := by rw [nd, inv.router_next_zero]; decide
    distinct := fun _ _ _ _ _ a _ here _ held => absurd (inv.cache_empty a (nd ▸ List.mem_of_getElem? here)) held
    failed := fun row member held => absurd (inv.cache_empty row (nd ▸ member)) held
    ownNonzero := fun i hi o ho => (inv.own_assigned i (nd ▸ hi) o (nd ▸ ho)).nonzero
    reachable := nd ▸ inv.s_reachable_pos }

variable {now : U64} {n : Nat} {a b : lm.State} {out out' : Slice U8}

theorem most (old : NoticesLeft now n a) : pullsLeft now a ≤ n := old.left

theorem retrans_pos (old : NoticesLeft now n a) : 0 < a.nd.retrans_ms.val := old.cache.ready.retrans

/-- A pull that hands nothing up finds no notice held, and leaves none. -/
theorem pull_nothing (old : NoticesLeft now n a) (ran : lm.takes.pull a now = ok (.Nothing, b)) :
    a.owed_up_len = 0#usize ∧ b.owed_up_len = 0#usize := by
  rcases pull_nothing_read lm.mem a now ran with ⟨empty, _, rfl⟩ | owed
  · exact ⟨empty, empty⟩
  cases (pull_owed_effect lm.mem _ _ _ _).mp owed with
  | @nothing timed _ passes empty =>
    have K := countKeeper (lm := lm) now n
    have ready := (K.timed (K.start old (advance_eq lm.mem a now)) passes.timers).holds.cache.ready
    have first : a.owed_up_len.val ≤ timed.owed_up_len.val := by
      have timers := passes.timers
      split at timers
      · exact (timers_step_kept timers).notices
      · rw [← Library.ok_inj timers]; exact le_rfl
    have second : timed.owed_up_len.val ≤ b.owed_up_len.val := by
      have arp := passes.arp
      split at arp
      · obtain ⟨_, _, read, trace⟩ := fail_due_arp_read timed (advancedLink a now).now ready.owed_up_start
          ready.owed_up_len
        cases Library.ok_inj (read.symm.trans arp)
        exact (LinkLayerNdCore.arp_scan_keeps_upper_queue trace).1
      · rw [← Library.ok_inj arp]
    refine ⟨UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero ?_), empty⟩
    exact ((first.trans second).trans_eq (by rw [empty]; rfl))

/-- A pull that hands a notice up leaves fewer. -/
theorem pull_up {x} (old : NoticesLeft now n a) (ran : lm.takes.pull a now = ok (.Up x, b)) :
    ∃ fewer < n, NoticesLeft now fewer b :=
  have ⟨cache, fewer⟩ := old.cache.pull_lowers ran
  ⟨_, fewer.trans_le old.left, cache, le_rfl⟩

theorem advance (old : NoticesLeft now n a) (ran : Link.advance lm.mem a now = ok b) : NoticesLeft now n b :=
  ((countKeeper now n).start old ran).holds

theorem pull {answer} (old : NoticesLeft now n a) (ran : lm.takes.pull a now = ok (answer, b)) :
    NoticesLeft now n b := by
  cases answer with
  | Up _ =>
    have ⟨_, fewer, cache, left⟩ := old.pull_up ran
    exact ⟨cache, left.trans fewer.le⟩
  | Taken => exact absurd ran (pull_ne_taken a now b)
  | Nothing =>
    rcases pull_nothing_read lm.mem a now ran with ⟨_, _, rfl⟩ | owed
    · exact old
    · cases (pull_owed_effect lm.mem _ _ _ _).mp owed with
      | nothing passes _ => exact (swept_advanced (countKeeper now n) old passes).holds

theorem prepare {answer} (old : NoticesLeft now n a) (ran : lm.layer.prepare a now = ok (answer, b)) :
    NoticesLeft now n b :=
  prepare_preserves (countKeeper now n) old ran

theorem emit (old : NoticesLeft now n a) (ran : lm.layer.emit a now out = ok (b, out')) : NoticesLeft now n b :=
  emit_preserves (countKeeper now n) old ran

theorem want {request} (old : NoticesLeft now n a) (ran : lm.layer.want a now request = ok b) : NoticesLeft now n b :=
  want_preserves (countKeeper now n) old ran

theorem want_retry {request answer} (old : NoticesLeft now n a)
    (ran : lm.layer.want_retry a now request = ok (answer, b)) :
    NoticesLeft now n b :=
  old.want (want_of_want_retry lm.mem ran)

theorem header {request answer} (old : NoticesLeft now n a) (ran : lm.layer.header a request = ok (answer, b)) :
    NoticesLeft now n b := by
  rw [header_frame lm.mem ran]
  exact old.unread (by frame_same) (by frame_same [advancedLink]) (old.cache.ready.unread rfl)

theorem send_to {request answer} (old : NoticesLeft now n a) (ran : Link.send_to lm.mem a request = ok (answer, b)) :
    NoticesLeft now n b :=
  old.header (header_of_send_to lm.mem _ _ _ _ ran).choose_spec

theorem wrap {request} (old : NoticesLeft now n a) (ran : lm.layer.wrap a now request out = ok (b, out')) :
    NoticesLeft now n b :=
  wrap_preserves (countKeeper now n) old ran

theorem wrap_resolved {request mac} (old : NoticesLeft now n a)
    (ran : Link.wrap_resolved lm.mem a now request mac out = ok (b, out')) : NoticesLeft now n b :=
  wrap_resolved_preserves (countKeeper now n) old ran

end NoticesLeft

end LinkDriven
