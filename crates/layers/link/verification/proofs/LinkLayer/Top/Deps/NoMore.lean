import LinkLayer.Lemmas.NoHangs.PullBurst
import LinkLayer.Step.Driven.Plan.Prepared

/-! # `prepare` leaves no more work

`prepare` moves the clock, runs the timers and the prune, and looks for an ARP request. None of it raises a part of the
measures of the work at one time (`prepare_no_more`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s s' s1 s2 s3 : lm.State}
  {q : _root_.Link.Calls.State} {now : U64}

private theorem settle_no_more (inv : StateInv c s q) (settle : PrepareSettle lm.mem s now s1 s2 s3) : NoMore s s3 := by
  obtain ⟨advance, timers, prune⟩ := settle
  obtain rfl := Library.ok_inj ((advance_eq lm.mem s now).symm.trans advance)
  have start := inv.tick _ (le_advancedNow s.now now)
  refine .trans (t := advancedLink s now) { NoMore.refl s with } (.trans (t := s2) ?_ ?_)
  · cases timers with
    | due _ run => exact timers_no_more start run
    | early => exact .refl _
  · cases prune with
    | empty => exact .refl _
    | owed _ run =>
      obtain ⟨_, valid, clock⟩ : ∃ q2, StateInv c s2 q2 ∧ s2.now = (advancedLink s now).now := by
        cases timers with
        | early => exact ⟨_, start, rfl⟩
        | due _ timed =>
          obtain ⟨_, _, _, went⟩ := LinkLayerNdCore.timers_spec start
          obtain rfl := Library.ok_inj (went.run.symm.trans timed)
          exact ⟨_, went.inv, went.now_eq⟩
      exact prune_owed_no_more valid (clock ▸ run)

private theorem arp_no_more (inv : StateInv c s q) {header} (tail : PrepareArp lm.mem s.now s header s') :
    NoMore s s' ∧ s'.now = s.now := by
  cases tail with
  | quiet => exact ⟨.refl s, rfl⟩
  | request _ run =>
    cases (request_header_effect lm.mem s _ _).mp run with
    | early => exact ⟨.refl s, rfl⟩
    | scanned _ failed scan =>
      obtain ⟨_, _, read, trace⟩ := fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
      obtain rfl := Library.ok_inj (read.symm.trans failed)
      rw [scan.frame]
      exact ⟨{ LinkNoHangs.arp_scan_no_more trace with }, congrArg (·.now) (LinkNoHangs.arp_scan_frame trace)⟩

private theorem ask_no_more (inv : StateInv c s q) {header} (ask : PrepareAsk lm.mem s header s') :
    NoMore s s' ∧ s'.now = s.now := by
  cases ask with
  | nd => exact ⟨.refl s, rfl⟩
  | idle _ tail => exact arp_no_more inv tail
  | due _ _ _ next tail =>
    obtain ⟨_, run, bound, -⟩ := LinkLayerNdCore.next_due_spec s inv.own_len_le
    obtain rfl := Library.ok_inj (run.symm.trans next)
    obtain ⟨less, clock⟩ := arp_no_more (inv.with_due bound) tail
    exact ⟨{ less with }, clock⟩

/-- **`prepare` leaves no more work than there was**, at the clock the call moves the link to. -/
theorem prepare_no_more (inv : StateInv c s q) {offered} (run : lm.layer.prepare s now = ok (offered, s')) :
    NoMore s s' ∧ s'.now = advancedNow s.now now := by
  have settled {s1 s2 s3 : lm.State} (settle : PrepareSettle lm.mem s now s1 s2 s3) :
      NoMore s s3 ∧ s3.now = advancedNow s.now now ∧ ∃ q3, StateInv c s3 q3 := by
    obtain ⟨q3, valid, clock, -⟩ := LinkDriven.settle_almost inv settle
    obtain rfl := Library.ok_inj ((advance_eq lm.mem s now).symm.trans settle.advance)
    exact ⟨settle_no_more inv settle, clock, q3, valid⟩
  have asked {s1 s2 s3 : lm.State} {header} (settle : PrepareSettle lm.mem s now s1 s2 s3)
      (ask : PrepareAsk lm.mem s3 header s') : NoMore s s' ∧ s'.now = advancedNow s.now now := by
    obtain ⟨less, clock, _, valid⟩ := settled settle
    obtain ⟨least, same⟩ := ask_no_more valid ask
    exact ⟨less.trans least, same.trans clock⟩
  cases (prepare_effect lm.mem s now _ _).mp run with
  | asks settle _ ask | owed settle _ ask | rest settle _ ask => exact asked settle ask
  | held settle _ is =>
    obtain ⟨less, clock, -⟩ := settled settle
    cases is <;> exact ⟨{ less with }, clock⟩

end LinkLayerTop
