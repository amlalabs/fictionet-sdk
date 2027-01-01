import IpLayer.Top.Ready
import LinkLayer.Top.StationKept
import StackProofs.Effect.Tx.PrepareLowerRetry
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollPublicPollJoinStackDrain
import StackProofs.Top.Glue.PollRankIpKept

/-! # A lower drain that leaves a message IP can send has dropped one

`prepare_lower` offers nothing in three cases: IP owes nothing it can send, the link cannot carry
its first message yet, which puts IP off, or the link will never carry it, which drops it. Only the
last can leave a message to send now, and `ipLeft` falls with it. A message put off is asked for again only at a time
that is still to come. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open fictionet_layer_ip (Ip)
open LinkLayerTop (LinkCalled StationLater retryAt want_of_want_retry want_retry_of_want wake_runs)
open StackEffect.Tx (ipMem askRetry askRetry_ran)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

/-- IP cannot both owe a message that can be sent now and owe none. -/
private theorem owes_and_not {ip : StackDriven.IpState im} {now : U64} (not : Ip.ready (ipMem im) ip now = ok false)
    (owes : Ip.ready (ipMem im) ip now = ok true) : False :=
  Bool.false_ne_true (Library.ok_inj (not.symm.trans owes))

/-- When Link names a time to ask again, it is after the call. -/
private theorem asked_later {s asked : stackOn! lm im} {request : fictionet_interface_packets.Frame U32} {again : U64}
    (ran : askRetry s request = ok (asked, some (.At again))) (caught : LinkAtCall s) :
    (Machines.callNow s.last_now).val < again.val := by
  obtain ⟨link, want, -⟩ | ⟨-, off⟩ := askRetry_ran ran
  · have wants := want_of_want_retry lm.mem want
    obtain ⟨_, wakes⟩ := wake_runs link
    have is := (Library.ok_pair_inj (want.symm.trans (want_retry_of_want lm.mem wants wakes))).1
    unfold retryAt at is
    split at is
    · cases is
      exact (caught.trans (StationLater.want wants).2).trans_lt (‹_ ∧ _›).1
    · cases is
  · cases off

/-- IP's part, when neither layer offers a frame. -/
private theorem prepare_lower_ip_quiet {s mid : stackOn! lm im} (small : s.last_now.val < U64.max) (caught : LinkAtCall s)
    (clock : s.ip.host.now.val ≤ s.last_now.val) (run : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (none, mid))
    (reached : IpReached s.ip s.last_now)
        (owes : Ip.ready (ipMem im) mid.ip mid.last_now = ok true) : ipLeft mid < ipLeft s := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨o, s1⟩, prepares, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  rw [StackEffect.Tx.prepare_ip_eq] at prepares
  obtain ⟨⟨offered, ip1⟩, prepared, prepares⟩ := Library.bind_ok_inv prepares
  simp only [Std.uncurry_apply_pair] at prepares
  cases offered with
  | none =>
    cases Library.ok_inj prepares
    cases Library.ok_inj run
    exact (owes_and_not (IpEffect.prepare_none_not_ready prepared) owes).elim
  | some unit =>
    obtain ⟨⟨sending, l1⟩, headed, prepares⟩ := Library.bind_ok_inv prepares
    simp only [Std.uncurry_apply_pair] at prepares
    obtain ⟨⟨left, res⟩, answered, prepares⟩ := Library.bind_ok_inv prepares
    simp only [Std.uncurry_apply_pair] at prepares
    obtain ⟨synced, sync, prepares⟩ := Library.bind_ok_inv prepares
    obtain ⟨_, ipIs, clockIs⟩ := StackEffect.sync_link_due_frame sync
    cases Library.ok_inj prepares
    cases sending with
    | Now header =>
      obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
      obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
      cases Library.ok_inj answered
      cases Library.ok_inj run
    | Later =>
      obtain ⟨⟨asked, retry⟩, wants, answered⟩ := Library.bind_ok_inv answered
      simp only [Std.uncurry_apply_pair] at answered
      cases Library.ok_inj answered
      have hRetrySome : ∃ r, retry = some r := by
        rcases StackEffect.Tx.askRetry_ran wants with ⟨_, hwant, _⟩ | ⟨_, rfl⟩
        · exact StackDriven.Prepare.link_retry_some { s with link := l1 } unit.requested hwant
        · exact ⟨.OnLowerProgress, rfl⟩
      obtain ⟨r, rfl⟩ := hRetrySome
      obtain ⟨askedIp, askedClock⟩ : left.ip = ip1 ∧ left.last_now = s.last_now := by
        rcases askRetry_ran wants with ⟨_, _, rfl⟩ | ⟨rfl, _⟩ <;> exact ⟨rfl, rfl⟩
      obtain ⟨⟨next, s2⟩, drains, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨clock2, ip2, _⟩ := prepare_link_spec drains
      obtain ⟨s3, waits, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨s4, again⟩, choice, waits⟩ := Library.bind_ok_inv waits
      obtain ⟨ip3, off, waits⟩ := Library.bind_ok_inv waits
      cases Library.ok_inj waits
      cases next with
      | some _ => cases Library.ok_inj run
      | none =>
        cases Library.ok_inj run
        have now2 : s2.last_now = s.last_now := clock2.trans (clockIs.trans askedClock)
        have most : s2.ip.host.now.val ≤ s.last_now.val := by
          rw [ip2, ipIs, askedIp]; exact ip_prepare_clock_le prepared clock le_rfl
        have chosen : s4 = s2 ∧ (again = r ∨ ∃ wake, again = .At wake ∧ s2.last_now.val < wake.val) := by
          simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte] at choice
          cases r with
          | At _ =>
            simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at choice
            cases Library.ok_inj choice
            exact ⟨rfl, .inl rfl⟩
          | OnLowerProgress =>
            simp only [Std.bind_ok, ↓reduceIte] at choice
            obtain ⟨_, _, choice⟩ := Library.bind_ok_inv choice
            obtain ⟨_, picked, choice⟩ := Library.bind_ok_inv choice
            cases Library.ok_inj choice
            split_ifs at picked <;> cases Library.ok_inj picked
            exacts [⟨rfl, .inr ⟨_, rfl, ‹_›⟩⟩, ⟨rfl, .inl rfl⟩, ⟨rfl, .inl rfl⟩]
        obtain ⟨rfl, chosen⟩ := chosen
        have later : ∀ target, again = .At target → max (Machines.callNow s4.last_now).val s4.ip.host.now.val < target.val := by
          rintro target rfl
          have : (Machines.callNow s.last_now).val < target.val ∨ s4.last_now.val < target.val := by
            rcases chosen with rfl | ⟨_, is, after⟩
            · exact .inl (asked_later (s := { s with link := l1, ip := ip1 }) wants (caught.trans (StationLater.header headed).2))
            · cases is; exact .inr after
          simp only [Machines.callNow_val, now2] at this ⊢
          omega
        exact (owes_and_not (IpEffect.deferred_for_not_ready later off) owes).elim
    | Never why =>
      obtain ⟨ipU, dropped, answered⟩ := Library.bind_ok_inv answered
      cases Library.ok_inj answered
      obtain ⟨⟨next, s2⟩, drains, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, ip2, _⟩ := prepare_link_spec drains
      obtain ⟨s3, same, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj same
      cases next with
      | some _ => cases Library.ok_inj run
      | none =>
        cases Library.ok_inj run
        unfold ipLeft
        rw [ip2, ipIs]
        obtain ⟨⟨_, _, _, at_⟩, clock⟩ := reached
        exact at_.unsent_burst clock prepared dropped

/-- IP is not asked only when it owes no message. -/
private theorem not_asked_owes_nothing {s mid : stackOn! lm im} (no : tx.Stack.needs_ip_drain lm.mem im.mem s = ok false)
    (same : IpEffect.OwesNone mid.ip.host ↔ IpEffect.OwesNone s.ip.host) : Ip.ready (ipMem im) mid.ip mid.last_now = ok false := by
  refine IpEffect.not_ready_empty (same.mpr (IpEffect.owes_none_val.mpr ?_))
  rw [StackEffect.Tx.needs_ip_drain_eq] at no
  obtain ⟨_, _, no⟩ := Library.bind_ok_inv no
  have none_ := Library.ok_inj no
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at none_
  have bits := congrArg UScalar.val none_.1.1
  simp only [UScalar.val_or] at bits
  exact Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp bits).1).1

private theorem prepare_lower_quiet {s mid : stackOn! lm im} (small : s.last_now.val < U64.max)
    (clock : s.ip.host.now.val ≤ s.last_now.val) (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (none, mid))
    (reached : IpReached s.ip s.last_now)
        (owes : Ip.ready (ipMem im) mid.ip mid.last_now = ok true) : ipLeft mid < ipLeft s := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨links, _, run⟩ := Library.bind_ok_inv run
  cases links with
  | true =>
    rw [ite_eq_left rfl] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨o, s1⟩, drains, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨clock1, ip1, _⟩ := prepare_link_spec drains
    cases o with
    | some _ => cases Library.ok_inj run
    | none =>
      obtain ⟨asks, asked, run⟩ := Library.bind_ok_inv run
      cases asks with
      | true =>
        rw [ite_eq_left rfl] at run
        have less := prepare_lower_ip_quiet (by rw [clock1]; exact small) (prepare_link_at_call drains).1
          (by rw [clock1, ip1]; exact clock) run (by rw [ip1, clock1]; exact reached) owes
        unfold ipLeft at less ⊢
        rwa [ip1] at less
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at run
        obtain ⟨host, aged, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact (owes_and_not (not_asked_owes_nothing asked (IpEffect.path_mtu_clock_owes_none aged)) owes).elim
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at run
    obtain ⟨link, advanced, run⟩ := Library.bind_ok_inv run
    obtain ⟨asks, asked, run⟩ := Library.bind_ok_inv run
    cases asks with
    | true =>
      rw [ite_eq_left rfl] at run
      exact prepare_lower_ip_quiet (s := { s with link }) small (advance_at_call advanced) clock run reached owes
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at run
      obtain ⟨host, aged, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact (owes_and_not (not_asked_owes_nothing asked (IpEffect.path_mtu_clock_owes_none aged)) owes).elim

/-- **A drain that ends with a message IP can send now has dropped another.** -/
theorem EveryLowerStep.drain_owes_lt {live : stackOn! lm im → D → Prop} {driver : device.Device D} {now : fictionet_core.Time}
    (steps : EveryLowerStep driver now live) {s out : stackOn! lm im} {dev outDev : D} (start : live s dev) {before changed : Bool}
    (drain : LowerDrain driver now s dev before out outDev true changed)
    (owes : Ip.ready (ipMem im) out.ip out.last_now = ok true) : ipLeft out < ipLeft s := by
  generalize ends : true = continues at drain
  induction drain with
  | idle step _ =>
    exact prepare_lower_quiet (steps.small start) (steps.ready start).ipClock (lower_step_nothing_prepared step)
      (steps.reached start) owes
  | retry step => exact (lower_step_not_retry driver now _ _ _ _ step).elim
  | blocked _ => cases ends
  | sent step _ ih =>
    exact (ih (steps.keeps step start) owes ends).trans_le
      (lower_step_sent_rank_lt driver now (steps.called start) (steps.reached start) step).2
  | dropped step _ _ ih => exact (ih (steps.keeps step start) owes ends).trans_le (steps.ip_left start step)

/-- **A drain comes to an end.** It goes on after a frame that Link or IP sent, or after IP gave a message up and has another
to send now, and each leaves less to send (`lowerDrainRank`). -/
theorem EveryLowerStep.drains {live : stackOn! lm im → D → Prop} {driver : device.Device D} {now : fictionet_core.Time}
    (steps : EveryLowerStep driver now live)
    (runs : ∀ {s dev}, live s dev → ∃ went next dev',
      iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, next, dev'))
    (s : stackOn! lm im) (dev : D) (before : Bool) (start : live s dev) :
    ∃ out outDev continues changed, LowerDrain driver now s dev before out outDev continues changed ∧ live out outDev := by
  obtain ⟨went, next, nextDev, step⟩ := runs start
  have there := steps.keeps step start
  cases went with
  | Retry => exact (lower_step_not_retry driver now _ _ _ _ step).elim
  | Full => exact ⟨_, _, _, _, .blocked step, there⟩
  | Sent =>
    have := (lower_step_sent_rank_lt driver now (steps.called start) (steps.reached start) step).1
    obtain ⟨_, _, _, _, rest, done⟩ := steps.drains runs next nextDev true there
    exact ⟨_, _, _, _, .sent step rest, done⟩
  | Nothing =>
    by_cases pressed : Pressed next
    · have : lowerDrainRank next < lowerDrainRank s := Nat.add_lt_add_of_lt_of_le
        (prepare_lower_quiet (steps.small start) (steps.ready start).ipClock (lower_step_nothing_prepared step)
          (steps.reached start) pressed.2)
        (lower_step_keeps_link (link_frames _) step ⟨steps.called start, le_rfl⟩).2
      obtain ⟨_, _, _, _, rest, done⟩ := steps.drains runs next nextDev before there
      exact ⟨_, _, _, _, .dropped step pressed rest, done⟩
    · obtain ⟨_, _, _, at_⟩ := (steps.reached there).1
      exact ⟨_, _, _, _, .idle step (.of_not_pressed (IpEffect.ready_runs at_.inv.owed) pressed), there⟩
termination_by lowerDrainRank s

#print axioms EveryLowerStep.drain_owes_lt
#print axioms EveryLowerStep.drains

end StackGlue.Poll
