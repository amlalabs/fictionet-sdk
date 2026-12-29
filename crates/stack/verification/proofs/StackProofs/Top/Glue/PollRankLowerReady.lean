import IpLayer.Top.Ready
import StackProofs.Effect.Tx.PrepareLowerRetry
import StackProofs.Top.Glue.PollRankLower

/-! # A lower drain that leaves a message IP can send has dropped one

`prepare_lower` offers nothing in three cases: IP owes nothing it can send, the link cannot carry
its first message yet, which puts IP off, or the link will never carry it, which drops it. Only the
last can leave a message to send now, and `ipLeft` falls with it. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open LinkLayerTop (LinkCalled)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

/-- IP's part, when neither layer offers a frame. -/
private theorem prepare_lower_ip_quiet {s mid : stackOn! lm im} (run : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (none, mid))
    (reached : IpReached s.ip s.last_now)
        (owes : IpEffect.ipReady mid.ip mid.last_now = true) : ipLeft mid < ipLeft s := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨o, s1⟩, prepares, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  rw [StackEffect.Tx.prepare_ip_eq] at prepares
  obtain ⟨⟨offered, ip1⟩, asked, prepares⟩ := Library.bind_ok_inv prepares
  simp only [Std.uncurry_apply_pair] at prepares
  cases offered with
  | none =>
    cases Library.ok_inj prepares
    cases Library.ok_inj run
    exact absurd owes (by rw [IpEffect.prepare_none_not_ready asked]; exact Bool.false_ne_true)
  | some unit =>
    obtain ⟨⟨sending, l1⟩, _, prepares⟩ := Library.bind_ok_inv prepares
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
      obtain ⟨⟨next, s2⟩, drains, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨s3, waits, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, waits⟩ := Library.bind_ok_inv waits
      obtain ⟨ip3, off, waits⟩ := Library.bind_ok_inv waits
      cases Library.ok_inj waits
      cases next with
      | some _ => cases Library.ok_inj run
      | none =>
        cases Library.ok_inj run
        exact absurd ((IpEffect.deferred_for_not_ready off).symm.trans owes) Bool.false_ne_true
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
        exact at_.unsent_burst clock asked dropped

/-- IP is not asked only when it owes no message. -/
private theorem not_asked_owes_nothing {s mid : stackOn! lm im} (no : tx.Stack.needs_ip_drain lm.mem im.mem s = ok false)
    (icmp : mid.ip.host.icmp = s.ip.host.icmp) : IpEffect.ipReady mid.ip mid.last_now = false := by
  refine IpEffect.ipReady_empty ?_
  rw [StackEffect.Tx.needs_ip_drain_eq] at no
  obtain ⟨_, _, no⟩ := Library.bind_ok_inv no
  have none_ := Library.ok_inj no
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at none_
  have bits := congrArg UScalar.val none_.1.1
  simp only [UScalar.val_or] at bits
  rw [icmp]
  exact (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp bits).1).1

private theorem prepare_lower_quiet {s mid : stackOn! lm im} (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (none, mid))
    (reached : IpReached s.ip s.last_now)
        (owes : IpEffect.ipReady mid.ip mid.last_now = true) : ipLeft mid < ipLeft s := by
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
        have less := prepare_lower_ip_quiet run (by rw [ip1, clock1]; exact reached) owes
        unfold ipLeft at less ⊢
        rwa [ip1] at less
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at run
        obtain ⟨host, clock, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact absurd owes (by rw [not_asked_owes_nothing asked (IpEffect.path_mtu_clock_keeps_icmp clock)]; exact Bool.false_ne_true)
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at run
    obtain ⟨link, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨asks, asked, run⟩ := Library.bind_ok_inv run
    cases asks with
    | true =>
      rw [ite_eq_left rfl] at run
      exact prepare_lower_ip_quiet (s := { s with link }) run reached owes
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at run
      obtain ⟨host, clock, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact absurd owes (by rw [not_asked_owes_nothing asked (IpEffect.path_mtu_clock_keeps_icmp clock)]; exact Bool.false_ne_true)

/-- **A drain that ends with a message IP can send now has dropped another.** `live` holds of every state between two
steps. -/
theorem lower_drain_owes_burst_lt {live : stackOn! lm im → D → Prop} {driver : device.Device D} {now : time.Instant}
    {s out : stackOn! lm im} {dev outDev : D}
    {before changed : Bool} (ready : ∀ s dev, live s dev → LinkCalled .DEFAULT False s.link ∧ IpReached s.ip s.last_now)
    (keeps : ∀ {s dev went next nextDev},
        iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, next, nextDev) →
      live s dev → live next nextDev) (start : live s dev)
    (drain : LowerDrain driver now s dev before out outDev true changed) (owes : IpEffect.ipReady out.ip out.last_now = true) :
    ipLeft out < ipLeft s := by
  generalize ends : true = continues at drain
  induction drain with
  | idle step =>
    unfold iface.egress.InterfaceOf.lower_step at step
    obtain ⟨⟨plan, mid⟩, prepares, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | none => cases Library.ok_inj step; exact prepare_lower_quiet prepares (ready _ _ start).2 owes
    | some plan =>
      change iface.egress.InterfaceOf.lower_send lm.mem im.mem driver mid now _ plan = _ at step
      unfold iface.egress.InterfaceOf.lower_send at step
      obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
      obtain ⟨⟨lent, _⟩, _, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      cases lent with
      | none => cases Library.ok_inj step
      | some _ =>
        obtain ⟨⟨_, _⟩, _, step⟩ := Library.bind_ok_inv step
        obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
        cases Library.ok_inj step
  | retry step => exact (lower_step_not_retry driver now _ _ _ _ step).elim
  | blocked _ => cases ends
  | sent step _ ih =>
    obtain ⟨called, reached⟩ := ready _ _ start
    exact (ih (keeps step start) owes ends).trans_le (lower_step_sent_rank_lt driver now called reached step).2

end StackGlue.Poll
