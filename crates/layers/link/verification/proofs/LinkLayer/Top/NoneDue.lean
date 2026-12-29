import LinkLayer.Effect.Discovery.SendingQuiet
import LinkLayer.Effect.Entry
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Top.EthernetAt
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.WakeClock

/-! # After a `prepare` that had nothing to send, Link's wake is later, also when a packet was sent since

`NoneDue s t`: the link `s` owes no frame at the time `t`, its timer of Neighbor Discovery is after its clock, and with no
notice left for IP so is the one of ARP. A `prepare` that has nothing to send leaves it, for the three links of Link's Top, and a packet sent after it at
the same time keeps it. Then the wake is after `t` (`NoneDue.wake_later`). A notice left for IP wakes at once. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerBareIp LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s s' mid : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
  {t w : U64} {rq : fictionet_interface_packets.Frame U32}

def NoneDue (s : lm.State) (t : U64) : Prop :=
  t.val ≤ s.now.val ∧ s.owed_len = 0#usize ∧ (s.now.val < U64.max - 1 ∧ s.now < s.due) ∧
    (s.owed_up_len = 0#usize → s.now < s.arp_due)

theorem NoneDue.idle (none_ : NoneDue s t) : LinkLayerTop.Idle s :=
  ⟨none_.2.1, fun up => ⟨none_.2.2.2 (UScalar.eq_of_val_eq up), none_.2.2.1.2⟩⟩

/-- The clock after a call at `t`, when it is not after `t`. -/
private theorem clock_at (early : t.val < U64.max / 2) (there : s'.now.val ≤ t.val)
    (clock : s'.now = LinkEffect.advancedNow s.now t) : s'.now = t := by
  have := u64_max_nat
  have moved := congrArg UScalar.val clock
  rw [LinkEffect.advancedNow_val] at moved
  exact UScalar.eq_of_val_eq (by omega)

/-- The timer of Neighbor Discovery is after the clock. Each lookup has room for the notice of its end, so none is kept
past its time. -/
private theorem due_later {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (asks : LinkLayerWakeProgress.SolicitAtInv s) (room : ResolutionCapacity s)
    (run : lm.layer.prepare s t = ok (none, s')) (never : s'.deferred = .Never) :
    min (s'.now.val + 1) (U64.max - 1) ≤ s'.due.val := by
  cases (LinkEffect.prepare_effect lm.mem s t none s').mp run with
  | held _ off held =>
    rw [held.with_due] at never
    rw [show _ = LinkEffect.deferredAt .Never _ from congrArg (LinkEffect.deferredAt · _) never] at off
    exact absurd off Bool.false_ne_true
  | due settle _ _ _ idle zero next arp =>
    obtain rfl := Library.ok_inj ((LinkEffect.advance_eq lm.mem s t).symm.trans settle.advance)
    obtain ⟨_, clock, inv', settled, asks', room'⟩ := LinkLayerWakeProgress.settle_post inv settle
    obtain ⟨_, next', bound, -⟩ := LinkLayerNdCore.next_due_spec _ inv'.own_len_le
    obtain rfl := Library.ok_inj (next.symm.trans next')
    rw [(LinkNoHangs.arp_tail_floor (inv'.with_due bound) clock arp).1]
    refine (LinkLayerWakeProgress.next_due_ahead inv' (asks' asks) settled (fun _ => (room' (room.frame rfl rfl le_rfl)).room_for_nd)
      ?_).trans_eq (LinkLayerWakeProgress.next_due_eq_pureNextDue _ inv'.own_len_le next).symm
    rw [clock, idle]
    exact congrArg ok (UScalar.eq_of_val_eq (Nat.le_zero.mp (Nat.le_of_not_lt zero)))
  | idle settle _ _ early arp =>
    obtain rfl := Library.ok_inj ((LinkEffect.advance_eq lm.mem s t).symm.trans settle.advance)
    obtain ⟨_, clock, inv', -⟩ := LinkLayerWakeProgress.settle_post inv settle
    rw [(LinkNoHangs.arp_tail_floor inv' clock arp).1]
    rw [clock]
    exact (Nat.min_le_left ..).trans (Nat.lt_of_not_le early)

private theorem none_due {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (asks : LinkLayerWakeProgress.SolicitAtInv s) (room : ResolutionCapacity s) (early : t.val < U64.max / 2) (there : s'.now.val ≤ t.val)
    (run : lm.layer.prepare s t = ok (none, s')) (never : s'.deferred = .Never) : NoneDue s' t := by
  obtain ⟨-, clock, left⟩ := LinkNoHangs.prepare_none_read inv asks run
  obtain rfl := clock_at early there clock
  have := u64_max_nat
  obtain ⟨owed, timers⟩ := left.resolve_left (by rw [never]; exact Bool.false_ne_true)
  have due := due_later inv asks room run never
  exact ⟨le_rfl, owed, ⟨by omega, show s'.now.val < s'.due.val by omega⟩, fun up => ((timers (by rw [up]; rfl)).2.2 early).1⟩

/-- Ethernet with IPv6. -/
theorem LinkConfigRel.none_due (rel : LinkConfigRel c s l h) (early : t.val < U64.max / 2)
    (there : s'.now.val ≤ t.val) (run : lm.layer.prepare s t = ok (none, s')) (never : s'.deferred = .Never) :
    NoneDue s' t := by
  obtain ⟨_, body⟩ := rel
  exact LinkLayerForm.none_due body.inv body.solicit_at body.cap_fresh.1 early there run never

/-- Ethernet with IPv6 disabled. -/
theorem DisabledV6EthConfigRel.none_due (rel : DisabledV6EthConfigRel c s l h)
    (early : t.val < U64.max / 2) (there : s'.now.val ≤ t.val) (run : lm.layer.prepare s t = ok (none, s'))
    (never : s'.deferred = .Never) : NoneDue s' t := by
  obtain ⟨_, body⟩ := rel
  exact show NoneDue (shadowLink s') t from LinkLayerForm.none_due body.inv.shadow body.inv.solicit_inv body.inv.cap
    early there
    (prepare_shadow_comm body.inv t _ _ run).1 never

/-- Bare IP, which has no timer. -/
theorem BareIpLogRel.none_due {ahead : Prop} (rel : BareIpLogRel ahead c s l h)
    (early : t.val < U64.max / 2) (there : s'.now.val ≤ t.val) (run : lm.layer.prepare s t = ok (none, s')) :
    NoneDue s' t := by
  obtain ⟨_, body⟩ := rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((bare_prepare_none body.inv t).symm.trans run)
  have clock := clock_at (s' := LinkEffect.advancedLink s t) early there rfl
  have room := u64_max_nat
  have below : t < core.num.U64.MAX := show t.val < (core.num.U64.MAX : U64).val by rw [u64_max_val]; omega
  refine show NoneDue (LinkEffect.advancedLink s t) t from ⟨clock.symm.le, body.inv.owed_len_zero, ?_⟩
  rw [clock]
  exact ⟨⟨by omega, body.inv.due_max ▸ below⟩, fun _ => body.inv.arp_due_max ▸ below⟩

/-- A call at `t` finds the timer of Neighbor Discovery not over. -/
theorem NoneDue.early (none_ : NoneDue s t) : LinkEffect.advancedNow s.now t < s.due := by
  have still := congrArg (·.now) (LinkEffect.advancedLink_at (s := s) (now := t) ((Nat.min_le_left ..).trans none_.1))
  rw [show LinkEffect.advancedNow s.now t = s.now from still]
  exact none_.2.2.1.2

theorem NoneDue.header {answer} (none_ : NoneDue s t) (run : lm.layer.header s rq = ok (answer, mid)) : NoneDue mid t := by
  rw [LinkEffect.header_frame lm.mem run]
  exact none_

theorem NoneDue.send_to {answer : SendTo} (none_ : NoneDue s t) (sent : Link.send_to lm.mem s rq = ok (answer, mid)) :
    NoneDue mid t :=
  have ⟨_, header⟩ := LinkEffect.header_of_send_to lm.mem _ _ _ _ sent
  none_.header header

/-- A neighbour whose entry was STALE starts its DELAY now; its timer is after the clock. -/
theorem NoneDue.wrap_resolved {mac : Std.Array U8 6#usize} {out out' : Slice U8} (none_ : NoneDue s t)
    (run : Link.wrap_resolved lm.mem s t rq mac out = ok (s', out')) : NoneDue s' t := by
  cases (LinkEffect.wrap_resolved_effect lm.mem _ _ _ _ _ _).mp run with
  | bare | v4 => exact none_
  | v6 _ _ wrapped =>
    obtain ⟨le, owed, ⟨early, due⟩, later⟩ := none_
    unfold Link.wrapping6 at wrapped
    obtain ⟨_, moved, wrapped⟩ := Library.bind_ok_inv wrapped
    obtain ⟨_, -, sent⟩ := Library.bind_ok_inv wrapped
    obtain rfl := Library.ok_inj (moved.symm.trans (LinkEffect.advance_eq lm.mem _ _))
    have still : LinkEffect.advancedLink s (Machines.callNow t) = s := by
      have := Machines.callNow_val t
      unfold LinkEffect.advancedLink LinkEffect.advancedNow
      rw [Machines.callNow_callNow, ite_eq_right (by scalar_tac)]
    rw [still] at sent
    have step := LinkLayerArp.sending6_step_kept sent
    obtain ⟨kept, ahead⟩ := LinkEffect.link_sending6_preserves_quiet_fields owed sent
    refine ⟨kept.now ▸ le, kept.owed_len ▸ owed, ⟨kept.now ▸ early, ahead due early⟩, fun up => ?_⟩
    have none_up := step.notices
    rw [← kept.now, ← kept.arp_due]
    exact later (UScalar.eq_of_val_eq (by rw [up] at none_up; scalar_tac))

/-- With no notice left for IP, the wake is after `t`. -/
theorem NoneDue.wake_later (none_ : NoneDue s t) (up : s.owed_up_len = 0#usize) (read : lm.layer.wake s = ok w) :
    t.val < w.val := by
  obtain ⟨le, owed, ⟨early, due⟩, later⟩ := none_
  obtain ⟨_, run, after⟩ := LinkLayerTop.wake_later lm.mem owed up due (later up) (.inl early)
  obtain rfl := Library.ok_inj (run.symm.trans read)
  exact le.trans_lt after

end LinkLayerForm
