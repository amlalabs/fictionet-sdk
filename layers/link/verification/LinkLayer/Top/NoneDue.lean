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

`NoneDue s t`: the link `s` owes no frame at the time `t`, and with no notice left for IP both its timers are after its
clock. A `prepare` that has nothing to send leaves it, for the three links of Link's Top, and a packet sent after it at
the same time keeps it. Then the wake is after `t` (`NoneDue.wake_later`). A notice left for IP wakes at once. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerBareIp LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {c : _root_.Link.Calls.Config} {s s' mid : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
  {t w : U64} {rq : fictionet_interface_packets.Frame U32}

def NoneDue (s : ArrayLink) (t : U64) : Prop :=
  t.val ≤ s.now.val ∧ s.owed_len = 0#usize ∧
    (s.owed_up_len = 0#usize → s.now.val < U64.max - 1 ∧ s.now < s.arp_due ∧ s.now < s.due)

theorem NoneDue.idle (none_ : NoneDue s t) : LinkLayerTop.Idle s :=
  ⟨none_.2.1, fun up => (none_.2.2 (UScalar.eq_of_val_eq up)).2⟩

/-- The clock after a call at `t`, when it is not after `t`. -/
private theorem clock_at (early : t.val < U64.max / 2) (there : s'.now.val ≤ t.val)
    (clock : s'.now = LinkEffect.advancedNow s.now t) : s'.now = t := by
  have := u64_max_nat
  have moved := congrArg UScalar.val clock
  rw [LinkEffect.advancedNow_val] at moved
  exact UScalar.eq_of_val_eq (by omega)

private theorem none_due {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (asks : LinkLayerWakeProgress.SolicitAtInv s) (early : t.val < U64.max / 2) (there : s'.now.val ≤ t.val)
    (run : linkLayer.prepare s t = ok (none, s')) (never : s'.deferred = .Never) : NoneDue s' t := by
  obtain ⟨-, clock, left⟩ := LinkNoHangs.prepare_none_read inv asks run
  obtain rfl := clock_at early there clock
  have := u64_max_nat
  obtain ⟨owed, timers⟩ := left.resolve_left (by rw [never]; exact Bool.false_ne_true)
  exact ⟨le_rfl, owed, fun up => ⟨by omega, (timers (by rw [up]; rfl)).2.2 early⟩⟩

/-- Ethernet with IPv6. -/
theorem LinkConfigRel.none_due (rel : LinkConfigRel c s l h) (early : t.val < U64.max / 2)
    (there : s'.now.val ≤ t.val) (run : linkLayer.prepare s t = ok (none, s')) (never : s'.deferred = .Never) :
    NoneDue s' t := by
  obtain ⟨_, body⟩ := rel
  exact LinkLayerForm.none_due body.inv body.solicit_at early there run never

/-- Ethernet with IPv6 disabled. -/
theorem DisabledV6EthConfigRel.none_due (rel : DisabledV6EthConfigRel c s l h)
    (early : t.val < U64.max / 2) (there : s'.now.val ≤ t.val) (run : linkLayer.prepare s t = ok (none, s'))
    (never : s'.deferred = .Never) : NoneDue s' t := by
  obtain ⟨_, body⟩ := rel
  exact show NoneDue (shadowLink s') t from LinkLayerForm.none_due body.inv.shadow body.inv.solicit_inv early there
    (prepare_shadow_comm body.inv t _ _ run).1 never

/-- Bare IP, which has no timer. -/
theorem BareIpLogRel.none_due {ahead : Prop} (rel : BareIpLogRel ahead c s l h)
    (early : t.val < U64.max / 2) (there : s'.now.val ≤ t.val) (run : linkLayer.prepare s t = ok (none, s')) :
    NoneDue s' t := by
  obtain ⟨_, body⟩ := rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((bare_prepare_none body.inv t).symm.trans run)
  have clock := clock_at (s' := LinkEffect.advancedLink s t) early there rfl
  have room := u64_max_nat
  have below : t < core.num.U64.MAX := show t.val < (core.num.U64.MAX : U64).val by rw [u64_max_val]; omega
  refine show NoneDue (LinkEffect.advancedLink s t) t from ⟨clock.symm.le, body.inv.owed_len_zero, fun _ => ?_⟩
  rw [clock]
  exact ⟨by omega, body.inv.arp_due_max ▸ below, body.inv.due_max ▸ below⟩

theorem NoneDue.send_to {answer : SendTo} (none_ : NoneDue s t) (sent : Link.send_to Mem s rq = ok (answer, mid)) :
    NoneDue mid t := by
  obtain ⟨_, header⟩ := LinkEffect.header_of_send_to Mem _ _ _ _ sent
  rw [LinkEffect.header_frame Mem header]
  exact none_

/-- A neighbour whose entry was STALE starts its DELAY now; its timer is after the clock. -/
theorem NoneDue.wrap_resolved {mac : Std.Array U8 6#usize} {out out' : Slice U8} (none_ : NoneDue s t)
    (run : Link.wrap_resolved Mem s t rq mac out = ok (s', out')) : NoneDue s' t := by
  have step := LinkLayerArp.wrap_resolved_step_kept run
  cases (LinkEffect.wrap_resolved_effect Mem _ _ _ _ _ _).mp run with
  | bare | v4 => exact none_
  | v6 _ _ wrapped =>
    obtain ⟨le, owed, later⟩ := none_
    unfold Link.wrapping6 at wrapped
    obtain ⟨_, moved, wrapped⟩ := Library.bind_ok_inv wrapped
    obtain ⟨_, -, sent⟩ := Library.bind_ok_inv wrapped
    obtain rfl := Library.ok_inj (moved.symm.trans (LinkEffect.advance_eq Mem _ _))
    have still : LinkEffect.advancedLink s (Machines.callNow t) = s := by
      have := Machines.callNow_val t
      unfold LinkEffect.advancedLink LinkEffect.advancedNow
      rw [Machines.callNow_callNow, ite_eq_right (by scalar_tac)]
    rw [still] at sent
    obtain ⟨kept, ahead⟩ := LinkEffect.link_sending6_preserves_quiet_fields owed sent
    refine ⟨le.trans step.clock.not_back, kept.owed_len ▸ owed, fun up => ?_⟩
    have none_up := step.notices
    obtain ⟨early, arp, due⟩ := later (UScalar.eq_of_val_eq (by rw [up] at none_up; scalar_tac))
    rw [← kept.now, ← kept.arp_due]
    exact ⟨early, arp, kept.now ▸ ahead due early⟩

/-- With no notice left for IP, the wake is after `t`. -/
theorem NoneDue.wake_later (none_ : NoneDue s t) (up : s.owed_up_len = 0#usize) (read : linkLayer.wake s = ok w) :
    t.val < w.val := by
  obtain ⟨le, owed, later⟩ := none_
  obtain ⟨early, arp, due⟩ := later up
  obtain ⟨_, run, after⟩ := LinkLayerTop.wake_later Mem owed up due arp early
  obtain rfl := Library.ok_inj (run.symm.trans read)
  exact le.trans_lt after

end LinkLayerForm
