import StackProofs.Top.Glue.PollUdpSourceCacheIngress
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Top.Glue.LookupsStayPutOff

/-! Native lower egress preserves the UDP source cache, whose turn it is, the count of the configuration, and the turn
that the lookups have. A lookup put off stays put off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D : Type}

/-- What a step of egress leaves of the stack: the copy that UDP reads, and the turn of the lookups once they have
it. -/
structure SendKept (before out : Stack R MB) : Prop where
  cache : UdpSourceCacheEq before out
  lookups : before.lookups = .Now → out.lookups = .Now

theorem SendKept.trans {before mid out : Stack R MB} (next : SendKept mid out) (prior : SendKept before mid) :
    SendKept before out :=
  ⟨next.cache.trans prior.cache, next.lookups ∘ prior.lookups⟩

theorem sync_link_due_send_kept {before out : Stack R MB} (run : Stack.sync_link_due before = ok out) :
    SendKept before out := by
  rw [StackEffect.sync_link_due_run] at run
  cases Library.ok_inj run; exact ⟨⟨rfl, rfl, rfl, rfl⟩, id⟩

/-- What the lower layers' output leaves of the stack. -/
private abbrev LowerKept (before out : Stack R MB) : Prop :=
  SendKept before out ∧ out.turn = before.turn ∧ out.config_gen = before.config_gen ∧ LookupsStayPutOff before out

private theorem LowerKept.trans {before mid out : Stack R MB} (next : LowerKept mid out)
    (prior : LowerKept before mid) : LowerKept before out :=
  ⟨next.1.trans prior.1, next.2.1.trans prior.2.1, next.2.2.1.trans prior.2.2.1, next.2.2.2 ∘ prior.2.2.2⟩

/-- What becomes of Link and IP themselves is not asked. -/
private theorem LowerKept.of_layers {before out : Stack R MB} {link link' ip ip'}
    (kept : LowerKept (R := R) (MB := MB) { before with link := link, ip := ip }
      { out with link := link', ip := ip' }) :
    LowerKept before out :=
  ⟨⟨kept.1.cache, kept.1.lookups⟩, kept.2⟩

private theorem sync_link_due_kept {before out : Stack R MB} (run : Stack.sync_link_due before = ok out) :
    LowerKept before out := by
  refine ⟨sync_link_due_send_kept run, ?_⟩
  rw [StackEffect.sync_link_due_run] at run
  cases Library.ok_inj run; exact ⟨rfl, rfl, id⟩

local macro "popResult" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "popPairResult" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

private theorem prepare_link_keeps_cache {before out : Stack R MB} {plan : Option tx.LinkPlan}
    (returned : tx.Stack.prepare_link before = ok (plan, out)) : LowerKept before out := by
  unfold tx.Stack.prepare_link at returned
  obtain ⟨⟨next, _⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨_, refresh, rest⟩ := Library.bind_ok_inv rest
  have kept := (sync_link_due_kept refresh).of_layers
  cases next with
  | none => cases (Library.ok_pair_inj rest).2; exact kept
  | some _ =>
    dsimp only at rest
    split at rest <;> cases (Library.ok_pair_inj rest).2 <;> exact kept

private theorem prepare_ip_keeps_cache {before out : Stack R MB} {plan : Option tx.IpStep}
    (returned : tx.Stack.prepare_ip before = ok (plan, out)) : LowerKept before out := by
  rw [StackEffect.Tx.prepare_ip_eq] at returned
  obtain ⟨⟨next, _⟩, _, rest⟩ := Library.bind_ok_inv returned
  cases next with
  | none => cases (Library.ok_pair_inj rest).2; exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, id⟩, rfl, rfl, id⟩
  | some _ =>
    obtain ⟨⟨sending, _⟩, _, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨⟨left, _⟩, asked, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨_, refresh, rest⟩ := Library.bind_ok_inv rest
    cases (Library.ok_pair_inj rest).2
    refine (sync_link_due_kept refresh).trans ?_
    cases sending with
    | Now _ =>
      popResult asked; popResult asked
      cases Library.ok_inj asked; exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, id⟩, rfl, rfl, id⟩
    | Never _ => popResult asked; cases Library.ok_inj asked; exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, id⟩, rfl, rfl, id⟩
    | Later =>
      obtain ⟨⟨_, _⟩, retried, asked⟩ := Library.bind_ok_inv asked
      cases Library.ok_inj asked
      have now := StackEffect.Tx.askRetry_keeps_now retried
      obtain ⟨_, _, rfl⟩ | ⟨rfl, _⟩ := StackEffect.Tx.askRetry_ran retried
      · exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, now⟩, rfl, rfl, id⟩
      · exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, now⟩, rfl, rfl, fun _ => rfl⟩

private theorem prepare_lower_ip_keeps_cache {before out : Stack R MB} {plan : Option tx.LowerStep}
    (returned : tx.Stack.prepare_lower_ip before = ok (plan, out)) : LowerKept before out := by
  unfold tx.Stack.prepare_lower_ip at returned
  obtain ⟨⟨next, mid⟩, prepared, rest⟩ := Library.bind_ok_inv returned
  simp only [Std.uncurry_apply_pair] at rest
  have kept := prepare_ip_keeps_cache prepared
  cases next with
  | none => cases (Library.ok_pair_inj rest).2; exact kept
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj rest).2; exact kept
    | DrainLink retry =>
      obtain ⟨⟨next, afterLink⟩, preparedLink, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨afterRetry, deferred, rest⟩ := Library.bind_ok_inv rest
      have retryKept : LowerKept afterLink afterRetry := by
        cases retry with
        | none => cases Library.ok_inj deferred; exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, id⟩, rfl, rfl, id⟩
        | some _ =>
          obtain ⟨⟨timed, _⟩, clock, deferred⟩ := Library.bind_ok_inv deferred
          have same : timed = afterLink := by
            split_ifs at clock
            · popResult clock
              split_ifs at clock
              · popResult clock; popResult clock; exact (Library.ok_pair_inj clock).1.symm
              · exact (Library.ok_pair_inj clock).1.symm
            · exact (Library.ok_pair_inj clock).1.symm
          subst timed
          popResult deferred
          cases Library.ok_inj deferred
          exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, id⟩, rfl, rfl, id⟩
      cases next <;> cases (Library.ok_pair_inj rest).2 <;>
        exact retryKept.trans ((prepare_link_keeps_cache preparedLink).trans kept)

private theorem prepare_lower_kept {before out : Stack R MB} {plan : Option tx.LowerStep}
    (returned : tx.Stack.prepare_lower before = ok (plan, out)) :
    LowerKept before out := by
  unfold tx.Stack.prepare_lower at returned
  obtain ⟨due, _, rest⟩ := Library.bind_ok_inv returned
  cases due with
  | true =>
    rw [ite_eq_left rfl] at rest
    unfold tx.Stack.prepare_lower_link at rest
    obtain ⟨⟨next, _⟩, prepared, rest⟩ := Library.bind_ok_inv rest
    simp only [Std.uncurry_apply_pair] at rest
    have kept := prepare_link_keeps_cache prepared
    cases next with
    | some _ => cases (Library.ok_pair_inj rest).2; exact kept
    | none =>
      obtain ⟨ipDue, _, rest⟩ := Library.bind_ok_inv rest
      cases ipDue with
      | true =>
        rw [ite_eq_left rfl] at rest
        exact (prepare_lower_ip_keeps_cache rest).trans kept
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at rest
        popResult rest
        cases (Library.ok_pair_inj rest).2
        exact .of_layers kept
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at rest
    popResult rest
    obtain ⟨ipDue, _, rest⟩ := Library.bind_ok_inv rest
    cases ipDue with
    | true =>
      rw [ite_eq_left rfl] at rest
      exact (prepare_lower_ip_keeps_cache rest).of_layers
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at rest
      popResult rest
      cases (Library.ok_pair_inj rest).2
      exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, id⟩, rfl, rfl, id⟩

private theorem emit_lower_kept
    {before out : Stack R MB} {step : tx.LowerStep} {buffer written : Slice U8}
    (returned : tx.Stack.emit_lower before step buffer = ok (out, written)) :
    LowerKept before out := by
  unfold tx.Stack.emit_lower at returned
  cases step with
  | Link _ =>
    unfold tx.Stack.emit_link at returned
    dsimp only at returned
    split at returned
    · popPairResult returned
      popPairResult returned
      popResult returned
      popResult returned
      obtain ⟨_, refresh, rest⟩ := Library.bind_ok_inv returned
      cases (Library.ok_pair_inj rest).1
      exact (sync_link_due_kept refresh).of_layers
    · cases (Library.ok_pair_inj returned).1
      exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, id⟩, rfl, rfl, id⟩
  | Ip _ =>
    unfold tx.Stack.emit_ip at returned
    dsimp only at returned
    split at returned
    · iterate 4 popPairResult returned
      popResult returned
      obtain ⟨_, refresh, rest⟩ := Library.bind_ok_inv returned
      cases (Library.ok_pair_inj rest).1
      exact (sync_link_due_kept refresh).of_layers
    · cases (Library.ok_pair_inj returned).1
      exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, id⟩, rfl, rfl, id⟩

private theorem lower_step_kept {driver : device.Device D} {now : time.Instant}
    {before out : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, out, dev')) :
    LowerKept before out := by
  unfold iface.egress.InterfaceOf.lower_step at returned
  obtain ⟨⟨plan, mid⟩, prepared, rest⟩ := Library.bind_ok_inv returned
  simp only [Std.uncurry_apply_pair] at rest
  have prior : LowerKept before mid := prepare_lower_kept prepared
  cases plan with
  | none => cases Library.ok_inj rest; exact prior
  | some step =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev step = _ at rest
    unfold iface.egress.InterfaceOf.lower_send at rest
    popResult rest
    obtain ⟨⟨lent, _⟩, _, rest⟩ := Library.bind_ok_inv rest
    simp only [Std.uncurry_apply_pair] at rest
    cases lent with
    | none => cases Library.ok_inj rest; exact prior
    | some _ =>
      obtain ⟨⟨final, _⟩, emitted, rest⟩ := Library.bind_ok_inv rest
      simp only [Std.uncurry_apply_pair] at rest
      popResult rest
      cases Library.ok_inj rest
      have next : LowerKept mid out := emit_lower_kept emitted
      exact next.trans prior

private theorem lower_drain_kept {driver : device.Device D} {now : time.Instant}
    {before out : Stack R MB} {dev dev' : D} {prior continues marked : Bool}
    (run : LowerDrain driver now before dev prior out dev' continues marked) :
    LowerKept before out := by
  induction run with
  | idle step | blocked step | retry step => exact lower_step_kept step
  | sent step _ ih => exact ih.trans (lower_step_kept step)

theorem lower_step_keeps_udp_source_fields {driver : device.Device D} {now : time.Instant}
    {before out : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, out, dev')) :
    UdpSourceCacheEq before out := (lower_step_kept returned).1.cache

theorem lower_step_keeps_lookups_now {driver : device.Device D} {now : time.Instant}
    {before out : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, out, dev')) :
    before.lookups = .Now → out.lookups = .Now := (lower_step_kept returned).1.lookups

theorem lower_step_keeps_turn {driver : device.Device D} {now : time.Instant}
    {before out : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, out, dev')) :
    out.turn = before.turn := (lower_step_kept returned).2.1

theorem lower_step_keeps_config_gen {driver : device.Device D} {now : time.Instant}
    {before out : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, out, dev')) :
    out.config_gen = before.config_gen := (lower_step_kept returned).2.2.1

theorem lower_step_lookups_stay_put_off {driver : device.Device D} {now : time.Instant}
    {before out : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, out, dev')) :
    LookupsStayPutOff before out := (lower_step_kept returned).2.2.2

theorem lower_drain_keeps_turn {driver : device.Device D} {now : time.Instant}
    {before out : Stack R MB} {dev dev' : D} {prior continues marked : Bool}
    (run : LowerDrain driver now before dev prior out dev' continues marked) :
    out.turn = before.turn := (lower_drain_kept run).2.1

#print axioms lower_step_keeps_udp_source_fields

#print axioms lower_step_keeps_turn
#print axioms lower_drain_keeps_turn

end StackGlue.Poll
