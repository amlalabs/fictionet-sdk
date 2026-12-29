import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.Form.Agree
import LinkLayer.Top.Mtu.Off
import LinkLayer.Lemmas.Progress.OwnSource

/-! # An assigned address needs IPv6 -/

open Aeneas.Std
open LinkLayerState LinkDriven LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Every reading of a reached Ethernet link with an assigned IPv6 address has IPv6 on. -/
theorem ipv6_on_of_assigned {c₀ : _root_.Link.Calls.Config} {s : lm.State} {t : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (rel : LinkClockRel c₀ s t l h ∨ DisabledV6EthClockRel c₀ s t l h)
    (runs : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    {address : _root_.Link.Nd.Ip6} (assigned : cs.state.nd.assigned address = true) :
    cs.state.nd.ipv6Disabled = false := by
  rcases rel with ⟨_, rel⟩ | rel
  · exact (linkConfigRuns_agree rel.at_target.runs runs).2.ipv6Disabled_eq ▸ rel.at_target.inv.ipv6_enabled
  · obtain ⟨_, body⟩ := rel.at_target
    have own := (linkConfigRuns_agree body.runs runs).2.own_eq
    simp [_root_.Link.Calls.NdState.assigned, ← own, body.inv.nd_empty.q_own_nil] at assigned

private theorem named_before_off_step {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (step : _root_.Link.Calls.Step c q e q') (off : q.nd.ipv6Disabled = true)
    {a : _root_.Link.Nd.Ip6} (named : Named q' a) : Named q a := by
  cases e with
  | request _ rq _ _ =>
    have was := named_of_request step named
    cases rq with
    | install => exact was.resolve_left (fun gave => Bool.false_ne_true (gave.2.symm.trans off))
    | withdraw => exact was.2
  | _ => exact named_of_step step (by intros; nofun) named

private theorem no_name_below_minimum {c : _root_.Link.Calls.Config}
    (small : c.deviceMtu < 1280) {l : List LinkConfigEv} {cs : LinkConfigState}
    (runs : Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) l cs) :
    LinkMtu.Off cs.state.nd ∧ ∀ a, ¬ Named cs.state a := by
  induction runs with
  | nil start =>
    subst start
    exact ⟨LinkMtu.initial_off small, fun _ => by simp [Named, linkConfigInit, _root_.Link.Calls.State.initial]⟩
  | @snoc _ before after e _ step ih =>
    have carry {ev : _root_.Link.Calls.Ev} (one : _root_.Link.Calls.Step (effectiveConfig c before)
        before.state ev after.state) : LinkMtu.Off after.state.nd ∧ ∀ a, ¬ Named after.state a :=
      ⟨LinkMtu.step_off one ih.1, fun a found => ih.2 a (named_before_off_step one ih.1.1 found)⟩
    cases e with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact carry step.1
    | directSetIpv4Broadcasts _ | directSetAddress _ =>
      obtain rfl := step
      exact ih
    | directLearn4 _ _ _ =>
      obtain ⟨_, rfl⟩ := step
      exact ih

/-- Every reading of a reached bare IP link with an assigned IPv6 address has IPv6 on. -/
theorem BareIpLogRel.ipv6_on_of_assigned {ahead : Prop} {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState} (rel : BareIpLogRel ahead c₀ s l h)
    (runs : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    {address : _root_.Link.Nd.Ip6} (assigned : cs.state.nd.assigned address = true) :
    cs.state.nd.ipv6Disabled = false := by
  obtain ⟨_, body⟩ := rel
  have same := (linkConfigRuns_agree body.runs runs).2.ipv6Disabled_eq
  rw [body.inv.nd_ipv6_disabled] at same
  by_contra off
  have small : c₀.deviceMtu < 1280 := by
    rw [show c₀.deviceMtu = s.device_mtu.val from body.inv.device_mtu_eq.1]
    exact of_decide_eq_true (same.trans (Bool.eq_true_of_not_eq_false off))
  obtain ⟨own, member, same_address⟩ := List.any_eq_true.mp assigned
  simp only [Bool.and_eq_true, beq_iff_eq] at same_address
  exact (no_name_below_minimum small runs).2 address (.inl (same_address.1 ▸ List.mem_map_of_mem member))

#print axioms ipv6_on_of_assigned
#print axioms BareIpLogRel.ipv6_on_of_assigned

end LinkLayerForm
