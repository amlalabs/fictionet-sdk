import LinkLayer.Top.BareQuiet
import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare

/-! # A lower step on bare IP has no frame of Link's own

Link offers none there (`BareQuiet.prepare`), before IP is asked and after a message of IP that Link refused. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {s ready : stackOn! lm im}

private theorem bare_prepare_link {next : Option tx.LinkPlan} (quiet : BareQuiet s.link)
    (ran : tx.Stack.prepare_link lm.mem im.mem s = ok (next, ready)) : next = none ∧ BareQuiet ready.link := by
  obtain ⟨_, prepared, rfl, -⟩ := prepare_link_native ran
  obtain ⟨rfl, quiet, -⟩ := quiet.prepare prepared
  exact ⟨rfl, quiet⟩

private theorem bare_prepare_ip {step : Option tx.IpStep} (quiet : BareQuiet s.link)
    (ran : tx.Stack.prepare_ip lm.mem im.mem s = ok (step, ready)) : BareQuiet ready.link := by
  rw [StackEffect.Tx.prepare_ip_eq] at ran
  obtain ⟨⟨offer, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  cases offer with
  | none => cases Library.ok_inj ran; exact quiet
  | some head =>
    obtain ⟨⟨_, _⟩, header, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, answer⟩ := quiet.header header
    obtain ⟨⟨_, _⟩, answered, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    rw [(StackEffect.sync_link_due_frame synced).1]
    rcases answer with ⟨_, rfl, -⟩ | rfl
    · obtain ⟨_, -, answered⟩ := Library.bind_ok_inv answered
      cases Library.ok_inj answered; exact quiet
    · obtain ⟨_, -, answered⟩ := Library.bind_ok_inv answered
      obtain ⟨_, -, answered⟩ := Library.bind_ok_inv answered
      cases Library.ok_inj answered; exact quiet

private theorem bare_prepare_lower_ip {plan : tx.LinkPlan} (quiet : BareQuiet s.link) :
    tx.Stack.prepare_lower_ip lm.mem im.mem s ≠ ok (some (.Link plan), ready) := by
  intro ran
  unfold tx.Stack.prepare_lower_ip at ran
  obtain ⟨⟨asked, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  have quiet := bare_prepare_ip quiet prepared
  rcases asked with _ | _ | _
  · cases Library.ok_inj ran
  · cases Library.ok_inj ran
  · obtain ⟨⟨_, _⟩, drained, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, -⟩ := bare_prepare_link quiet drained
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran

/-- **On bare IP a lower step has no frame of Link's own.** -/
theorem bare_prepare_lower {plan : tx.LinkPlan} (quiet : BareQuiet s.link) :
    tx.Stack.prepare_lower lm.mem im.mem s ≠ ok (some (.Link plan), ready) := by
  intro ran
  have behind {s : stackOn! lm im} {due : Bool} {host} (quiet : BareQuiet s.link)
      (ran : (if due then tx.Stack.prepare_lower_ip lm.mem im.mem s else do
        let host ← host
        ok (none, { s with ip := { s.ip with host } })) = ok (some (.Link plan), ready)) : False := by
    cases due with
    | true => exact bare_prepare_lower_ip quiet ran
    | false => obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran; cases Library.ok_inj ran
  unfold tx.Stack.prepare_lower at ran
  obtain ⟨links, -, ran⟩ := Library.bind_ok_inv ran
  cases links with
  | true =>
    simp only [↓reduceIte] at ran
    unfold tx.Stack.prepare_lower_link at ran
    obtain ⟨⟨_, _⟩, drained, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, quiet⟩ := bare_prepare_link quiet drained
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    exact behind quiet ran
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨_, advanced, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    exact behind (quiet.advance advanced).1 ran

#print axioms bare_prepare_lower

end StackGlue.Poll
