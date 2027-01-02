import StackProofs.Top.Glue.PollReplyReoffer
import StackProofs.Top.Glue.PollTcpStepCalls

/-! # What one step of TCP does with the segment that TCP offers -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (HeaderFound)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The calls of TCP, `host`, that a step of its egress makes for a segment that does not stay inside the host. TCP writes it or is
refused only where the layers below do not make it wait. -/
inductive TcpAnswered (mem : fictionet_layer_tcp.memory.Memory TM B G C O) (s : stackOn! lm im)
    (host host' : fictionet_layer_tcp.Tcp TM B G C O) :
    Prop
  | offered {offer} (prepare : (tcpLayer mem).prepare host s.last_now = ok (offer, host'))
  | wrote {unit ready room out} (prepare : (tcpLayer mem).prepare host s.last_now = ok (some unit, ready))
      (free : ¬ ReplyWaitsBelow s unit.requested) (emit : (tcpLayer mem).emit ready s.last_now room = ok (host', out))
  | refused {unit ready why} (prepare : (tcpLayer mem).prepare host s.last_now = ok (some unit, ready))
      (free : ¬ ReplyWaitsBelow s unit.requested) (unsent : (tcpLayer mem).unsent ready s.last_now why = ok host')
  | putOff {unit ready told} {hop : Option U128} (prepare : (tcpLayer mem).prepare host s.last_now = ok (some unit, ready))
      (named : (match (generalizing := false) hop with
        | none => ok ready
        | some hop => (tcpLayer mem).waiting_for_v6 ready hop) = ok told)
      (deferred : (tcpLayer mem).deferred told s.last_now = ok host')

/-- **One step of TCP**: the segment it offers is answered in one of these ways, or stays inside the host. If that has no place for
it, TCP goes on offering it. -/
theorem tcp_step_answers {isIp : Bool} {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (bare : isIp = true → s.stack.link.medium = .Ip)
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set = ok (went, s', dev', set')) :
    TcpAnswered tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host set'.tcp.host ∨
      ∃ unit ready header, (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok
          (some unit, ready) ∧
        HeaderFound s.stack unit.requested (tx.Stack.tx_ip_header lm.mem im.mem s.stack unit.requested) true (.Now header) ∧
        (went ≠ .Sent → set'.tcp.host = ready) := by
  have full {plan : tx.IpPlan} {s₁ s₂ : ifaceOn! lm im} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went}
      (turned : iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp s₁ ss plan = ok (went, s₂, ss'))
      (unsent : went ≠ .Sent) :
      ss'.tcp.host = ss.tcp.host := by
    cases StackEffect.Iface.TurnBackTcp.of_run turned with
    | full => rfl
    | sent => exact absurd rfl unsent
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have clock := (Prod.mk.inj (prepare_tcp_ip_leaves _ prepared)).1
    replace prepared := StackEffect.Tx.PrepareTcpIp.of_run prepared
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None =>
      cases Library.ok_inj step
      cases prepared with
      | idle offered => exact .inl (.offered offered)
    | Retry =>
      cases Library.ok_inj step
      refine .inl ?_
      cases prepared with
      | later offered _ _ deferred => exact .putOff (hop := none) offered rfl deferred
      | never offered refused unsent =>
        exact .refused offered (fun waits => by rcases waits.found refused with is | ⟨-, -, _, _, is, -⟩ <;> cases is) unsent
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, last⟩ := Library.bind_ok_inv step
      cases Library.ok_inj last
      cases prepared with
      | inside offered found => exact .inr ⟨_, _, _, offered, found, full turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, last⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at last
      cases prepared with
      | emit offered ready _ away =>
        refine .inl ?_
        have free : ¬ ReplyWaitsBelow s.stack _ := fun waits => by
          rcases waits.found (.leaves ready away) with is | ⟨-, ethernet, -⟩
          · cases is
          · cases (bare rfl).symm.trans ethernet
        split at last <;> cases Library.ok_inj last <;>
          cases StackEffect.Tx.SendTcpIp.of_run sent with
          | refused _ => exact .offered offered
          | sent _ emitted _ =>
            obtain rfl | ⟨_, _, wrote⟩ := emit_tcp_ip_host_at emitted
            · exact .offered offered
            · exact .wrote offered free (clock ▸ wrote)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    have clock := (Prod.mk.inj (prepare_tcp_eth_leaves _ prepared)).1
    replace prepared := StackEffect.Tx.PrepareTcpEth.of_run prepared
    simp only [Std.uncurry_apply_pair] at step
    cases plan with
    | None =>
      cases Library.ok_inj step
      cases prepared with
      | idle offered => exact .inl (.offered offered)
    | Retry =>
      cases Library.ok_inj step
      refine .inl ?_
      cases prepared with
      | unresolved offered _ _ defer _ =>
        cases defer with
        | waits _ _ named _ deferred => exact .putOff offered named deferred
      | refused offered ready sent _ unsent away =>
        refine .refused offered (fun waits => ?_) unsent
        rcases waits.found (.leaves ready away) with is | ⟨-, -, _, _, is, pending⟩ <;> cases is
        cases (Library.ok_pair_inj (pending.symm.trans (LinkLayerTop.send_to_prepared sent).2.2)).1
      | later offered _ _ deferred => exact .putOff (hop := none) offered rfl deferred
      | never offered denied unsent =>
        exact .refused offered (fun waits => by rcases waits.found denied with is | ⟨-, -, _, _, is, -⟩ <;> cases is) unsent
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, last⟩ := Library.bind_ok_inv step
      cases Library.ok_inj last
      cases prepared with
      | inside offered found => exact .inr ⟨_, _, _, offered, found, full turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, sent, last⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at last
      cases prepared with
      | emit offered ready hop _ _ away =>
        refine .inl ?_
        have free : ¬ ReplyWaitsBelow s.stack _ := fun waits => by
          rcases waits.found (.leaves ready away) with is | ⟨-, -, _, _, is, pending⟩ <;> cases is
          obtain ⟨_, _, -, headed⟩ := LinkLayerTop.send_to_prepared hop
          cases (Library.ok_pair_inj (pending.symm.trans headed)).1
        split at last <;> cases Library.ok_inj last <;>
          cases StackEffect.Tx.SendTcpEth.of_run sent with
          | refused _ => exact .offered offered
          | sent _ emitted _ =>
            obtain rfl | ⟨_, _, wrote⟩ := emit_tcp_eth_host_at emitted
            · exact .offered offered
            · exact .wrote offered free (clock ▸ wrote)

#print axioms tcp_step_answers

end StackGlue.Poll
