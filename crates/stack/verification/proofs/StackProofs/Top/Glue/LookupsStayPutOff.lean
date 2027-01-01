import FictionetStack.Groups.iface_egress_InterfaceOf_tcp_step
import StackProofs.Effect.Iface.TurnBack
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_step
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendUdpIp

/-! # A lookup put off stays put off through a transport's step

Only the end of the egress round gives the lookups put off their turn. A step may put one more off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type} {a b s s' : stackOn! lm im}

abbrev LookupsStayPutOff (a b : stackOn! lm im) : Prop := a.lookups = .PutOff → b.lookups = .PutOff

/-- The turn of the lookups is as it was, or one was put off. -/
def LookupsLeft (a b : stackOn! lm im) : Prop := b.lookups = a.lookups ∨ b.lookups = .PutOff

theorem LookupsLeft.trans {c : stackOn! lm im} (first : LookupsLeft a b) (second : LookupsLeft b c) : LookupsLeft a c :=
  second.elim (fun same => first.imp same.trans same.trans) .inr

theorem LookupsLeft.put_off (left : LookupsLeft a b) : LookupsStayPutOff a b := fun off => left.elim (·.trans off) id

/-- They get their turn only where a phase ends. -/
theorem LookupsLeft.not_now (left : LookupsLeft a b) (first : a.lookups ≠ .Now) : b.lookups ≠ .Now := by
  rcases left with same | off
  · rwa [same]
  · rw [off]; exact nofun

private theorem asked {now request} (ran : ask a now request = ok b) : LookupsLeft a b := by
  rcases ask_ran ran with ⟨_, -, rfl⟩ | rfl
  · exact .inl rfl
  · exact .inr rfl

private theorem synced (ran : Stack.sync_link_due lm.mem im.mem a = ok b) : LookupsLeft a b := by
  rw [StackEffect.sync_link_due_run] at ran
  cases Library.ok_inj ran
  exact .inl rfl

local macro "pop" run:ident : tactic => `(tactic| obtain ⟨_, _, $run⟩ := Library.bind_ok_inv $run)

local macro "pop2" run:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $run⟩ := Library.bind_ok_inv $run; simp only [Std.uncurry_apply_pair] at $run:ident))

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {driver : device.Device D} {now : fictionet_core.Time} {dev dev' : D}
  {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

private theorem emit_tcp_ip {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s host plan out = ok (s', host', out')) :
    LookupsLeft s s' := by
  unfold tx.Stack.emit_tcp_ip at ran; dsimp only at ran
  split at ran
  · pop2 ran
    split at ran
    · pop2 ran; pop2 ran; pop2 ran; pop2 ran; cases (Library.ok_pair_inj ran).1; exact .inl rfl
    · cases (Library.ok_pair_inj ran).1; exact .inl rfl
  · cases (Library.ok_pair_inj ran).1; exact .inl rfl

private theorem emit_tcp_eth {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s host plan out = ok (s', host', out')) :
    LookupsLeft s s' := by
  unfold tx.Stack.emit_tcp_eth at ran; dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran
    obtain ⟨⟨mid, _⟩, addressed, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have kept : LookupsLeft s mid := by
      cases family : plan.link_request.next_hop with
      | V4 =>
        rw [family] at addressed; pop2 addressed; pop addressed; pop addressed; pop2 addressed; pop addressed
        pop addressed; pop2 addressed; pop addressed; pop addressed
        cases (Library.ok_pair_inj addressed).1; exact .inl rfl
      | V6 =>
        rw [family] at addressed; pop2 addressed; pop2 addressed
        obtain ⟨_, sync, addressed⟩ := Library.bind_ok_inv addressed
        cases (Library.ok_pair_inj addressed).1; exact (synced sync :)
    split at ran
    · pop2 ran; pop ran; cases (Library.ok_pair_inj ran).1; exact kept
    · cases (Library.ok_pair_inj ran).1; exact kept
  · cases (Library.ok_pair_inj ran).1; exact .inl rfl

private theorem emit_udp_ip {host host' plan out out'}
    (ran : tx.Stack.emit_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s host plan out = ok (s', host', out')) :
    LookupsLeft s s' := by
  unfold tx.Stack.emit_udp_ip at ran; dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; cases (Library.ok_pair_inj ran).1; exact .inl rfl
  · cases (Library.ok_pair_inj ran).1; exact .inl rfl

private theorem emit_udp_eth {host host' plan out out'}
    (ran : tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s host plan out = ok (s', host', out')) :
    LookupsLeft s s' := by
  unfold tx.Stack.emit_udp_eth at ran; dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran
    obtain ⟨⟨_, v6⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨mid, turned, ran⟩ := Library.bind_ok_inv ran
    have kept : LookupsLeft s mid := by
      cases v6 <;> simp only [Bool.false_eq_true, ↓reduceIte] at turned
      · cases Library.ok_inj turned; exact .inl rfl
      · exact (synced turned :)
    split at ran
    · pop2 ran; pop ran; cases (Library.ok_pair_inj ran).1; exact kept
    · cases (Library.ok_pair_inj ran).1; exact kept
  · cases (Library.ok_pair_inj ran).1; exact .inl rfl

variable {isIp : Bool} {i i' : ifaceOn! lm im} {went : iface.Went}

theorem tcp_step_lookups_left
    (ran : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp i now dev set = ok (went, i', dev', set')) :
    LookupsLeft i.stack i'.stack := by
  unfold iface.egress.InterfaceOf.tcp_step at ran
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;>
    obtain ⟨⟨step, mid, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  · have first : LookupsLeft i.stack mid := by
      cases PrepareTcpEth.of_run prepared with
      | unresolved _ _ _ waits =>
        cases waits with
        | waits asks _ _ sync _ => exact (asked asks :).trans (synced sync :)
      | _ => exact .inl rfl
    cases step with
    | None | Retry => cases Library.ok_inj ran; exact first
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      cases StackEffect.Iface.TurnBackTcp.of_run turned with
      | full => exact first
      | sent _ _ emitted => cases emitted; exact first
    | Emit =>
      obtain ⟨⟨sent, last, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      have next : LookupsLeft mid last := by
        cases SendTcpEth.of_run send with
        | refused => exact .inl rfl
        | sent _ emitted => exact emit_tcp_eth emitted
      cases sent <;> cases Library.ok_inj ran <;> exact first.trans next
  · have first : LookupsLeft i.stack mid := by cases PrepareTcpIp.of_run prepared <;> exact .inl rfl
    cases step with
    | None | Retry => cases Library.ok_inj ran; exact first
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      cases StackEffect.Iface.TurnBackTcp.of_run turned with
      | full => exact first
      | sent _ _ emitted => cases emitted; exact first
    | Emit =>
      obtain ⟨⟨sent, last, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      have next : LookupsLeft mid last := by
        cases SendTcpIp.of_run send with
        | refused => exact .inl rfl
        | sent _ emitted => exact emit_tcp_ip emitted
      cases sent <;> cases Library.ok_inj ran <;> exact first.trans next

theorem udp_step_lookups_left
    (ran : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp i now dev set = ok (went, i', dev', set')) :
    LookupsLeft i.stack i'.stack := by
  unfold iface.egress.InterfaceOf.udp_step at ran
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;>
    obtain ⟨⟨step, mid, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  · have first : LookupsLeft i.stack mid := by
      cases PrepareUdpEth.of_run prepared with
      | unresolved _ _ _ waits =>
        cases waits with
        | waits asks _ _ sync _ => exact (asked asks :).trans (synced sync :)
      | _ => exact .inl rfl
    cases step with
    | None | Retry => cases Library.ok_inj ran; exact first
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      cases StackEffect.Iface.TurnBackUdp.of_run turned with
      | full => exact first
      | sent _ _ emitted => cases emitted; exact first
    | Emit =>
      obtain ⟨⟨sent, last, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      have next : LookupsLeft mid last := by
        cases SendUdpEth.of_run send with
        | refused => exact .inl rfl
        | sent _ emitted => exact emit_udp_eth emitted
      cases sent <;> cases Library.ok_inj ran <;> exact first.trans next
  · have first : LookupsLeft i.stack mid := by cases PrepareUdpIp.of_run prepared <;> exact .inl rfl
    cases step with
    | None | Retry => cases Library.ok_inj ran; exact first
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      cases StackEffect.Iface.TurnBackUdp.of_run turned with
      | full => exact first
      | sent _ _ emitted => cases emitted; exact first
    | Emit =>
      obtain ⟨⟨sent, last, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      have next : LookupsLeft mid last := by
        cases SendUdpIp.of_run send with
        | refused => exact .inl rfl
        | sent _ emitted => exact emit_udp_ip emitted
      cases sent <;> cases Library.ok_inj ran <;> exact first.trans next

#print axioms tcp_step_lookups_left
#print axioms udp_step_lookups_left

end StackGlue.Poll
