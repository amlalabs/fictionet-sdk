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
open StackEffect.Tx

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type} {a b s s' : Stack R MB}

abbrev LookupsStayPutOff (a b : Stack R MB) : Prop := a.lookups = .PutOff → b.lookups = .PutOff

private theorem asked {now request} (ran : ask a now request = ok b) : LookupsStayPutOff a b := by
  rcases ask_ran ran with ⟨_, -, rfl⟩ | rfl
  · exact id
  · exact fun _ => rfl

private theorem synced (ran : Stack.sync_link_due a = ok b) : LookupsStayPutOff a b := by
  rw [StackEffect.sync_link_due_run] at ran
  cases Library.ok_inj ran
  exact id

local macro "pop" run:ident : tactic => `(tactic| obtain ⟨_, _, $run⟩ := Library.bind_ok_inv $run)

local macro "pop2" run:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $run⟩ := Library.bind_ok_inv $run; simp only [Std.uncurry_apply_pair] at $run:ident))

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {driver : device.Device D} {now : time.Instant} {dev dev' : D}
  {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

private theorem emit_tcp_ip {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst s host plan out = ok (s', host', out')) :
    LookupsStayPutOff s s' := by
  unfold tx.Stack.emit_tcp_ip at ran; dsimp only at ran
  split at ran
  · pop2 ran
    split at ran
    · pop2 ran; pop2 ran; pop2 ran; pop2 ran; cases (Library.ok_pair_inj ran).1; exact id
    · cases (Library.ok_pair_inj ran).1; exact id
  · cases (Library.ok_pair_inj ran).1; exact id

private theorem emit_tcp_eth {host host' plan out out'}
    (ran : tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst s host plan out = ok (s', host', out')) :
    LookupsStayPutOff s s' := by
  unfold tx.Stack.emit_tcp_eth at ran; dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran
    obtain ⟨⟨mid, _⟩, addressed, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have kept : LookupsStayPutOff s mid := by
      cases family : plan.link_request.next_hop with
      | V4 =>
        rw [family] at addressed; pop2 addressed; pop addressed; pop addressed; pop2 addressed; pop addressed
        pop addressed; pop2 addressed; pop addressed; pop addressed
        cases (Library.ok_pair_inj addressed).1; exact id
      | V6 =>
        rw [family] at addressed; pop2 addressed; pop2 addressed
        obtain ⟨_, sync, addressed⟩ := Library.bind_ok_inv addressed
        cases (Library.ok_pair_inj addressed).1; exact (synced sync :)
    split at ran
    · pop2 ran; pop ran; cases (Library.ok_pair_inj ran).1; exact kept
    · cases (Library.ok_pair_inj ran).1; exact kept
  · cases (Library.ok_pair_inj ran).1; exact id

private theorem emit_udp_ip {host host' plan out out'}
    (ran : tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst s host plan out = ok (s', host', out')) :
    LookupsStayPutOff s s' := by
  unfold tx.Stack.emit_udp_ip at ran; dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; cases (Library.ok_pair_inj ran).1; exact id
  · cases (Library.ok_pair_inj ran).1; exact id

private theorem emit_udp_eth {host host' plan out out'}
    (ran : tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst s host plan out = ok (s', host', out')) :
    LookupsStayPutOff s s' := by
  unfold tx.Stack.emit_udp_eth at ran; dsimp only at ran
  split at ran
  · pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran; pop2 ran
    obtain ⟨⟨_, v6⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨mid, turned, ran⟩ := Library.bind_ok_inv ran
    have kept : LookupsStayPutOff s mid := by
      cases v6 <;> simp only [Bool.false_eq_true, ↓reduceIte] at turned
      · cases Library.ok_inj turned; exact id
      · exact (synced turned :)
    split at ran
    · pop2 ran; pop ran; cases (Library.ok_pair_inj ran).1; exact kept
    · cases (Library.ok_pair_inj ran).1; exact kept
  · cases (Library.ok_pair_inj ran).1; exact id

variable {isIp : Bool} {i i' : iface.InterfaceOf R MB} {went : iface.Went}

theorem tcp_step_lookups_stay_put_off
    (ran : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp i now dev set = ok (went, i', dev', set')) :
    LookupsStayPutOff i.stack i'.stack := by
  unfold iface.egress.InterfaceOf.tcp_step at ran
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;>
    obtain ⟨⟨step, mid, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  · have first : LookupsStayPutOff i.stack mid := by
      cases PrepareTcpEth.of_run prepared with
      | unresolved _ _ _ waits =>
        cases waits with
        | waits asks _ _ sync _ => exact fun off => (synced sync :) ((asked asks :) off)
      | _ => exact id
    cases step with
    | None | Retry => cases Library.ok_inj ran; exact first
    | Emit =>
      obtain ⟨⟨sent, last, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      have next : LookupsStayPutOff mid last := by
        cases SendTcpEth.of_run send with
        | refused => exact id
        | sent _ emitted => exact emit_tcp_eth emitted
      cases sent <;> cases Library.ok_inj ran <;> exact next ∘ first
  · have first : LookupsStayPutOff i.stack mid := by cases PrepareTcpIp.of_run prepared <;> exact id
    cases step with
    | None | Retry => cases Library.ok_inj ran; exact first
    | Emit =>
      obtain ⟨⟨sent, last, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      have next : LookupsStayPutOff mid last := by
        cases SendTcpIp.of_run send with
        | refused => exact id
        | sent _ emitted => exact emit_tcp_ip emitted
      cases sent <;> cases Library.ok_inj ran <;> exact next ∘ first

theorem udp_step_lookups_stay_put_off
    (ran : iface.egress.InterfaceOf.udp_step isIp driver tcp udp i now dev set = ok (went, i', dev', set')) :
    LookupsStayPutOff i.stack i'.stack := by
  unfold iface.egress.InterfaceOf.udp_step at ran
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;>
    obtain ⟨⟨step, mid, _⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  · have first : LookupsStayPutOff i.stack mid := by
      cases PrepareUdpEth.of_run prepared with
      | unresolved _ _ _ waits =>
        cases waits with
        | waits asks _ _ sync _ => exact fun off => (synced sync :) ((asked asks :) off)
      | _ => exact id
    cases step with
    | None | Retry => cases Library.ok_inj ran; exact first
    | Emit =>
      obtain ⟨⟨sent, last, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      have next : LookupsStayPutOff mid last := by
        cases SendUdpEth.of_run send with
        | refused => exact id
        | sent _ emitted => exact emit_udp_eth emitted
      cases sent <;> cases Library.ok_inj ran <;> exact next ∘ first
  · have first : LookupsStayPutOff i.stack mid := by cases PrepareUdpIp.of_run prepared <;> exact id
    cases step with
    | None | Retry => cases Library.ok_inj ran; exact first
    | Emit =>
      obtain ⟨⟨sent, last, _, _⟩, send, ran⟩ := Library.bind_ok_inv ran
      have next : LookupsStayPutOff mid last := by
        cases SendUdpIp.of_run send with
        | refused => exact id
        | sent _ emitted => exact emit_udp_ip emitted
      cases sent <;> cases Library.ok_inj ran <;> exact next ∘ first

#print axioms tcp_step_lookups_stay_put_off
#print axioms udp_step_lookups_stay_put_off

end StackGlue.Poll
