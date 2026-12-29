import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEndWakeSweep
import StackProofs.Top.Glue.PollReplyReoffer
import StackProofs.Top.Glue.Settles
import StackProofs.Top.Glue.PollTcpStepCalls
import TcpLayer.Top.Calls.ReplyHead

/-! # The reply of a resumed TCP step waits on the same request -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp (Owed send_of_owed)
open TcpLayerNoHangs (FirstOwed)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m n : PublicModel p} {mid s : stackOn! p.link p.R p.MB}
  {host prepared after : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- What a later step prepares is behind the first reply, or still waits as that one does. -/
private theorem Settles.selected_reply_waits (settled : Settles mid s)
    (before : LowerAt m (unlimitedStack mid)) (here : LowerAt n (unlimitedStack s))
    (oldTime : IpRoutesNow mid) (time : IpRoutesNow s)
    {head : Owed} (first : FirstOwed Mem host head) {len : Usize}
    {request : fictionet_interface_datagrams.IpSend U32 Unit}
    (wire : head.wire_len = ok len) (asks : send_of_owed head len = ok request)
    (short : request.payload.val ≤ 32)
    (source : match request.destination with
      | .V4 _ => ∃ src, request.source = .V4 src ∧ core.num.U32.from_be_bytes src ≠ 0#u32
      | .V6 _ => ∃ src, request.source = .V6 src ∧ core.num.U128.from_be_bytes src ≠ 0#u128)
    (waits : ReplyWaitsBelow mid request)
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {log h}
    (rel : TcpTop.TcpRel Mem p.storage.tcpLayer config key cookieKey deviceMtu host log h)
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (offer : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Mem host s.last_now = ok (some unit, prepared)) :
    TcpTop.OffersBehindFirst Mem prepared ∨ ReplyWaitsBelow s unit.requested := by
  refine (rel.offers_first_or_behind offer first).imp_right fun ⟨length, sends⟩ => ?_
  obtain rfl := Library.ok_inj (wire.symm.trans length)
  rw [Library.ok_inj (sends.symm.trans asks)]
  exact before.reoffer_waiting_reply here oldTime time settled.clock settled.hops settled.six
    settled.family settled.later short source waits

/-- Ethernet preparation keeps the head and can plan a device write only for another segment. -/
private theorem prepare_eth_keeps_reply_head {head : Owed} (first : FirstOwed Mem host head)
    {out step} (run : StackEffect.Tx.PrepareTcpEth Mem s host step out after)
    (wait : ∀ {unit prepared}, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Mem host s.last_now = ok (some unit, prepared) →
      TcpTop.OffersBehindFirst Mem prepared ∨ ReplyWaitsBelow s unit.requested)
    (beforeCeiling : ∀ {unit prepared}, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Mem host s.last_now = ok (some unit, prepared) → prepared.prepared = .Reset →
      max prepared.clock.val s.last_now.val < U64.max - 1) :
    FirstOwed Mem after head ∧ (∀ plan, step = .Emit plan → TcpTop.OffersBehindFirst Mem after) := by
  let laws := p.storage.tcpLayer
  cases run with
  | idle offer => exact ⟨TcpTop.prepare_keeps_reply_head laws offer first, fun _ => nofun⟩
  | emit offered ready sent _ _ =>
    refine ⟨TcpTop.prepare_keeps_reply_head laws offered first, fun _ _ => ?_⟩
    refine (wait offered).resolve_right fun waits => ?_
    rcases waits.fast_header with ipWait | ⟨_, _, ipReady, pending⟩
    · cases Library.ok_inj (ready.symm.trans ipWait)
    · have same := layer.Sending.Now.inj (Library.ok_inj (ipReady.symm.trans ready))
      cases same
      obtain ⟨_, _, _, linkReady⟩ := LinkLayerTop.send_to_prepared sent
      cases (Library.ok_pair_inj (pending.symm.trans linkReady)).1
  | later offered _ _ deferred =>
    exact ⟨TcpTop.deferred_keeps_reply_head (beforeCeiling offered) deferred
      (TcpTop.prepare_keeps_reply_head laws offered first), fun _ => nofun⟩
  | unresolved offered _ _ defer =>
    have head := TcpTop.prepare_keeps_reply_head laws offered first
    have early := beforeCeiling offered
    cases defer with
    | @waits _ _ hop _ _ _ _ _ named _ deferred =>
      cases hop with
      | none =>
        obtain rfl := Library.ok_inj named
        exact ⟨TcpTop.deferred_keeps_reply_head early deferred head, fun _ => nofun⟩
      | some hop =>
        rcases TcpEffect.waiting_v6_effect Mem named with rfl | ⟨_, _, _, _, rfl⟩ <;>
          refine ⟨TcpTop.deferred_keeps_reply_head ?_ deferred ?_, fun _ => nofun⟩ <;>
          first | exact early | exact head
  | refused offered ready sent _ unsent =>
    refine ⟨TcpTop.unsent_keeps_reply_head ((wait offered).resolve_right fun waits => ?_) unsent
      (TcpTop.prepare_keeps_reply_head laws offered first), fun _ => nofun⟩
    rcases waits.fast_header with ipWait | ⟨_, _, ipReady, pending⟩
    · cases Library.ok_inj (ready.symm.trans ipWait)
    · have same := layer.Sending.Now.inj (Library.ok_inj (ipReady.symm.trans ready))
      cases same
      have linkRefused := (LinkLayerTop.send_to_prepared sent).2.2
      cases (Library.ok_pair_inj (pending.symm.trans linkRefused)).1
  | never offered denied unsent =>
    refine ⟨TcpTop.unsent_keeps_reply_head ((wait offered).resolve_right fun waits => ?_) unsent
      (TcpTop.prepare_keeps_reply_head laws offered first), fun _ => nofun⟩
    rcases waits.fast_header with ipWait | ⟨_, _, ipReady, _⟩
    · cases Library.ok_inj (denied.symm.trans ipWait)
    · cases Library.ok_inj (denied.symm.trans ipReady)

/-- A native Ethernet TCP step cannot take the first reply when its prepared request still waits. -/
private theorem tcp_step_keeps_reply_head_eth {before after : p.State} {now : time.Instant} {went : iface.Went}
    {head : Owed} (first : FirstOwed Mem before.sockets.tcp.host head)
    (wait : ∀ {unit prepared}, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      Mem before.sockets.tcp.host before.ifaceState.stack.last_now = ok (some unit, prepared) →
      TcpTop.OffersBehindFirst Mem prepared ∨ ReplyWaitsBelow before.ifaceState.stack unit.requested)
    (beforeCeiling : ∀ {unit prepared},
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        Mem before.sockets.tcp.host before.ifaceState.stack.last_now = ok (some unit, prepared) →
      prepared.prepared = .Reset → max prepared.clock.val before.ifaceState.stack.last_now.val < U64.max - 1)
    (run : iface.egress.InterfaceOf.tcp_step false p.link.mem p.driver p.tcp p.udp before.ifaceState now before.dev before.sockets =
      ok (went, after.toTuple)) : FirstOwed Mem after.sockets.tcp.host head := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨⟨step, stack, host⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨first, other⟩ :=
    prepare_eth_keeps_reply_head (p := p) first (StackEffect.Tx.PrepareTcpEth.of_run prepared) wait beforeCeiling
  cases step with
  | None | Retry =>
    cases after
    cases Library.ok_inj run
    exact first
  | Emit plan =>
    obtain ⟨⟨_, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have kept := StackEffect.Tx.SendTcpEth.of_run send
    split at run <;> cases after <;> cases Library.ok_inj run <;>
      cases kept with
      | refused _ => exact first
      | sent _ emitted _ =>
        rcases emit_tcp_eth_host emitted with rfl | ⟨_, _, _, written⟩
        · exact first
        · exact TcpTop.emit_keeps_reply_head (other plan rfl) written first

/-- While the lower layers remain settled, an Ethernet TCP step keeps the first waiting reply. -/
theorem Settles.tcp_step_keeps_waiting_reply
    {state next : p.State} {now : time.Instant} {went : iface.Went}
    (settled : Settles mid state.ifaceState.stack)
    (before : LowerAt m (unlimitedStack mid)) (here : LowerAt n (unlimitedStack state.ifaceState.stack))
    (oldTime : IpRoutesNow mid) (time : IpRoutesNow state.ifaceState.stack)
    {head : Owed} (first : FirstOwed Mem state.sockets.tcp.host head)
    {len : Usize} {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (wire : head.wire_len = ok len) (asks : send_of_owed head len = ok rq) (short : rq.payload.val ≤ 32)
    (source : match rq.destination with
      | .V4 _ => ∃ src, rq.source = .V4 src ∧ core.num.U32.from_be_bytes src ≠ 0#u32
      | .V6 _ => ∃ src, rq.source = .V6 src ∧ core.num.U128.from_be_bytes src ≠ 0#u128)
    (waits : ReplyWaitsBelow mid rq)
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {log h}
    (rel : TcpTop.TcpRel Mem p.storage.tcpLayer config key cookieKey deviceMtu state.sockets.tcp.host log h)
    (early : max state.sockets.tcp.host.clock.val state.ifaceState.stack.last_now.val < U64.max - 1)
    (run : iface.egress.InterfaceOf.tcp_step false p.link.mem p.driver p.tcp p.udp state.ifaceState now state.dev state.sockets =
      ok (went, next.toTuple)) : FirstOwed Mem next.sockets.tcp.host head := by
  refine tcp_step_keeps_reply_head_eth first (fun offer => ?_) (fun offer reset => ?_) run
  · exact settled.selected_reply_waits before here oldTime time first wire asks short source waits rel offer
  · obtain ⟨_, _, _, _, bound⟩ := rel.prepare_reply offer reset
    exact (max_le bound (Nat.le_max_right _ _)).trans_lt early

/-- The end of a poll that sends may add a reply at the tail and keeps the first reply. -/
theorem sweep_keeps_reply_head {head : Owed} {before after : p.Sockets} {swept : Bool} {now : U64}
    (run : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp before now = ok (swept, after))
    (first : FirstOwed Mem before.tcp.host head) : FirstOwed Mem after.tcp.host head :=
  (end_egress_poll_keeps (I := fun host => FirstOwed Mem host head)
    (fun _ first pull => TcpTop.pull_keeps_reply_head p.storage.tcpLayer pull first)
    (fun first settle => TcpTop.settle_keeps_reply_head p.storage.tcpLayer settle first) run first).1

end StackGlue.Poll
