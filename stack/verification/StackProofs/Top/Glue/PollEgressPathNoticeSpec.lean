import StackProofs.Top.Glue.PollEgressPathNoticeTcp
import StackProofs.Top.Glue.PollEgressFrameSteps
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollEntryPrefixPullRuns

/-! Unconditional preservation of the TCP and UDP `too_big` path-notice options
across native stack egress prepare, defer, refuse, emit, TX-denial, single-step
`InterfaceOf.tcp_step` / `InterfaceOf.udp_step`, and retry-drain operations.

IP and link transmission refusals update connection MSS, retry/deferral, or
UDP `send_error` fields rather than writing a transport PMTU lesson (`too_big`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h:ident)

local macro "pop2 " h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h:ident; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-! ## Section 1: TCP stack egress and `InterfaceOf.tcp_step` -/

theorem prepare_tcp_ip_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip tcpMem st t = ok (step, st', t')) :
    t'.too_big = t.too_big := by
  unfold tx.Stack.prepare_tcp_ip at h
  obtain ⟨⟨o, t1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have h1 := tcp_prepare_keeps_too_big tcpMem hprep
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ => pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
    | Later =>
      pop h; obtain ⟨t2, hdef, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact (tcp_deferred_keeps_too_big tcpMem hdef).trans h1
    | Never _ =>
      obtain ⟨t2, huns, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact (tcp_unsent_keeps_too_big tcpMem huns).trans h1

theorem defer_tcp_eth_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.defer_tcp_eth tcpMem st t now req = ok (st', t')) :
    t'.too_big = t.too_big := by
  unfold tx.Stack.defer_tcp_eth at h
  pop h; obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨t1, hw, h⟩ := Library.bind_ok_inv h
  have h1 : t1.too_big = t.too_big := by
    cases o with
    | none => cases Library.ok_inj hw; rfl
    | some _ => exact tcp_waiting_for_v6_keeps_too_big tcpMem hw
  pop h; obtain ⟨t2, hdef, h⟩ := Library.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
  exact (tcp_deferred_keeps_too_big tcpMem hdef).trans h1

theorem prepare_tcp_eth_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth tcpMem st t = ok (step, st', t')) :
    t'.too_big = t.too_big := by
  unfold tx.Stack.prepare_tcp_eth at h
  obtain ⟨⟨o, t1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have h1 := tcp_prepare_keeps_too_big tcpMem hprep
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ =>
      obtain ⟨⟨st_to, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases st_to with
      | Now _ =>
        pop h; pop h
        split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1)
      | Later =>
        obtain ⟨⟨_, t2⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact (defer_tcp_eth_keeps_too_big tcpMem hdef).trans h1
      | Never _ =>
        pop h; obtain ⟨t2, huns, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
        exact (tcp_unsent_keeps_too_big tcpMem huns).trans h1
    | Later =>
      pop h; obtain ⟨t2, hdef, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact (tcp_deferred_keeps_too_big tcpMem hdef).trans h1
    | Never _ =>
      obtain ⟨t2, huns, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact (tcp_unsent_keeps_too_big tcpMem huns).trans h1

theorem emit_tcp_ip_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip tcpMem st t plan buf = ok (st', t', out')) :
    t'.too_big = t.too_big := by
  unfold tx.Stack.emit_tcp_ip at h; dsimp only at h; split at h
  · pop2 h; split at h
    · pop2 h; obtain ⟨⟨t1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact tcp_emit_keeps_too_big tcpMem hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl

theorem emit_tcp_eth_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth tcpMem st t plan buf = ok (st', t', out')) :
    t'.too_big = t.too_big := by
  unfold tx.Stack.emit_tcp_eth at h; dsimp only at h; split at h
  · pop2 h; pop2 h; obtain ⟨⟨t1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h; pop2 h; split at h
    · pop2 h; pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact tcp_emit_keeps_too_big tcpMem hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact tcp_emit_keeps_too_big tcpMem hemit
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl

/-- Bare-IP `send_tcp_ip` preserves `tcp.host.too_big` and leaves `udp` untouched
on both TX grant (`sent = true`) and TX denial (`sent = false`). -/
theorem send_tcp_ip_keeps_too_big
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {ts : time.Instant} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_tcp_ip driver tcp udp st set plan ts dev =
      ok (sent, st', set', dev')) :
    set'.tcp.host.too_big = set.tcp.host.too_big ∧ set'.udp = set.udp := by
  unfold iface.egress.InterfaceOf.send_tcp_ip at h
  obtain ⟨⟨obuf, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases obuf with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | some _ =>
    obtain ⟨⟨_, t', _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop h
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl, -⟩ := h
    exact ⟨emit_tcp_ip_keeps_too_big tcp.fictionet_layer_tcpmemoryMemoryInst hemit, rfl⟩

/-- Ethernet `send_tcp_eth` preserves `tcp.host.too_big` and leaves `udp` untouched
on both TX grant (`sent = true`) and TX denial (`sent = false`). -/
theorem send_tcp_eth_keeps_too_big
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {ts : time.Instant} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_tcp_eth driver tcp udp st set plan ts dev =
      ok (sent, st', set', dev')) :
    set'.tcp.host.too_big = set.tcp.host.too_big ∧ set'.udp = set.udp := by
  unfold iface.egress.InterfaceOf.send_tcp_eth at h
  obtain ⟨⟨obuf, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases obuf with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | some _ =>
    obtain ⟨⟨_, t', _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop h
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl, -⟩ := h
    exact ⟨emit_tcp_eth_keeps_too_big tcp.fictionet_layer_tcpmemoryMemoryInst hemit, rfl⟩

/-- Every returned `InterfaceOf.tcp_step` preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem tcp_step_keeps_too_big (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    set'.tcp.host.too_big = set.tcp.host.too_big ∧ set'.udp.udp.too_big = set.udp.udp.too_big := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have h1 := prepare_tcp_ip_keeps_too_big tcp.fictionet_layer_tcpmemoryMemoryInst hprep
    cases tis with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨h1, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨h2t, h2u⟩ := send_tcp_ip_keeps_too_big driver tcp udp hsend
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step
         exact ⟨h2t.trans h1, congrArg (fun u => u.udp.too_big) h2u⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have h1 := prepare_tcp_eth_keeps_too_big tcp.fictionet_layer_tcpmemoryMemoryInst hprep
    cases tes with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨h1, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨h2t, h2u⟩ := send_tcp_eth_keeps_too_big driver tcp udp hsend
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step
         exact ⟨h2t.trans h1, congrArg (fun u => u.udp.too_big) h2u⟩)

/-! ## Section 2: UDP layer egress operations -/

private theorem udp_next_sender_maybe_deferred_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64} {atOpt : Option Usize}
    (h : fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now = ok (atOpt, u')) :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at h
  split at h
  · obtain ⟨_, hcd, h⟩ := Library.bind_ok_inv h
    pop h; cases (Library.ok_pair_inj h).2
    unfold fictionet_layer_udp.Udp.clear_deferred at hcd
    pop hcd; pop hcd; rw [← Library.ok_inj hcd]
  · pop h; cases (Library.ok_pair_inj h).2; rfl

private theorem udp_prepare_unspecified_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {at_ : Usize} {m : fictionet_layer_udp.Meta}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (h : fictionet_layer_udp.Udp.prepare_unspecified mem u at_ m = ok (o, u')) :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.prepare_unspecified at h
  pop h; split at h
  · pop h; pop h; cases (Library.ok_pair_inj h).2; rfl
  · cases (Library.ok_pair_inj h).2; rfl

/-- `Udp.prepare` preserves `too_big` unconditionally. -/
theorem udp_prepare_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem u now = ok (o, u')) :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at h
  cases hse : u.send_error with
  | some _ => simp only [hse] at h; cases (Library.ok_pair_inj h).2; rfl
  | none =>
    simp only [hse] at h
    obtain ⟨⟨u1, atOpt⟩, hsel, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have htb1 : u1.too_big = u.too_big := by
      split at hsel
      · pop hsel; cases (Library.ok_pair_inj hsel).1; rfl
      · obtain ⟨⟨_, u2⟩, hmd, hsel⟩ := Library.bind_ok_inv hsel
        simp only [Std.uncurry_apply_pair] at hsel
        cases (Library.ok_pair_inj hsel).1
        exact udp_next_sender_maybe_deferred_keeps_too_big mem hmd
    cases atOpt with
    | none => cases (Library.ok_pair_inj h).2; exact htb1
    | some _ =>
      obtain ⟨mo, _, h⟩ := Library.bind_ok_inv h
      cases mo with
      | none => cases (Library.ok_pair_inj h).2; exact htb1
      | some _ =>
        pop h; split at h
        · exact (udp_prepare_unspecified_keeps_too_big mem h).trans htb1
        · pop h; split at h
          · pop h; pop h; pop h; cases (Library.ok_pair_inj h).2; exact htb1
          · cases (Library.ok_pair_inj h).2; exact htb1

/-- `Udp.emit` preserves `too_big` unconditionally. -/
theorem udp_emit_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64} {buf out : Slice U8}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      mem u now buf = ok (u', out)) :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at h
  pop h; obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => cases (Library.ok_pair_inj h).1; rfl
  | some _ =>
    obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
    cases o1 with
    | none => cases (Library.ok_pair_inj h).1; rfl
    | some _ =>
      pop h; split at h
      · cases (Library.ok_pair_inj h).1; rfl
      · pop h; pop h; pop h; pop2 h; pop h; pop h; pop h; cases (Library.ok_pair_inj h).1; rfl

/-- `Udp.deferred` preserves `too_big` unconditionally. -/
theorem udp_deferred_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      mem u now = ok u') :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    fictionet_layer_udp.Udp.deferred_chosen at h
  pop h; split at h
  · pop2 h; pop h; pop h; split at h <;> (cases Library.ok_inj h; rfl)
  · cases Library.ok_inj h; rfl

/-- `Udp.waiting_for_v6` preserves `too_big` unconditionally. -/
theorem udp_waiting_for_v6_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {hop : U64}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
      mem u hop = ok u') :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => dsimp only at h; cases Library.ok_inj h; rfl
  | some _ => dsimp only at h; split at h <;> (cases Library.ok_inj h; rfl)

private theorem udp_refuse_local_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {at_ : Usize}
    (h : fictionet_layer_udp.Udp.refuse mem u at_ = ok u') :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.refuse at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Library.ok_inj h; rfl
  | some _ => pop h; cases Library.ok_inj h; rfl

/-- `Udp.unsent` records the transmission refusal in `send_error` (not `too_big`),
preserving `too_big` unconditionally on every native refusal branch. -/
theorem udp_unsent_records_send_error_keeps_too_big
    (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      mem u now why = ok u') :
    u'.send_error = some why ∧ u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at h
  obtain ⟨u1, href, h⟩ := Library.bind_ok_inv h
  have htb := udp_refuse_local_keeps_too_big mem href
  pop h; cases Library.ok_inj h
  exact ⟨rfl, htb⟩

/-! ## Section 3: UDP stack egress, `InterfaceOf.udp_step`, and retry drain -/

theorem prepare_udp_ip_keeps_too_big
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpIpStep}
    (h : tx.Stack.prepare_udp_ip udpMem st u = ok (step, st', u')) :
    u'.too_big = u.too_big := by
  unfold tx.Stack.prepare_udp_ip at h
  obtain ⟨⟨o, u1⟩, hprep, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have h1 := udp_prepare_keeps_too_big udpMem hprep
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ => pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
    | Later =>
      pop h; obtain ⟨u2, hdef, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact (udp_deferred_keeps_too_big udpMem hdef).trans h1
    | Never _ =>
      obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact (udp_unsent_records_send_error_keeps_too_big udpMem huns).2.trans h1

theorem prepare_udp_unresolved_eth_keeps_too_big
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.prepare_udp_unresolved_eth udpMem st u now req = ok (st', u')) :
    u'.too_big = u.too_big := by
  unfold tx.Stack.prepare_udp_unresolved_eth at h
  pop h; obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨u1, hw, h⟩ := Library.bind_ok_inv h
  have h1 : u1.too_big = u.too_big := by
    cases o with
    | none => cases Library.ok_inj hw; rfl
    | some _ => exact udp_waiting_for_v6_keeps_too_big udpMem hw
  pop h; obtain ⟨u2, hdef, h⟩ := Library.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
  exact (udp_deferred_keeps_too_big udpMem hdef).trans h1

theorem prepare_udp_eth_keeps_too_big
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth udpMem st u = ok (step, st', u')) :
    u'.too_big = u.too_big := by
  unfold tx.Stack.prepare_udp_eth at h
  obtain ⟨⟨o, u1⟩, hprep, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have h1 := udp_prepare_keeps_too_big udpMem hprep
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
  | some _ =>
    unfold tx.Stack.prepare_udp_eth_unit at h
    obtain ⟨⟨sending, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    cases sending with
    | Now _ =>
      obtain ⟨⟨st_to, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      cases st_to with
      | Now _ =>
        pop h; pop h
        split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1)
      | Later =>
        obtain ⟨⟨_, u2⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact (prepare_udp_unresolved_eth_keeps_too_big udpMem hdef).trans h1
      | Never _ =>
        pop h; obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
        exact (udp_unsent_records_send_error_keeps_too_big udpMem huns).2.trans h1
    | Later =>
      pop h; obtain ⟨u2, hdef, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact (udp_deferred_keeps_too_big udpMem hdef).trans h1
    | Never _ =>
      obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact (udp_unsent_records_send_error_keeps_too_big udpMem huns).2.trans h1

theorem emit_udp_ip_keeps_too_big
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_udp_ip udpMem st u plan buf = ok (st', u', out')) :
    u'.too_big = u.too_big := by
  unfold tx.Stack.emit_udp_ip at h; dsimp only at h; split at h
  · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
    exact udp_emit_keeps_too_big udpMem hemit
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl

theorem emit_udp_eth_keeps_too_big
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_udp_eth udpMem st u plan buf = ok (st', u', out')) :
    u'.too_big = u.too_big := by
  unfold tx.Stack.emit_udp_eth at h; dsimp only at h; split at h
  · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h; pop2 h; pop2 h; pop2 h; pop h
    split at h
    · pop2 h; pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact udp_emit_keeps_too_big udpMem hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact udp_emit_keeps_too_big udpMem hemit
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl

/-- Bare-IP `send_udp_ip` preserves `udp.udp.too_big` and leaves `tcp` untouched
on both TX grant (`sent = true`) and TX denial (`sent = false`). -/
theorem send_udp_ip_keeps_too_big
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {ts : time.Instant} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_udp_ip driver tcp udp st set plan ts dev =
      ok (sent, st', set', dev')) :
    set'.tcp = set.tcp ∧ set'.udp.udp.too_big = set.udp.udp.too_big := by
  unfold iface.egress.InterfaceOf.send_udp_ip at h
  obtain ⟨⟨obuf, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases obuf with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | some _ =>
    obtain ⟨⟨_, u', _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop h
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl, -⟩ := h
    exact ⟨rfl, emit_udp_ip_keeps_too_big udp.fictionet_layer_udpmemoryMemoryInst hemit⟩

/-- Ethernet `send_udp_eth` preserves `udp.udp.too_big` and leaves `tcp` untouched
on both TX grant (`sent = true`) and TX denial (`sent = false`). -/
theorem send_udp_eth_keeps_too_big
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {ts : time.Instant} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_udp_eth driver tcp udp st set plan ts dev =
      ok (sent, st', set', dev')) :
    set'.tcp = set.tcp ∧ set'.udp.udp.too_big = set.udp.udp.too_big := by
  unfold iface.egress.InterfaceOf.send_udp_eth at h
  obtain ⟨⟨obuf, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  cases obuf with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | some _ =>
    obtain ⟨⟨_, u', _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop h
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl, -⟩ := h
    exact ⟨rfl, emit_udp_eth_keeps_too_big udp.fictionet_layer_udpmemoryMemoryInst hemit⟩

/-- Every returned `InterfaceOf.udp_step` preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem udp_step_keeps_too_big (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    set'.tcp.host.too_big = set.tcp.host.too_big ∧ set'.udp.udp.too_big = set.udp.udp.too_big := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have h1 := prepare_udp_ip_keeps_too_big udp.fictionet_layer_udpmemoryMemoryInst hprep
    cases uis with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, h1⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨h2t, h2u⟩ := send_udp_ip_keeps_too_big driver tcp udp hsend
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step
         exact ⟨congrArg (fun t => t.host.too_big) h2t, h2u.trans h1⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have h1 := prepare_udp_eth_keeps_too_big udp.fictionet_layer_udpmemoryMemoryInst hprep
    cases ues with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨rfl, h1⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨h2t, h2u⟩ := send_udp_eth_keeps_too_big driver tcp udp hsend
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step
         exact ⟨congrArg (fun t => t.host.too_big) h2t, h2u.trans h1⟩)

/-- Draining UDP socket reports (`UdpSockets.pull_all`, including `send_error`
and unfit-datagram cleanup) preserves `too_big` unconditionally. -/
theorem udp_pull_all_keeps_too_big
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {tick : U64}
    (h : sockets.udp.UdpSockets.pull_all udp before tick = ok after) :
    after.udp.too_big = before.udp.too_big :=
  (udp_pull_all_to_run udp h).2

/-- The retry-resume pre-pull preserves both `tcp.host.too_big` and
`udp.udp.too_big` unconditionally. -/
theorem pullAfterRetry_keeps_too_big
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (h : pullAfterRetry udp start = ok ready) :
    ready.tcp.host.too_big = start.sockets.tcp.host.too_big ∧
    ready.udp.udp.too_big = start.sockets.udp.udp.too_big := by
  unfold pullAfterRetry at h
  obtain ⟨tcpFirst, _, h⟩ := Library.bind_ok_inv h
  cases tcpFirst with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Library.ok_inj h; exact ⟨rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h; pop h
    obtain ⟨_, hpull, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact ⟨rfl, udp_pull_all_keeps_too_big udp hpull⟩

#print axioms prepare_tcp_ip_keeps_too_big
#print axioms defer_tcp_eth_keeps_too_big
#print axioms prepare_tcp_eth_keeps_too_big
#print axioms emit_tcp_ip_keeps_too_big
#print axioms emit_tcp_eth_keeps_too_big
#print axioms send_tcp_ip_keeps_too_big
#print axioms send_tcp_eth_keeps_too_big
#print axioms tcp_step_keeps_too_big
#print axioms udp_prepare_keeps_too_big
#print axioms udp_emit_keeps_too_big
#print axioms udp_deferred_keeps_too_big
#print axioms udp_waiting_for_v6_keeps_too_big
#print axioms udp_unsent_records_send_error_keeps_too_big
#print axioms prepare_udp_ip_keeps_too_big
#print axioms prepare_udp_unresolved_eth_keeps_too_big
#print axioms prepare_udp_eth_keeps_too_big
#print axioms emit_udp_ip_keeps_too_big
#print axioms emit_udp_eth_keeps_too_big
#print axioms send_udp_ip_keeps_too_big
#print axioms send_udp_eth_keeps_too_big
#print axioms udp_step_keeps_too_big
#print axioms udp_pull_all_keeps_too_big
#print axioms pullAfterRetry_keeps_too_big

end StackGlue.Poll
