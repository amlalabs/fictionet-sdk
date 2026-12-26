import StackProofs.Top.Glue.PollEgressFrameSteps
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Effect.Tx.DeferTcpEth
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendTcpIp

/-! # The calls one TCP step of egress makes of the TCP layer

`InterfaceOf.tcp_step` prepares a segment, asks the layers below for its headers, and writes it to
the device, or tells the TCP layer that it must wait or cannot be sent. `TcpEgressCalls` is the
sequence of its layer calls, so a fact each of them keeps is kept by the step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h:ident)

local macro "pop2 " h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h:ident; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The host `last` is left by egress calls of the layer from `first` on. -/
inductive TcpEgressCalls (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (first : fictionet_layer_tcp.Tcp TM B G C O) : fictionet_layer_tcp.Tcp TM B G C O → Prop
  | nil : TcpEgressCalls mem first first
  | prepared {host last now header} (before : TcpEgressCalls mem first host)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem
        host now = ok (header, last)) : TcpEgressCalls mem first last
  | deferred {host last now} (before : TcpEgressCalls mem first host)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem
        host now = ok last) : TcpEgressCalls mem first last
  | unsent {host last now why} (before : TcpEgressCalls mem first host)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem
        host now why = ok last) : TcpEgressCalls mem first last
  | waiting {host last hop} (before : TcpEgressCalls mem first host)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
        mem host hop = ok last) : TcpEgressCalls mem first last
  | emitted {host last now out out'} (before : TcpEgressCalls mem first host)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
        host now out = ok (last, out')) : TcpEgressCalls mem first last

variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O}

theorem TcpEgressCalls.trans {a b c : fictionet_layer_tcp.Tcp TM B G C O} (first : TcpEgressCalls mem a b)
    (second : TcpEgressCalls mem b c) : TcpEgressCalls mem a c := by
  induction second with
  | nil => exact first
  | prepared _ run ih => exact ih.prepared run
  | deferred _ run ih => exact ih.deferred run
  | unsent _ run ih => exact ih.unsent run
  | waiting _ run ih => exact ih.waiting run
  | emitted _ run ih => exact ih.emitted run

theorem prepare_tcp_ip_calls
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip mem st t = ok (step, st', t')) :
    TcpEgressCalls mem t t' := by
  cases StackEffect.Tx.PrepareTcpIp.of_run h with
  | idle offered | emit offered _ _ => exact TcpEgressCalls.nil.prepared offered
  | later offered _ _ deferred => exact (TcpEgressCalls.nil.prepared offered).deferred deferred
  | never offered _ unsent => exact (TcpEgressCalls.nil.prepared offered).unsent unsent

theorem defer_tcp_eth_calls
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.defer_tcp_eth mem st t now req = ok (st', t')) :
    TcpEgressCalls mem t t' := by
  cases StackEffect.Tx.DeferTcpEth.of_run h with
  | @waits _ _ hop _ _ _ _ _ named _ deferred =>
    cases hop with
    | none => cases Library.ok_inj named; exact TcpEgressCalls.nil.deferred deferred
    | some _ => exact (TcpEgressCalls.nil.waiting named).deferred deferred

theorem prepare_tcp_eth_calls
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth mem st t = ok (step, st', t')) :
    TcpEgressCalls mem t t' := by
  cases StackEffect.Tx.PrepareTcpEth.of_run h with
  | idle offered | emit offered _ _ _ _ => exact TcpEgressCalls.nil.prepared offered
  | unresolved offered _ _ waits => exact (TcpEgressCalls.nil.prepared offered).trans (defer_tcp_eth_calls waits.run)
  | refused offered _ _ _ unsent | never offered _ unsent =>
    exact (TcpEgressCalls.nil.prepared offered).unsent unsent
  | later offered _ _ deferred => exact (TcpEgressCalls.nil.prepared offered).deferred deferred

/-- `emit_tcp_ip` leaves TCP's host, or TCP wrote its segment. -/
theorem emit_tcp_ip_host
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip mem st t plan buf = ok (st', t', out')) :
    t' = t ∨ ∃ now out written, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
      t now out = ok (t', written) := by
  unfold tx.Stack.emit_tcp_ip at h; dsimp only at h; split at h
  · pop2 h; split at h
    · pop2 h; obtain ⟨⟨t1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact .inr ⟨_, _, _, hemit⟩
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .inl rfl
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .inl rfl

theorem emit_tcp_ip_calls
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip mem st t plan buf = ok (st', t', out')) :
    TcpEgressCalls mem t t' := by
  obtain rfl | ⟨_, _, _, run⟩ := emit_tcp_ip_host h
  · exact .nil
  · exact .emitted .nil run

/-- `emit_tcp_eth` leaves TCP's host, or TCP wrote its segment. -/
theorem emit_tcp_eth_host
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth mem st t plan buf = ok (st', t', out')) :
    t' = t ∨ ∃ now out written, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
      t now out = ok (t', written) := by
  unfold tx.Stack.emit_tcp_eth at h; dsimp only at h; split at h
  · pop2 h; pop2 h; obtain ⟨⟨t1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h; pop2 h; split at h
    · pop2 h; pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact .inr ⟨_, _, _, hemit⟩
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact .inr ⟨_, _, _, hemit⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .inl rfl

theorem emit_tcp_eth_calls
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth mem st t plan buf = ok (st', t', out')) :
    TcpEgressCalls mem t t' := by
  obtain rfl | ⟨_, _, _, run⟩ := emit_tcp_eth_host h
  · exact .nil
  · exact .emitted .nil run

/-- `send_tcp_ip` leaves UDP, whether the device gave a buffer or not. -/
theorem send_tcp_ip_calls
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {ts : time.Instant} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_tcp_ip driver tcp udp st set plan ts dev =
      ok (sent, st', set', dev')) :
    TcpEgressCalls tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host set'.tcp.host ∧ set'.udp = set.udp := by
  cases StackEffect.Tx.SendTcpIp.of_run h with
  | refused _ => exact ⟨.nil, rfl⟩
  | sent _ emitted _ => exact ⟨emit_tcp_ip_calls emitted, rfl⟩

/-- `send_tcp_eth` leaves UDP, whether the device gave a buffer or not. -/
theorem send_tcp_eth_calls
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {st st' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {ts : time.Instant} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_tcp_eth driver tcp udp st set plan ts dev =
      ok (sent, st', set', dev')) :
    TcpEgressCalls tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host set'.tcp.host ∧ set'.udp = set.udp := by
  cases StackEffect.Tx.SendTcpEth.of_run h with
  | refused _ => exact ⟨.nil, rfl⟩
  | sent _ emitted _ => exact ⟨emit_tcp_eth_calls emitted, rfl⟩

/-- One TCP step of egress is calls of the TCP layer; UDP is left. -/
theorem tcp_step_calls (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    TcpEgressCalls tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host set'.tcp.host ∧ set'.udp = set.udp := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have h1 := prepare_tcp_ip_calls hprep
    cases tis with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨h1, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨h2t, h2u⟩ := send_tcp_ip_calls driver tcp udp hsend
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step
         exact ⟨h1.trans h2t, h2u⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have h1 := prepare_tcp_eth_calls hprep
    cases tes with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact ⟨h1, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨h2t, h2u⟩ := send_tcp_eth_calls driver tcp udp hsend
      split at step <;>
        (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step
         exact ⟨h1.trans h2t, h2u⟩)

end StackGlue.Poll
