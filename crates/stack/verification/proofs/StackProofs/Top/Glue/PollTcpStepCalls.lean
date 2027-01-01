import StackProofs.Top.Glue.PollEgressFrameLower
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Effect.Iface.Stayed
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
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h:ident)

local macro "pop2 " h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h:ident; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Calls at one clock, tracking whether a preparation precedes the next use of a segment. -/
inductive TcpEgressCalls (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (now : U64) (first : fictionet_layer_tcp.Tcp TM B G C O) (initiallyPrepared : Bool) :
    fictionet_layer_tcp.Tcp TM B G C O → Bool → Prop
  | nil : TcpEgressCalls mem now first initiallyPrepared first initiallyPrepared
  | prepared {host last header ready} (before : TcpEgressCalls mem now first initiallyPrepared host ready)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem
        host now = ok (header, last)) : TcpEgressCalls mem now first initiallyPrepared last true
  | deferred {host last} (before : TcpEgressCalls mem now first initiallyPrepared host true)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem
        host now = ok last) : TcpEgressCalls mem now first initiallyPrepared last false
  | unsent {host last why} (before : TcpEgressCalls mem now first initiallyPrepared host true)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem
        host now why = ok last) : TcpEgressCalls mem now first initiallyPrepared last false
  | waiting {host last hop} (before : TcpEgressCalls mem now first initiallyPrepared host true)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
        mem host hop = ok last) : TcpEgressCalls mem now first initiallyPrepared last true
  | emitted {host last out out'} (before : TcpEgressCalls mem now first initiallyPrepared host true)
      (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem
        host now out = ok (last, out')) : TcpEgressCalls mem now first initiallyPrepared last false

variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O}

theorem TcpEgressCalls.trans {now : U64} {a b c : fictionet_layer_tcp.Tcp TM B G C O} {x y z : Bool}
    (first : TcpEgressCalls mem now a x b y) (second : TcpEgressCalls mem now b y c z) :
    TcpEgressCalls mem now a x c z := by
  induction second with
  | nil => exact first
  | prepared _ run ih => exact ih.prepared run
  | deferred _ run ih => exact ih.deferred run
  | unsent _ run ih => exact ih.unsent run
  | waiting _ run ih => exact ih.waiting run
  | emitted _ run ih => exact ih.emitted run

theorem prepare_tcp_ip_calls
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip lm.mem im.mem mem st t = ok (step, st', t')) :
    TcpEgressCalls mem st.last_now t false t' (match step with | .Retry => false | _ => true) := by
  cases StackEffect.Tx.PrepareTcpIp.of_run h with
  | idle offered | emit offered _ _ | inside offered _ _ => exact TcpEgressCalls.nil.prepared offered
  | later offered _ _ deferred => exact (TcpEgressCalls.nil.prepared offered).deferred deferred
  | never offered _ unsent => exact (TcpEgressCalls.nil.prepared offered).unsent unsent

theorem defer_tcp_eth_calls
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.defer_tcp_eth lm.mem im.mem mem st t now req = ok (st', t')) :
    TcpEgressCalls mem now t true t' false := by
  cases StackEffect.Tx.DeferTcpEth.of_run h with
  | @waits _ _ hop _ _ _ _ _ named _ deferred =>
    cases hop with
    | none => cases Library.ok_inj named; exact TcpEgressCalls.nil.deferred deferred
    | some _ => exact (TcpEgressCalls.nil.waiting named).deferred deferred

theorem prepare_tcp_eth_calls
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth lm.mem im.mem mem st t = ok (step, st', t')) :
    TcpEgressCalls mem st.last_now t false t' (match step with | .Retry => false | _ => true) := by
  cases StackEffect.Tx.PrepareTcpEth.of_run h with
  | idle offered | emit offered _ _ _ _ | inside offered _ _ => exact TcpEgressCalls.nil.prepared offered
  | unresolved offered _ _ waits => exact (TcpEgressCalls.nil.prepared offered).trans (defer_tcp_eth_calls waits.run)
  | refused offered _ _ _ unsent | never offered _ unsent =>
    exact (TcpEgressCalls.nil.prepared offered).unsent unsent
  | later offered _ _ deferred => exact (TcpEgressCalls.nil.prepared offered).deferred deferred

/-- `emit_tcp_ip` leaves TCP's host, or TCP wrote its segment. -/
theorem emit_tcp_ip_host_at
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip lm.mem im.mem mem st t plan buf = ok (st', t', out')) :
    t' = t ∨ ∃ out written, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem
      t st.last_now out = ok (t', written) := by
  unfold tx.Stack.emit_tcp_ip at h; dsimp only at h; split at h
  · pop2 h; split at h
    · pop2 h; obtain ⟨⟨t1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact .inr ⟨_, _, hemit⟩
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .inl rfl
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .inl rfl

theorem emit_tcp_ip_host
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip lm.mem im.mem mem st t plan buf = ok (st', t', out')) :
    t' = t ∨ ∃ now out written, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem
      t now out = ok (t', written) :=
  (emit_tcp_ip_host_at h).imp_right fun ⟨out, written, run⟩ => ⟨_, out, written, run⟩

theorem emit_tcp_ip_calls
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip lm.mem im.mem mem st t plan buf = ok (st', t', out')) :
    ∃ ready, TcpEgressCalls mem st.last_now t true t' ready := by
  obtain rfl | ⟨_, _, run⟩ := emit_tcp_ip_host_at h
  · exact ⟨_, .nil⟩
  · exact ⟨_, .emitted .nil run⟩

/-- `emit_tcp_eth` leaves TCP's host, or TCP wrote its segment. -/
theorem emit_tcp_eth_host_at
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth lm.mem im.mem mem st t plan buf = ok (st', t', out')) :
    t' = t ∨ ∃ out written, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem
      t st.last_now out = ok (t', written) := by
  unfold tx.Stack.emit_tcp_eth at h; dsimp only at h; split at h
  · pop2 h; pop2 h; obtain ⟨⟨t1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h; pop2 h; split at h
    · pop2 h; pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact .inr ⟨_, _, hemit⟩
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact .inr ⟨_, _, hemit⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .inl rfl

theorem emit_tcp_eth_host
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth lm.mem im.mem mem st t plan buf = ok (st', t', out')) :
    t' = t ∨ ∃ now out written, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem
      t now out = ok (t', written) :=
  (emit_tcp_eth_host_at h).imp_right fun ⟨out, written, run⟩ => ⟨_, out, written, run⟩

theorem emit_tcp_eth_calls
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth lm.mem im.mem mem st t plan buf = ok (st', t', out')) :
    ∃ ready, TcpEgressCalls mem st.last_now t true t' ready := by
  obtain rfl | ⟨_, _, run⟩ := emit_tcp_eth_host_at h
  · exact ⟨_, .nil⟩
  · exact ⟨_, .emitted .nil run⟩

end StackGlue.Poll
