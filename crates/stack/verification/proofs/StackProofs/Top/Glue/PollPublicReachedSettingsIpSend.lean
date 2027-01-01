import IpLayer.Top.HostWrap
import StackProofs.Top.Glue.PollPublicReachedSettingsIpReceive
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Effect.Iface.Stayed
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.DeferTcpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! # Every send step keeps what every IP call keeps -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {im : IpMemory} {P : StackEffect.StackIp im → Prop} {D TM UM TE UE B G C O U P' Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P' Rows Addr

/-- What every call for the link keeps, or the segment stayed inside. -/
theorem tcp_step_ip_property (keep : IpAskKeeper P) (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P' Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    IpKept P s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed ∨
      went = .Sent ∧ StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set' := by
  have hDefer : ∀ {a b : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {n req},
      tx.Stack.defer_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst a t n req = ok (b, t') →
      b.ip = a.ip := by
    intro a b t t' n req hd
    cases StackEffect.Tx.DeferTcpEth.of_run hd with
    | waits asks _ _ hsync _ =>
      exact (sync_link_due_keeps_ip_state hsync).trans (congrArg Stack.ip (StackEffect.Tx.ask_frame asks) :)
  have hPrepIp : ∀ {a b : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {st},
      tx.Stack.prepare_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst a t = ok (st, b, t') →
      IpKept P a.ip b.ip := by
    intro a b t t' st hp
    cases StackEffect.Tx.PrepareTcpIp.of_run hp with
    | idle | emit | never | inside => exact IpKept.refl _
    | later _ _ asked _ => exact keep.want asked
  have hPrepEth : ∀ {a b : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {st},
      tx.Stack.prepare_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst a t = ok (st, b, t') →
      IpKept P a.ip b.ip := by
    intro a b t t' st hp
    cases StackEffect.Tx.PrepareTcpEth.of_run hp with
    | idle | emit | refused | never | inside => exact IpKept.refl _
    | unresolved _ _ _ hdef =>
      rw [hDefer hdef.run]
      exact IpKept.refl _
    | later _ _ hw _ => exact keep.want hw
  have hEmitIp : ∀ {a b : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {plan buf out'},
      tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst a t plan buf = ok (b, t', out') →
      IpKept P a.ip b.ip := by
    intro a b t t' plan buf out' he
    unfold tx.Stack.emit_tcp_ip at he; dsimp only at he
    split at he
    · pop2 he; split at he
      · pop2 he; pop2 he; pop2 he
        obtain ⟨⟨_, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he; exact keep.wrap (IpLayerTop.wrap_of_bare hwrap)
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact IpKept.refl _
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact IpKept.refl _
  have hEmitEth : ∀ {a b : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {plan buf out'},
      tx.Stack.emit_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst a t plan buf = ok (b, t', out') →
      IpKept P a.ip b.ip := by
    intro a b t t' plan buf out' he
    unfold tx.Stack.emit_tcp_eth at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he; pop2 he
      obtain ⟨⟨ip1, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair] at he
      have hw := keep.wrap (IpLayerTop.wrap_of_bare hwrap)
      obtain ⟨⟨st1, _⟩, haddr, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair] at he
      have hst1Ip : st1.ip = { a.ip with host := ip1 } := by
        cases hnh : plan.link_request.next_hop with
        | V4 _ =>
          rw [hnh] at haddr; pop2 haddr; pop haddr; pop haddr; pop2 haddr; pop haddr; pop haddr
          pop2 haddr; pop haddr; pop haddr; cases (Library.ok_pair_inj haddr).1; rfl
        | V6 _ =>
          rw [hnh] at haddr; pop2 haddr; pop2 haddr
          obtain ⟨_, hsync, haddr⟩ := Library.bind_ok_inv haddr
          cases (Library.ok_pair_inj haddr).1; exact sync_link_due_keeps_ip_state hsync
      split at he
      · pop2 he; pop he; cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
      · cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
    · cases (Library.ok_pair_inj he).1; exact IpKept.refl _
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepIp hprep
    cases tis with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr1, rfl, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨-, rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩
      · exact .inl ⟨hr1, rfl, rfl⟩
      · exact .inr ⟨rfl, .of_prepare_ip hprep turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendTcpIp.of_run hsend with
      | refused _ =>
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr1, rfl, rfl⟩)
      | sent _ hemit _ =>
        have hr2 := hr1.trans (hEmitIp hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr2, rfl, rfl⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepEth hprep
    cases tes with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr1, rfl, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨-, rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩
      · exact .inl ⟨hr1, rfl, rfl⟩
      · exact .inr ⟨rfl, .of_prepare_eth hprep turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendTcpEth.of_run hsend with
      | refused _ =>
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr1, rfl, rfl⟩)
      | sent _ hemit _ =>
        have hr2 := hr1.trans (hEmitEth hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr2, rfl, rfl⟩)

theorem tcp_step_keeps_ip_property (keep : IpSendKeeper P) (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P' Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    IpKept P s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  obtain kept | ⟨-, stayed⟩ := tcp_step_ip_property keep.toIpAskKeeper isIp driver tcp udp step
  · exact kept
  · cases stayed with
    | mk _ _ _ _ back => exact ⟨back.keeps_ip keep.inside, by cases back; rfl, by cases back; rfl⟩

/-- What every call for the link keeps, or the datagram stayed inside. -/
theorem udp_step_ip_property (keep : IpAskKeeper P) (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P' Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    IpKept P s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed ∨
      went = .Sent ∧ StackEffect.Iface.UdpStayed tcp udp s set .Sent s' set' := by
  have hUnres : ∀ {a b : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {n req},
      tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst a u n req = ok (b, u') →
      b.ip = a.ip := by
    intro a b u u' n req hd
    cases StackEffect.Tx.DeferUdpEth.of_run hd with
    | waits asks _ _ hsync _ =>
      exact (sync_link_due_keeps_ip_state hsync).trans (congrArg Stack.ip (StackEffect.Tx.ask_frame asks) :)
  have hPrepIp : ∀ {a b : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {st},
      tx.Stack.prepare_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst a u = ok (st, b, u') →
      IpKept P a.ip b.ip := by
    intro a b u u' st hp
    cases StackEffect.Tx.PrepareUdpIp.of_run hp with
    | idle | emit | never | inside => exact IpKept.refl _
    | later _ _ asked _ => exact keep.want asked
  have hPrepEth : ∀ {a b : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {st},
      tx.Stack.prepare_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst a u = ok (st, b, u') →
      IpKept P a.ip b.ip := by
    intro a b u u' st hp
    cases StackEffect.Tx.PrepareUdpEth.of_run hp with
    | idle | never | inside => exact IpKept.refl _
    | emit _ header | refused _ header => rw [ip_header_keeps_ip header]; exact IpKept.refl _
    | unresolved _ header _ waits =>
      rw [hUnres waits.run, ip_header_keeps_ip header]
      exact IpKept.refl _
    | later _ _ asked _ => exact keep.want asked
  have hEmitIp : ∀ {a b : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {plan buf out'},
      tx.Stack.emit_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst a u plan buf = ok (b, u', out') →
      IpKept P a.ip b.ip := by
    intro a b u u' plan buf out' he
    unfold tx.Stack.emit_udp_ip at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he
      obtain ⟨⟨_, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he; exact keep.wrap hwrap
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact IpKept.refl _
  have hEmitEth : ∀ {a b : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {plan buf out'},
      tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst a u plan buf = ok (b, u', out') →
      IpKept P a.ip b.ip := by
    intro a b u u' plan buf out' he
    unfold tx.Stack.emit_udp_eth at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he
      obtain ⟨⟨ip1, _⟩, hwrap, he⟩ := Library.bind_ok_inv he; simp only [Std.uncurry_apply_pair] at he
      have hw := keep.wrap hwrap
      pop2 he; pop2 he
      obtain ⟨⟨_, _⟩, hb, he⟩ := Library.bind_ok_inv he; simp only [Std.uncurry_apply_pair] at he
      obtain ⟨st1, hst1, he⟩ := Library.bind_ok_inv he
      have hst1Ip : st1.ip = ip1 := by
        cases hnh : plan.link_request.next_hop with
        | V4 _ =>
          rw [hnh] at hb; cases (Library.ok_pair_inj hb).2
          simp only [Bool.false_eq_true, ↓reduceIte] at hst1; cases Library.ok_inj hst1; rfl
        | V6 _ =>
          rw [hnh] at hb; cases (Library.ok_pair_inj hb).2
          simp only [↓reduceIte] at hst1; exact sync_link_due_keeps_ip_state hst1
      split at he
      · pop2 he; pop he; cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
      · cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
    · cases (Library.ok_pair_inj he).1; exact IpKept.refl _
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepIp hprep
    cases uis with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr1, rfl, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨-, rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩
      · exact .inl ⟨hr1, rfl, rfl⟩
      · exact .inr ⟨rfl, .of_prepare_ip hprep turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendUdpIp.of_run hsend with
      | refused _ =>
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr1, rfl, rfl⟩)
      | sent _ hemit _ =>
        have hr2 := hr1.trans (hEmitIp hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr2, rfl, rfl⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepEth hprep
    cases ues with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr1, rfl, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨-, rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩
      · exact .inl ⟨hr1, rfl, rfl⟩
      · exact .inr ⟨rfl, .of_prepare_eth hprep turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendUdpEth.of_run hsend with
      | refused _ =>
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr1, rfl, rfl⟩)
      | sent _ hemit _ =>
        have hr2 := hr1.trans (hEmitEth hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact .inl ⟨hr2, rfl, rfl⟩)

theorem udp_step_keeps_ip_property (keep : IpSendKeeper P) (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P' Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    IpKept P s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  obtain kept | ⟨-, stayed⟩ := udp_step_ip_property keep.toIpAskKeeper isIp driver tcp udp step
  · exact kept
  · cases stayed with
    | mk _ _ _ _ back => exact ⟨back.keeps_ip keep.inside, by cases back; rfl, by cases back; rfl⟩

end StackGlue.Poll
