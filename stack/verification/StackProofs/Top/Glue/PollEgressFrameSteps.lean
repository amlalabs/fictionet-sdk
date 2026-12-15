import StackProofs.Top.Glue.PollEgressFrameLower

/-! Unconditional preservation of `PollIfaceInvariants` (`lastNowLeMax`,
`clockMicros`, `linkDue`), `ifaceState.now`, and `ifaceState.stack.last_now`
across `InterfaceOf.tcp_step` and `InterfaceOf.udp_step`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem prepare_tcp_ip_keeps_due
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip tcpMem st t = ok (step, st', t')) (hd : StackDueOk st) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.prepare_tcp_ip at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
    | Later =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
    | Never _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩

private theorem defer_tcp_eth_keeps_due
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.defer_tcp_eth tcpMem st t now req = ok (st', t')) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.defer_tcp_eth at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨st1, hsync, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have h1 := sync_link_due_preserves hsync
  exact h1

private theorem prepare_tcp_eth_keeps_due
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth tcpMem st t = ok (step, st', t')) (hd : StackDueOk st) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.prepare_tcp_eth at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ =>
      obtain ⟨⟨st_to, l⟩, hto, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨hld, hla⟩ := send_to_keeps_due hto
      cases st_to with
      | Now _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h <;>
          (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
           exact ⟨rfl, by simpa [StackDueOk, hld, hla] using hd⟩)
      | Later =>
        obtain ⟨⟨st1, _⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have h1 := defer_tcp_eth_keeps_due tcpMem hdef
        exact h1
      | Never _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, by simpa [StackDueOk, hld, hla] using hd⟩
    | Later =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
    | Never _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩

private theorem emit_tcp_ip_keeps_due
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip tcpMem st t plan buf = ok (st', t', out')) (hd : StackDueOk st) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.emit_tcp_ip at h
  dsimp only at h
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩

private theorem emit_tcp_eth_keeps_due
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth tcpMem st t plan buf = ok (st', t', out')) (hd : StackDueOk st) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.emit_tcp_eth at h
  dsimp only at h
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨st1, _⟩, haddr, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h1 : st1.last_now = st.last_now ∧ StackDueOk st1 := by
      cases hnh : plan.link_request.next_hop with
      | V4 _ =>
        rw [hnh] at haddr
        obtain ⟨⟨_, _⟩, _, haddr⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at haddr
        obtain ⟨_, _, haddr⟩ := Library.bind_ok_inv haddr
        obtain ⟨_, _, haddr⟩ := Library.bind_ok_inv haddr
        obtain ⟨⟨_, _⟩, _, haddr⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at haddr
        obtain ⟨_, _, haddr⟩ := Library.bind_ok_inv haddr
        obtain ⟨_, _, haddr⟩ := Library.bind_ok_inv haddr
        obtain ⟨⟨_, _⟩, _, haddr⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at haddr
        obtain ⟨_, _, haddr⟩ := Library.bind_ok_inv haddr
        obtain ⟨_, _, haddr⟩ := Library.bind_ok_inv haddr
        simp only [ok.injEq, Prod.mk.injEq] at haddr; obtain ⟨rfl, -⟩ := haddr; exact ⟨rfl, hd⟩
      | V6 _ =>
        rw [hnh] at haddr
        obtain ⟨⟨_, _⟩, _, haddr⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at haddr
        obtain ⟨⟨_, _⟩, _, haddr⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at haddr
        obtain ⟨st2, hsync, haddr⟩ := Library.bind_ok_inv haddr
        simp only [ok.injEq, Prod.mk.injEq] at haddr; obtain ⟨rfl, -⟩ := haddr
        have hSync := sync_link_due_preserves hsync
        exact hSync
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact h1
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact h1
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩

/-- Every returned `InterfaceOf.tcp_step` preserves `PollIfaceInvariants`, `now`,
and `stack.last_now` unconditionally. -/
theorem tcp_step_keeps_iface_invariants (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set'))
    (hInv : PollIfaceInvariants s) :
    PollIfaceInvariants s' ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  have mkInv : ∀ (st' : Stack R MB),
      st'.last_now = s.stack.last_now → StackDueOk st' →
      PollIfaceInvariants { s with stack := st' } ∧
      ({ s with stack := st' } : iface.InterfaceOf R MB).now = s.now ∧
      ({ s with stack := st' } : iface.InterfaceOf R MB).stack.last_now = s.stack.last_now :=
    fun st' hn hd =>
      ⟨⟨by dsimp only; rw [hn]; exact hInv.lastNowLeMax,
        by dsimp only; rw [hn]; exact hInv.clockMicros, hd⟩, rfl, hn⟩
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hn1, hd1⟩ := prepare_tcp_ip_keeps_due tcp.fictionet_layer_tcpmemoryMemoryInst hprep hInv.linkDue
    cases tis with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact mkInv st1 hn1 hd1
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_tcp_ip at hsend
      obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend
      simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact mkInv st1 hn1 hd1)
      | some _ =>
        obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend
        obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        obtain ⟨hn2, hd2⟩ := emit_tcp_ip_keeps_due tcp.fictionet_layer_tcpmemoryMemoryInst hemit hd1
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step
           exact mkInv st3 (hn2.trans hn1) hd2)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hn1, hd1⟩ := prepare_tcp_eth_keeps_due tcp.fictionet_layer_tcpmemoryMemoryInst hprep hInv.linkDue
    cases tes with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact mkInv st1 hn1 hd1
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_tcp_eth at hsend
      obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend
      simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact mkInv st1 hn1 hd1)
      | some _ =>
        obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend
        obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        obtain ⟨hn2, hd2⟩ := emit_tcp_eth_keeps_due tcp.fictionet_layer_tcpmemoryMemoryInst hemit hd1
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step
           exact mkInv st3 (hn2.trans hn1) hd2)

private theorem prepare_udp_ip_keeps_due
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpIpStep}
    (h : tx.Stack.prepare_udp_ip udpMem st u = ok (step, st', u')) (hd : StackDueOk st) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.prepare_udp_ip at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
    | Later =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
    | Never _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩

private theorem prepare_udp_unresolved_eth_keeps_due
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.prepare_udp_unresolved_eth udpMem st u now req = ok (st', u')) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.prepare_udp_unresolved_eth at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨st1, hsync, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
  have h1 := sync_link_due_preserves hsync
  exact h1

private theorem prepare_udp_eth_keeps_due
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth udpMem st u = ok (step, st', u')) (hd : StackDueOk st) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.prepare_udp_eth at h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
  | some _ =>
    unfold tx.Stack.prepare_udp_eth_unit at h
    obtain ⟨⟨sending, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    cases sending with
    | Now _ =>
      obtain ⟨⟨st_to, l⟩, hto, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨hld, hla⟩ := send_to_keeps_due hto
      cases st_to with
      | Now _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h <;>
          (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
           exact ⟨rfl, by simpa [StackDueOk, hld, hla] using hd⟩)
      | Later =>
        obtain ⟨⟨st1, _⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have h1 := prepare_udp_unresolved_eth_keeps_due udpMem hdef
        exact h1
      | Never _ =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, by simpa [StackDueOk, hld, hla] using hd⟩
    | Later =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩
    | Never _ =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, hd⟩

private theorem emit_udp_ip_keeps_due
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_udp_ip udpMem st u plan buf = ok (st', u', out')) (hd : StackDueOk st) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.emit_udp_ip at h
  dsimp only at h
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩

private theorem emit_udp_eth_keeps_due
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_udp_eth udpMem st u plan buf = ok (st', u', out')) (hd : StackDueOk st) :
    st'.last_now = st.last_now ∧ StackDueOk st' := by
  unfold tx.Stack.emit_udp_eth at h
  dsimp only at h
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨l, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, b⟩, hb, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨st1, hsync, h⟩ := Library.bind_ok_inv h
    have h1 : st1.last_now = st.last_now ∧ StackDueOk st1 := by
      cases hnh : plan.link_request.next_hop with
      | V4 a =>
        rw [hnh] at hb
        simp only [ok.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, rfl⟩ := hb
        simp only [Bool.false_eq_true, ↓reduceIte] at hsync
        cases Library.ok_inj hsync
        obtain ⟨hld, hla⟩ := wrap_resolved_v4_keeps_due hnh hwrap
        exact ⟨rfl, by simpa [StackDueOk, hld, hla] using hd⟩
      | V6 _ =>
        rw [hnh] at hb
        simp only [ok.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, rfl⟩ := hb
        simp only [↓reduceIte] at hsync
        have hSync := sync_link_due_preserves hsync
        exact hSync
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact h1
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact h1
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, hd⟩

/-- Every returned `InterfaceOf.udp_step` preserves `PollIfaceInvariants`, `now`,
and `stack.last_now` unconditionally. -/
theorem udp_step_keeps_iface_invariants (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set'))
    (hInv : PollIfaceInvariants s) :
    PollIfaceInvariants s' ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  have mkInv : ∀ (st' : Stack R MB),
      st'.last_now = s.stack.last_now → StackDueOk st' →
      PollIfaceInvariants { s with stack := st' } ∧
      ({ s with stack := st' } : iface.InterfaceOf R MB).now = s.now ∧
      ({ s with stack := st' } : iface.InterfaceOf R MB).stack.last_now = s.stack.last_now :=
    fun st' hn hd =>
      ⟨⟨by dsimp only; rw [hn]; exact hInv.lastNowLeMax,
        by dsimp only; rw [hn]; exact hInv.clockMicros, hd⟩, rfl, hn⟩
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hn1, hd1⟩ := prepare_udp_ip_keeps_due udp.fictionet_layer_udpmemoryMemoryInst hprep hInv.linkDue
    cases uis with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact mkInv st1 hn1 hd1
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_udp_ip at hsend
      obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend
      simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact mkInv st1 hn1 hd1)
      | some _ =>
        obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend
        obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        obtain ⟨hn2, hd2⟩ := emit_udp_ip_keeps_due udp.fictionet_layer_udpmemoryMemoryInst hemit hd1
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step
           exact mkInv st3 (hn2.trans hn1) hd2)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hn1, hd1⟩ := prepare_udp_eth_keeps_due udp.fictionet_layer_udpmemoryMemoryInst hprep hInv.linkDue
    cases ues with
    | None | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact mkInv st1 hn1 hd1
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      unfold iface.egress.InterfaceOf.send_udp_eth at hsend
      obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend
      simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact mkInv st1 hn1 hd1)
      | some _ =>
        obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend
        obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend
        simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
        obtain ⟨hn2, hd2⟩ := emit_udp_eth_keeps_due udp.fictionet_layer_udpmemoryMemoryInst hemit hd1
        split at step <;>
          (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step
           exact mkInv st3 (hn2.trans hn1) hd2)

#print axioms tcp_step_keeps_iface_invariants
#print axioms udp_step_keeps_iface_invariants

end StackGlue.Poll
