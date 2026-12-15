import StackProofs.Top.Glue.PollRankTcpCore
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollEgressState
import FictionetStack.Groups.iface_egress_lent

/-! # Same-clock TCP egress rank across native steps and turns

Lifts `PollRankTcpCore`'s `tcpEgressWork` bounds through `prepare_tcp_{ip,eth}`,
`send_tcp_{ip,eth}`, `InterfaceOf.tcp_step`, and `InterfaceOf.tcp_turn`, and
proves that UDP turns and `pullAfterRetry` leave `sockets.tcp` unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open TcpLayerTopInv (TcpStorageLaws tcpTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section Helpers

private theorem usize_add_le_and_sub {a b c : Usize} (h : a + b = ok c) :
    a ≤ c ∧ c.val - a.val = b.val := by
  have heq := UScalar.add_equiv a b
  rw [h] at heq
  have hval : c.val = a.val + b.val := heq.2.1
  exact ⟨by scalar_tac, by omega⟩

private theorem lent_some_le {D : Type} {driver : device.Device D} {dev : D}
    {ts : time.Instant} {len : Usize} {buf : Slice U8} {back : Option (Slice U8) → D}
    (h : iface.egress.lent driver dev ts len = ok (some buf, back)) :
    len ≤ buf.len := by
  unfold iface.egress.lent at h
  obtain ⟨⟨o, tback⟩, _, rest⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at rest
  cases o with
  | none => cases (Prod.mk.inj (Library.ok_inj rest)).1
  | some b =>
    dsimp only [] at rest
    split at rest
    · rename_i hge
      have hb : b = buf := Option.some.inj (Prod.mk.inj (Library.ok_inj rest)).1
      subst hb
      exact hge
    · cases (Prod.mk.inj (Library.ok_inj rest)).1

private theorem slice_range_to_len {buf sub : Slice U8} {e : Usize} {back : Slice U8 → Slice U8}
    (hle : e ≤ buf.len)
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      buf { «end» := e } = ok (sub, back)) :
    sub.len = e := by
  have hle' : e.val ≤ buf.length := by
    have hval : (Slice.len buf).val = buf.length := by simp [Slice.len, Slice.length]
    exact hval ▸ hle
  obtain ⟨head, _, headRun, headVal, _⟩ := Machines.Calls.index_to_mut buf e hle'
  have eq : sub = head := congrArg Prod.fst (Library.ok_inj (h.symm.trans headRun))
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val, eq, Slice.length, headVal]
  simp only [List.slice, List.length_take, List.length_drop, Nat.sub_zero]
  change min e.val buf.length = e.val
  omega

private theorem slice_range_len {buf sub : Slice U8} {a b : Usize} {back : Slice U8 → Slice U8}
    (hab : a ≤ b) (hb : b ≤ buf.len)
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
      buf { start := a, «end» := b } = ok (sub, back)) :
    sub.length = b.val - a.val := by
  have hba : a.val ≤ b.val := hab
  have hbl : b.val ≤ buf.length := by
    have hval : (Slice.len buf).val = buf.length := by simp [Slice.len, Slice.length]
    exact hval ▸ hb
  obtain ⟨range, _, rangeRun, rangeVal, _⟩ :=
    Machines.Calls.index_range_mut buf a b ⟨hba, hbl⟩
  have eq : sub = range := congrArg Prod.fst (Library.ok_inj (h.symm.trans rangeRun))
  change sub.val.length = b.val - a.val
  rw [eq, rangeVal]
  simp only [List.slice, List.length_take, List.length_drop]
  change min (b.val - a.val) (buf.length - a.val) = b.val - a.val
  omega

private theorem sync_link_due_last_now {R MB : Usize} {s s' : Stack R MB}
    (h : Stack.sync_link_due s = ok s') : s'.last_now = s.last_now := by
  unfold Stack.sync_link_due at h
  split at h <;> (obtain rfl := Library.ok_inj h; rfl)

private theorem emit_tcp_eth_tail_last_now {R MB : Usize} {TM B G C O : Type}
    {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {s s' : Stack R MB} {tcp tcp' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out : Slice U8}
    (hLinkLe : fictionet_layer_link.HEADER ≤ plan.hdr_len)
    (hHdrLe : plan.hdr_len ≤ plan.total)
    (hTotLe : plan.total ≤ plan.frame_len)
    (hFrameLe : plan.frame_len ≤ buf.len)
    (hEmit : tx.Stack.emit_tcp_eth mem s tcp plan buf = ok (s', tcp', out)) :
    ∃ payload body,
      payload.length = plan.total.val - plan.hdr_len.val ∧
      (tcpTakes mem).LayerInst.emit tcp s.last_now payload = ok (tcp', body) ∧
      s'.last_now = s.last_now := by
  unfold tx.Stack.emit_tcp_eth at hEmit
  dsimp only [] at hEmit
  have hBounds : ((((fictionet_layer_link.HEADER <= plan.hdr_len) && (plan.hdr_len <= plan.total)) &&
      (plan.total <= plan.frame_len)) && (plan.frame_len <= Slice.len buf)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hLinkLe, hHdrLe⟩, hTotLe⟩, hFrameLe⟩
  simp only [hBounds, ↓reduceIte] at hEmit
  obtain ⟨⟨out1, _⟩, hOut1, hEmit⟩ := Library.bind_ok_inv hEmit
  simp only [uncurry_apply_pair] at hEmit
  have hOut1Len : out1.len = plan.frame_len := slice_range_to_len hFrameLe hOut1
  obtain ⟨⟨payload, _⟩, hRange, hEmit⟩ := Library.bind_ok_inv hEmit
  simp only [uncurry_apply_pair] at hEmit
  obtain ⟨⟨tcp1, body⟩, hTcpEmit, hEmit⟩ := Library.bind_ok_inv hEmit
  simp only [uncurry_apply_pair] at hEmit
  obtain ⟨⟨_, _⟩, _, hEmit⟩ := Library.bind_ok_inv hEmit
  simp only [uncurry_apply_pair] at hEmit
  obtain ⟨⟨_, _⟩, _, hEmit⟩ := Library.bind_ok_inv hEmit
  simp only [uncurry_apply_pair] at hEmit
  obtain ⟨⟨self1, _⟩, hHop, hEmit⟩ := Library.bind_ok_inv hEmit
  simp only [uncurry_apply_pair] at hEmit
  have hSelf1Now : self1.last_now = s.last_now := by
    split at hHop
    · obtain ⟨⟨_, _⟩, _, hHop⟩ := Library.bind_ok_inv hHop
      simp only [uncurry_apply_pair] at hHop
      obtain ⟨_, _, hHop⟩ := Library.bind_ok_inv hHop
      obtain ⟨_, _, hHop⟩ := Library.bind_ok_inv hHop
      obtain ⟨⟨_, _⟩, _, hHop⟩ := Library.bind_ok_inv hHop
      simp only [uncurry_apply_pair] at hHop
      obtain ⟨_, _, hHop⟩ := Library.bind_ok_inv hHop
      obtain ⟨_, _, hHop⟩ := Library.bind_ok_inv hHop
      obtain ⟨⟨_, _⟩, _, hHop⟩ := Library.bind_ok_inv hHop
      simp only [uncurry_apply_pair] at hHop
      obtain ⟨_, _, hHop⟩ := Library.bind_ok_inv hHop
      obtain ⟨_, _, hHop⟩ := Library.bind_ok_inv hHop
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hHop)
      rfl
    · obtain ⟨⟨_, _⟩, _, hHop⟩ := Library.bind_ok_inv hHop
      simp only [uncurry_apply_pair] at hHop
      obtain ⟨⟨_, _⟩, _, hHop⟩ := Library.bind_ok_inv hHop
      simp only [uncurry_apply_pair] at hHop
      obtain ⟨selfMid, hSync, hHop⟩ := Library.bind_ok_inv hHop
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hHop)
      simpa using sync_link_due_last_now hSync
  have hFinal : s' = { self1 with turn := .Second } ∧ tcp' = tcp1 := by
    split at hEmit
    · obtain ⟨⟨_, _⟩, _, hEmit⟩ := Library.bind_ok_inv hEmit
      simp only [uncurry_apply_pair] at hEmit
      obtain ⟨_, _, hEmit⟩ := Library.bind_ok_inv hEmit
      obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hEmit)
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hEmit)
      exact ⟨rfl, rfl⟩
  refine ⟨payload, body, slice_range_len hHdrLe (hOut1Len ▸ hTotLe) hRange, ?_, ?_⟩
  · rw [hFinal.2]; exact hTcpEmit
  · rw [hFinal.1]; exact hSelf1Now

end Helpers

section TcpRank

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- Every returned `InterfaceOf.tcp_step` preserves `TcpLive`, never raises
`tcpEgressWork`, strictly lowers `tcpEgressWork` on `Sent` and `Retry`, leaves
`sockets.udp` untouched, and preserves `stack.last_now`. -/
theorem tcp_step_egressWork
    (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B G C O)
    (udpMem : sockets.UdpMemory UM UE U P Rows Addr)
    {laws : TcpStorageLaws tcpMem.fictionet_layer_tcpmemoryMemoryInst}
    {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {went : iface.Went}
    (live : TcpLive tcpMem.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey deviceMtu
      set.tcp.host)
    (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
      ok (went, s', dev', set')) :
    TcpLive tcpMem.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey deviceMtu
      set'.tcp.host ∧
    tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host ≤
      tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host ∧
    ((went = .Sent ∨ went = .Retry) →
      tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host <
        tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host) ∧
    set'.udp = set.udp ∧
    s'.stack.last_now = s.stack.last_now := by
  let mem := tcpMem.fictionet_layer_tcpmemoryMemoryInst
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases IS_IP with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨pstep, stack1, tcp1⟩, hPrep, rest⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at rest
    unfold tx.Stack.prepare_tcp_ip at hPrep
    obtain ⟨⟨o, tcpMid⟩, hTcpPrep, hPrep⟩ := Library.bind_ok_inv hPrep
    simp only [uncurry_apply_pair] at hPrep
    cases o with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
      obtain ⟨hle, hlive'⟩ := tcp_prepare_none_egressWork_le live hTcpPrep
      exact ⟨hlive', hle, (fun h => by rcases h with h | h <;> cases h), rfl, rfl⟩
    | some unit =>
      obtain ⟨ans, _, hPrep⟩ := Library.bind_ok_inv hPrep
      cases ans with
      | Now ipHdr =>
        obtain ⟨tot, hAdd, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
        obtain ⟨hleP, hliveP⟩ := tcp_prepare_some_egressWork_le live hTcpPrep
        obtain ⟨hHdrLe, hSub⟩ := usize_add_le_and_sub hAdd
        obtain ⟨⟨sent, stack2, set2, dev2⟩, hSend, rest⟩ := Library.bind_ok_inv rest
        simp only [uncurry_apply_pair] at rest
        unfold iface.egress.InterfaceOf.send_tcp_ip at hSend
        obtain ⟨⟨obuf, back⟩, hLent, hSend⟩ := Library.bind_ok_inv hSend
        simp only [uncurry_apply_pair] at hSend
        cases obuf with
        | none =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
          simp only [Bool.false_eq_true, ↓reduceIte] at rest
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
          exact ⟨hliveP, hleP, (fun h => by rcases h with h | h <;> cases h), rfl, rfl⟩
        | some buf =>
          have hTotLe : tot ≤ buf.len := lent_some_le hLent
          obtain ⟨⟨stack3, tcp3, out3⟩, hEmit, hSend⟩ := Library.bind_ok_inv hSend
          simp only [uncurry_apply_pair] at hSend
          obtain ⟨dev3, _, hSend⟩ := Library.bind_ok_inv hSend
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
          simp only [↓reduceIte] at rest
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
          unfold tx.Stack.emit_tcp_ip at hEmit
          simp only [hTotLe, ↓reduceIte] at hEmit
          obtain ⟨⟨pkt, _⟩, hPkt, hEmit⟩ := Library.bind_ok_inv hEmit
          simp only [uncurry_apply_pair] at hEmit
          have hPktLen : pkt.len = tot := slice_range_to_len hTotLe hPkt
          have hHdrPkt : ipHdr.len ≤ pkt.len := hPktLen ▸ hHdrLe
          simp only [hHdrPkt, ↓reduceIte] at hEmit
          obtain ⟨⟨payload, _⟩, hPay, hEmit⟩ := Library.bind_ok_inv hEmit
          simp only [uncurry_apply_pair] at hEmit
          obtain ⟨⟨tcp4, body⟩, hTcpEmit, hEmit⟩ := Library.bind_ok_inv hEmit
          simp only [uncurry_apply_pair] at hEmit
          obtain ⟨⟨_, _⟩, _, hEmit⟩ := Library.bind_ok_inv hEmit
          simp only [uncurry_apply_pair] at hEmit
          obtain ⟨⟨_, _⟩, _, hEmit⟩ := Library.bind_ok_inv hEmit
          simp only [uncurry_apply_pair] at hEmit
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hEmit)
          have hPayLen : payload.length = unit.len.val :=
            (slice_range_len hHdrLe (hPktLen ▸ le_refl tot) hPay).trans hSub
          obtain ⟨hlt, hlive'⟩ := tcp_emit_egressWork_lt live hTcpPrep hPayLen hTcpEmit
          exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, rfl⟩
      | Later =>
        obtain ⟨_, _, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨tcp2, hDef, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
        obtain ⟨hlt, hlive'⟩ := tcp_deferred_egressWork_lt live hTcpPrep hDef
        exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, rfl⟩
      | Never why =>
        obtain ⟨tcp2, hUnsent, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
        obtain ⟨hlt, hlive'⟩ := tcp_unsent_egressWork_lt live hTcpPrep hUnsent
        exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨pstep, stack1, tcp1⟩, hPrep, rest⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at rest
    unfold tx.Stack.prepare_tcp_eth at hPrep
    obtain ⟨⟨o, tcpMid⟩, hTcpPrep, hPrep⟩ := Library.bind_ok_inv hPrep
    simp only [uncurry_apply_pair] at hPrep
    cases o with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
      obtain ⟨hle, hlive'⟩ := tcp_prepare_none_egressWork_le live hTcpPrep
      exact ⟨hlive', hle, (fun h => by rcases h with h | h <;> cases h), rfl, rfl⟩
    | some unit =>
      obtain ⟨ans, _, hPrep⟩ := Library.bind_ok_inv hPrep
      cases ans with
      | Later =>
        obtain ⟨_, _, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨tcp2, hDef, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
        obtain ⟨hlt, hlive'⟩ := tcp_deferred_egressWork_lt live hTcpPrep hDef
        exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, rfl⟩
      | Never why =>
        obtain ⟨tcp2, hUnsent, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
        obtain ⟨hlt, hlive'⟩ := tcp_unsent_egressWork_lt live hTcpPrep hUnsent
        exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, rfl⟩
      | Now hdr =>
        obtain ⟨⟨st, l⟩, _, hPrep⟩ := Library.bind_ok_inv hPrep
        simp only [uncurry_apply_pair] at hPrep
        cases st with
        | Later =>
          obtain ⟨⟨stack2, tcp2⟩, hDefer, hPrep⟩ := Library.bind_ok_inv hPrep
          simp only [uncurry_apply_pair] at hPrep
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
          unfold tx.Stack.defer_tcp_eth at hDefer
          obtain ⟨_, _, hDefer⟩ := Library.bind_ok_inv hDefer
          obtain ⟨⟨otok, _⟩, _, hDefer⟩ := Library.bind_ok_inv hDefer
          simp only [uncurry_apply_pair] at hDefer
          obtain ⟨tcpW, hWait, hDefer⟩ := Library.bind_ok_inv hDefer
          obtain ⟨stackSync, hSync, hDefer⟩ := Library.bind_ok_inv hDefer
          obtain ⟨tcpD, hDef, hDefer⟩ := Library.bind_ok_inv hDefer
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hDefer)
          have hNow : stackSync.last_now = s.stack.last_now := by
            simpa using sync_link_due_last_now hSync
          cases otok with
          | none =>
            obtain rfl := Library.ok_inj hWait
            obtain ⟨hlt, hlive'⟩ := tcp_deferred_egressWork_lt live hTcpPrep hDef
            exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, hNow⟩
          | some hop =>
            obtain ⟨hlt, hlive'⟩ := tcp_waiting_v6_deferred_egressWork_lt live hTcpPrep hWait hDef
            exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, hNow⟩
        | Never why =>
          obtain ⟨why', _, hPrep⟩ := Library.bind_ok_inv hPrep
          obtain ⟨tcp2, hUnsent, hPrep⟩ := Library.bind_ok_inv hPrep
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
          obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
          obtain ⟨hlt, hlive'⟩ := tcp_unsent_egressWork_lt live hTcpPrep hUnsent
          exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, rfl⟩
        | Now mac =>
          obtain ⟨hdrLen, hAdd1, hPrep⟩ := Library.bind_ok_inv hPrep
          obtain ⟨tot, hAdd2, hPrep⟩ := Library.bind_ok_inv hPrep
          obtain ⟨hLinkLe, _⟩ := usize_add_le_and_sub hAdd1
          obtain ⟨hHdrLe, hSub⟩ := usize_add_le_and_sub hAdd2
          have hPlan : ∃ plan : tx.EthPlan,
              pstep = .Emit plan ∧ stack1 = { s.stack with link := l, turn := .First } ∧
              tcp1 = tcpMid ∧ plan.hdr_len = hdrLen ∧ plan.total = tot ∧
              plan.total ≤ plan.frame_len := by
            split at hPrep
            · rename_i hltMin
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, le_of_lt hltMin⟩
            · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPrep)
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, le_refl _⟩
          obtain ⟨plan, rfl, rfl, rfl, hPlanHdr, hPlanTot, hPlanFrame⟩ := hPlan
          obtain ⟨hleP, hliveP⟩ := tcp_prepare_some_egressWork_le live hTcpPrep
          obtain ⟨⟨sent, stack2, set2, dev2⟩, hSend, rest⟩ := Library.bind_ok_inv rest
          simp only [uncurry_apply_pair] at rest
          unfold iface.egress.InterfaceOf.send_tcp_eth at hSend
          obtain ⟨⟨obuf, back⟩, hLent, hSend⟩ := Library.bind_ok_inv hSend
          simp only [uncurry_apply_pair] at hSend
          cases obuf with
          | none =>
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
            simp only [Bool.false_eq_true, ↓reduceIte] at rest
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
            exact ⟨hliveP, hleP, (fun h => by rcases h with h | h <;> cases h), rfl, rfl⟩
          | some buf =>
            have hFrameLe : plan.frame_len ≤ buf.len := lent_some_le hLent
            obtain ⟨⟨stack3, tcp3, out3⟩, hEmit, hSend⟩ := Library.bind_ok_inv hSend
            simp only [uncurry_apply_pair] at hSend
            obtain ⟨dev3, _, hSend⟩ := Library.bind_ok_inv hSend
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
            simp only [↓reduceIte] at rest
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
            obtain ⟨payload, body, hPayLen, hTcpEmit, hNow⟩ :=
              emit_tcp_eth_tail_last_now (hPlanHdr ▸ hLinkLe) (hPlanHdr ▸ hPlanTot ▸ hHdrLe)
                (hPlanTot ▸ hPlanFrame) hFrameLe hEmit
            rw [hPlanHdr, hPlanTot, hSub] at hPayLen
            obtain ⟨hlt, hlive'⟩ := tcp_emit_egressWork_lt live hTcpPrep hPayLen hTcpEmit
            exact ⟨hlive', Nat.le_of_lt hlt, fun _ => hlt, rfl, hNow⟩

/-- Lifting `tcp_step_egressWork` across any finite `TcpTurnRun`. -/
theorem tcp_turn_run_egressWork
    {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B G C O}
    {udpMem : sockets.UdpMemory UM UE U P Rows Addr}
    {laws : TcpStorageLaws tcpMem.fictionet_layer_tcpmemoryMemoryInst}
    {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (live : TcpLive tcpMem.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey deviceMtu
      set.tcp.host)
    (run : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went) :
    TcpLive tcpMem.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey deviceMtu
      set'.tcp.host ∧
    tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host ≤
      tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host ∧
    ((went = .Sent ∨ went = .Retry) →
      tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host <
        tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host) ∧
    set'.udp = set.udp ∧
    s'.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ step =>
    exact tcp_step_egressWork IS_IP driver tcpMem udpMem live step
  | sentIdle step _ _ _ =>
    obtain ⟨hlive, hle, hlt, hudp, hnow⟩ := tcp_step_egressWork IS_IP driver tcpMem udpMem live step
    exact ⟨hlive, hle, (fun h => by rcases h with h | h <;> cases h), hudp, hnow⟩
  | sentYieldWake step _ _ _ _ =>
    obtain ⟨hlive, hle, hlt, hudp, hnow⟩ := tcp_step_egressWork IS_IP driver tcpMem udpMem live step
    exact ⟨hlive, hle, fun _ => hlt (Or.inl rfl), hudp, hnow⟩
  | sentMoreWake step _ _ _ _ _ ih =>
    obtain ⟨hlive1, hle1, hlt1, hudp1, hnow1⟩ := tcp_step_egressWork IS_IP driver tcpMem udpMem live step
    obtain ⟨hlive2, hle2, _, hudp2, hnow2⟩ := ih hlive1
    have hltAll := Nat.lt_of_le_of_lt hle2 (hlt1 (Or.inl rfl))
    exact ⟨hlive2, Nat.le_of_lt hltAll, fun _ => hltAll, hudp2.trans hudp1, hnow2.trans hnow1⟩
  | sentYield step _ _ =>
    obtain ⟨hlive, hle, hlt, hudp, hnow⟩ := tcp_step_egressWork IS_IP driver tcpMem udpMem live step
    exact ⟨hlive, hle, fun _ => hlt (Or.inl rfl), hudp, hnow⟩
  | sentMore step _ _ _ ih =>
    obtain ⟨hlive1, hle1, hlt1, hudp1, hnow1⟩ := tcp_step_egressWork IS_IP driver tcpMem udpMem live step
    obtain ⟨hlive2, hle2, _, hudp2, hnow2⟩ := ih hlive1
    have hltAll := Nat.lt_of_le_of_lt hle2 (hlt1 (Or.inl rfl))
    exact ⟨hlive2, Nat.le_of_lt hltAll, fun _ => hltAll, hudp2.trans hudp1, hnow2.trans hnow1⟩

/-- Every returned `InterfaceOf.tcp_turn` preserves `TcpLive`, never raises
`tcpEgressWork`, strictly lowers `tcpEgressWork` on `Sent` and `Retry`, leaves
`sockets.udp` untouched, and preserves `stack.last_now`. -/
theorem tcp_turn_egressWork
    (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B G C O)
    (udpMem : sockets.UdpMemory UM UE U P Rows Addr)
    {laws : TcpStorageLaws tcpMem.fictionet_layer_tcpmemoryMemoryInst}
    {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set setOut : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {udpMay changed changed' : Bool} {went : iface.Went}
    (live : TcpLive tcpMem.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey deviceMtu
      set.tcp.host)
    (returned : iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem s ts dev set
      udpMay changed = ok (went, s', dev', setOut, changed')) :
    TcpLive tcpMem.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey deviceMtu
      setOut.tcp.host ∧
    tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst setOut.tcp.host ≤
      tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host ∧
    ((went = .Sent ∨ went = .Retry) →
      tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst setOut.tcp.host <
        tcpEgressWork tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host) ∧
    setOut.udp = set.udp ∧
    s'.stack.last_now = s.stack.last_now := by
  obtain ⟨setMid, finalSent, tcpDone, run, done, rfl, _⟩ := tcp_turn_to_run returned
  obtain ⟨hlive, hle, hlt, hudp, hnow⟩ := tcp_turn_run_egressWork live run
  have hHostEq : tcpDone.host = setMid.tcp.host := by
    let c0 : Control := ⟨.First, .Nothing, .Nothing⟩
    exact (egress_done_frame tcpMem s' setMid c0 (joinedView s' setMid c0)
      (finalSent || wentActive went) tcpDone rfl done).1
  simpa only [hHostEq] using ⟨hlive, hle, hlt, hudp, hnow⟩

/-- `InterfaceOf.udp_step` leaves `sockets.tcp` untouched. -/
theorem udp_step_keeps_tcp
    (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B G C O)
    (udpMem : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
      ok (went, s', dev', set')) :
    set'.tcp = set.tcp := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases IS_IP with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨pstep, _, _⟩, _, rest⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at rest
    cases pstep with
    | None | Retry =>
      obtain ⟨_, _, _, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
      rfl
    | Emit plan =>
      obtain ⟨⟨sent, _, set2, _⟩, hSend, rest⟩ := Library.bind_ok_inv rest
      simp only [uncurry_apply_pair] at rest
      have hTcp2 : set2.tcp = set.tcp := by
        unfold iface.egress.InterfaceOf.send_udp_ip at hSend
        obtain ⟨⟨obuf, _⟩, _, hSend⟩ := Library.bind_ok_inv hSend
        simp only [uncurry_apply_pair] at hSend
        cases obuf with
        | none =>
          obtain ⟨_, _, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hSend)
          rfl
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hSend⟩ := Library.bind_ok_inv hSend
          simp only [uncurry_apply_pair] at hSend
          obtain ⟨_, _, hSend⟩ := Library.bind_ok_inv hSend
          obtain ⟨_, _, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hSend)
          rfl
      cases sent <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at rest;
         obtain ⟨_, _, _, rfl⟩ := Prod.mk.inj (Library.ok_inj rest);
         exact hTcp2)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨pstep, _, _⟩, _, rest⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at rest
    cases pstep with
    | None | Retry =>
      obtain ⟨_, _, _, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
      rfl
    | Emit plan =>
      obtain ⟨⟨sent, _, set2, _⟩, hSend, rest⟩ := Library.bind_ok_inv rest
      simp only [uncurry_apply_pair] at rest
      have hTcp2 : set2.tcp = set.tcp := by
        unfold iface.egress.InterfaceOf.send_udp_eth at hSend
        obtain ⟨⟨obuf, _⟩, _, hSend⟩ := Library.bind_ok_inv hSend
        simp only [uncurry_apply_pair] at hSend
        cases obuf with
        | none =>
          obtain ⟨_, _, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hSend)
          rfl
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hSend⟩ := Library.bind_ok_inv hSend
          simp only [uncurry_apply_pair] at hSend
          obtain ⟨_, _, hSend⟩ := Library.bind_ok_inv hSend
          obtain ⟨_, _, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hSend)
          rfl
      cases sent <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at rest;
         obtain ⟨_, _, _, rfl⟩ := Prod.mk.inj (Library.ok_inj rest);
         exact hTcp2)

private theorem udp_turn_run_keeps_tcp
    {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B G C O}
    {udpMem : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' finalSent went) :
    set'.tcp = set.tcp := by
  induction run with
  | stop _ step => exact udp_step_keeps_tcp IS_IP driver tcpMem udpMem step
  | sentYield step _ => exact udp_step_keeps_tcp IS_IP driver tcpMem udpMem step
  | sentMore step _ _ ih => exact ih.trans (udp_step_keeps_tcp IS_IP driver tcpMem udpMem step)

/-- `InterfaceOf.udp_turn` leaves `sockets.tcp` untouched. -/
theorem udp_turn_keeps_tcp
    (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B G C O)
    (udpMem : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {tcpDue changed changed' : Bool} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem s ts dev set
      tcpDue changed = ok (went, s', dev', set', changed')) :
    set'.tcp = set.tcp := by
  obtain ⟨_, run, _⟩ := udp_turn_to_run returned
  exact udp_turn_run_keeps_tcp run

/-- `pullAfterRetry` leaves `sockets.tcp` untouched. -/
theorem pullAfterRetry_keeps_tcp
    (udpMem : sockets.UdpMemory UM UE U P Rows Addr)
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (pulled : pullAfterRetry udpMem start = ok ready) :
    ready.tcp = start.sockets.tcp := by
  unfold pullAfterRetry at pulled
  obtain ⟨tcpFirst, _, rest⟩ := Library.bind_ok_inv pulled
  cases tcpFirst with
  | true =>
    simp only [↓reduceIte] at rest
    obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
    obtain rfl := Library.ok_inj rest
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    obtain rfl := Library.ok_inj rest
    rfl

end TcpRank

#print axioms tcp_step_egressWork
#print axioms tcp_turn_run_egressWork
#print axioms tcp_turn_egressWork
#print axioms udp_step_keeps_tcp
#print axioms udp_turn_keeps_tcp
#print axioms pullAfterRetry_keeps_tcp

end StackGlue.Poll
