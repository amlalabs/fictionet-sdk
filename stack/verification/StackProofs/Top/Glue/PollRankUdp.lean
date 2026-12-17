import StackProofs.Top.Glue.PollRankUdpCore
import StackProofs.Top.Glue.PollRankUdpPull
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Effect.Stack.SyncLinkDue

/-! # UDP same-clock egress rank across `udp_step`, `udp_turn`, and TCP frame

Proves that every returned `InterfaceOf.udp_step` and `InterfaceOf.udp_turn`
preserves `UdpLive`, `set.tcp`, and `stack.last_now`, never raises
`udpEgressWork`, and strictly lowers `udpEgressWork` on `Went.Sent` and
`Went.Retry`. Also proves that `InterfaceOf.tcp_step` and `InterfaceOf.tcp_turn`
preserve `set.udp` and `stack.last_now`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpLayerNoHangs UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

section Helpers

private theorem usize_add_val {a b c : Usize} (h : a + b = ok c) :
    c.val = a.val + b.val := by
  have added := UScalar.add_equiv a b
  rw [h] at added
  exact added.2.1

private theorem sync_link_due_last_now {st st' : Stack R MB}
    (h : Stack.sync_link_due st = ok st') :
    st'.last_now = st.last_now := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> obtain rfl := Library.ok_inj h <;> rfl

private theorem lent_some_ge {driver : device.Device D} {dev : D}
    {ts : time.Instant} {len : Usize} {buf : Slice U8} {back : Option (Slice U8) → D}
    (h : iface.egress.lent driver dev ts len = ok (some buf, back)) :
    len ≤ Slice.len buf := by
  unfold iface.egress.lent at h
  obtain ⟨⟨o, transmit_back⟩, _, rest⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at rest
  cases o with
  | none =>
    have eq := congrArg Prod.fst (Library.ok_inj rest)
    cases eq
  | some buf0 =>
    dsimp only [] at rest
    split at rest
    · rename_i hge
      have eq := congrArg Prod.fst (Library.ok_inj rest)
      rw [Option.some.injEq] at eq
      subst eq
      exact hge
    · have eq := congrArg Prod.fst (Library.ok_inj rest)
      cases eq

private theorem slice_range_length (buf s : Slice U8) (a b : Usize)
    (back : Slice U8 → Slice U8)
    (hab : a ≤ b) (hb : b ≤ Slice.len buf)
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf
      { start := a, «end» := b } = ok (s, back)) :
    s.length = b.val - a.val := by
  have hba : a.val ≤ b.val := hab
  have hbl : b.val ≤ buf.length := by
    have hval : (Slice.len buf).val = buf.length := by simp [Slice.len, Slice.length]
    exact hval ▸ hb
  obtain ⟨range, putRange, rangeRun, rangeVal, _⟩ :=
    Machines.Calls.index_range_mut buf a b ⟨hba, hbl⟩
  have eq : s = range := congrArg Prod.fst (Library.ok_inj (h.symm.trans rangeRun))
  change s.val.length = b.val - a.val
  rw [eq, rangeVal]
  simp only [List.slice, List.length_take, List.length_drop]
  change min (b.val - a.val) (buf.length - a.val) = b.val - a.val
  omega

private theorem emit_udp_ip_egressWork
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {st st' : Stack R MB}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : layer.Header Rd} {plan : tx.IpPlan} {buf out' : Slice U8}
    (live : UdpLive mem c n u)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem u st.last_now = ok (some hd, u₁))
    (hord : plan.hdr_len ≤ plan.total)
    (hlen : plan.total.val - plan.hdr_len.val = hd.len.val)
    (hbuf : plan.total ≤ Slice.len buf)
    (hemit : tx.Stack.emit_udp_ip mem st u₁ plan buf = ok (st', u₂, out')) :
    UdpLive mem c n u₂ ∧
    udpEgressWork mem n st.last_now u₂ < udpEgressWork mem n st.last_now u ∧
    st'.last_now = st.last_now := by
  unfold tx.Stack.emit_udp_ip at hemit
  dsimp only [] at hemit
  have hguard : ((plan.hdr_len <= plan.total) && (plan.total <= Slice.len buf)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hord, hbuf⟩
  simp only [hguard, ↓reduceIte] at hemit
  obtain ⟨⟨s, back1⟩, hslice, rest1⟩ := Library.bind_ok_inv hemit
  simp only [Std.uncurry_apply_pair] at rest1
  obtain ⟨⟨u_em, s1⟩, hudpEmit, rest2⟩ := Library.bind_ok_inv rest1
  simp only [Std.uncurry_apply_pair] at rest2
  obtain ⟨⟨s2, back2⟩, _, rest3⟩ := Library.bind_ok_inv rest2
  simp only [Std.uncurry_apply_pair] at rest3
  obtain ⟨⟨i1, s3⟩, _, rest4⟩ := Library.bind_ok_inv rest3
  simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at rest4
  obtain ⟨rfl, rfl, -⟩ := rest4
  have hslen : s.length = hd.len.val :=
    (slice_range_length buf s plan.hdr_len plan.total back1 hord hbuf hslice).trans hlen
  obtain ⟨live₂, workLt⟩ :=
    udp_emit_egressWork_lt mem hM hRows facts hsendFacts live hprep hslen hudpEmit
  exact ⟨live₂, workLt, rfl⟩

private theorem emit_udp_eth_egressWork
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {st st' : Stack R MB}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : layer.Header Rd} {plan : tx.EthPlan} {buf out' : Slice U8}
    (live : UdpLive mem c n u)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem u st.last_now = ok (some hd, u₁))
    (hlink : fictionet_layer_link.HEADER ≤ plan.hdr_len)
    (hord : plan.hdr_len ≤ plan.total)
    (hframe : plan.total ≤ plan.frame_len)
    (hlen : plan.total.val - plan.hdr_len.val = hd.len.val)
    (hbuf : plan.frame_len ≤ Slice.len buf)
    (hemit : tx.Stack.emit_udp_eth mem st u₁ plan buf = ok (st', u₂, out')) :
    UdpLive mem c n u₂ ∧
    udpEgressWork mem n st.last_now u₂ < udpEgressWork mem n st.last_now u ∧
    st'.last_now = st.last_now := by
  unfold tx.Stack.emit_udp_eth at hemit
  dsimp only [] at hemit
  have hguard :
      ((((fictionet_layer_link.HEADER <= plan.hdr_len) && (plan.hdr_len <= plan.total)) &&
        (plan.total <= plan.frame_len)) && (plan.frame_len <= Slice.len buf)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlink, hord⟩, hframe⟩, hbuf⟩
  simp only [hguard, ↓reduceIte] at hemit
  obtain ⟨⟨s, back1⟩, hslice, rest1⟩ := Library.bind_ok_inv hemit
  simp only [Std.uncurry_apply_pair] at rest1
  obtain ⟨⟨u_em, s1⟩, hudpEmit, rest2⟩ := Library.bind_ok_inv rest1
  simp only [Std.uncurry_apply_pair] at rest2
  obtain ⟨⟨s2, back2⟩, _, rest3⟩ := Library.bind_ok_inv rest2
  simp only [Std.uncurry_apply_pair] at rest3
  obtain ⟨⟨i1, s3⟩, _, rest4⟩ := Library.bind_ok_inv rest3
  simp only [Std.uncurry_apply_pair] at rest4
  obtain ⟨⟨s4, back3⟩, _, rest5⟩ := Library.bind_ok_inv rest4
  simp only [Std.uncurry_apply_pair] at rest5
  obtain ⟨⟨l, s5⟩, _, rest6⟩ := Library.bind_ok_inv rest5
  simp only [Std.uncurry_apply_pair] at rest6
  obtain ⟨⟨out3, b⟩, _, rest7⟩ := Library.bind_ok_inv rest6
  simp only [Std.uncurry_apply_pair] at rest7
  obtain ⟨st1, hsync, rest8⟩ := Library.bind_ok_inv rest7
  have hst1Now : st1.last_now = st.last_now := by
    cases b with
    | true =>
      simp only [↓reduceIte] at hsync
      have hnow := sync_link_due_last_now hsync
      exact hnow
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsync
      obtain rfl := Library.ok_inj hsync
      rfl
  have hst' : st' = { st1 with turn := .First } ∧ u₂ = u_em := by
    split at rest8
    · obtain ⟨⟨s6, back4⟩, _, rest9⟩ := Library.bind_ok_inv rest8
      simp only [Std.uncurry_apply_pair] at rest9
      obtain ⟨s7, _, rest10⟩ := Library.bind_ok_inv rest9
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest10
      exact ⟨rest10.1.symm, rest10.2.1.symm⟩
    · simp only [Result.ok.injEq, Prod.mk.injEq] at rest8
      exact ⟨rest8.1.symm, rest8.2.1.symm⟩
  obtain ⟨rfl, rfl⟩ := hst'
  have htotalBuf : plan.total ≤ Slice.len buf := le_trans hframe hbuf
  have hslen : s.length = hd.len.val :=
    (slice_range_length buf s plan.hdr_len plan.total back1 hord htotalBuf hslice).trans hlen
  obtain ⟨live₂, workLt⟩ :=
    udp_emit_egressWork_lt mem hM hRows facts hsendFacts live hprep hslen hudpEmit
  exact ⟨live₂, workLt, hst1Now⟩

private theorem prepare_udp_unresolved_eth_egressWork
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize}
    {st st' : Stack R MB}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : layer.Header Rd} {req : fictionet_interface_packets.Frame U32}
    (live : UdpLive mem c n u)
    (hnow : st.last_now.val < U64.max)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem u st.last_now = ok (some hd, u₁))
    (hunres : tx.Stack.prepare_udp_unresolved_eth mem st u₁ st.last_now req = ok (st', u₂)) :
    UdpLive mem c n u₂ ∧
    udpEgressWork mem n st.last_now u₂ < udpEgressWork mem n st.last_now u ∧
    st'.last_now = st.last_now := by
  unfold tx.Stack.prepare_udp_unresolved_eth at hunres
  obtain ⟨l, _, rest1⟩ := Library.bind_ok_inv hunres
  obtain ⟨⟨o, l1⟩, _, rest2⟩ := Library.bind_ok_inv rest1
  simp only [Std.uncurry_apply_pair] at rest2
  obtain ⟨u1w, hwait, rest3⟩ := Library.bind_ok_inv rest2
  obtain ⟨st1, hsync, rest4⟩ := Library.bind_ok_inv rest3
  obtain ⟨u2', hdef, rest5⟩ := Library.bind_ok_inv rest4
  simp only [Result.ok.injEq, Prod.mk.injEq] at rest5
  obtain ⟨rfl, rfl⟩ := rest5
  have hstNow : st1.last_now = st.last_now := by
    have hnow1 := sync_link_due_last_now hsync
    exact hnow1
  cases o with
  | none =>
    obtain rfl := Library.ok_inj hwait
    obtain ⟨live₂, workLt⟩ := udp_deferred_egressWork_lt mem hM hRows live hnow hprep hdef
    exact ⟨live₂, workLt, hstNow⟩
  | some hop =>
    obtain ⟨live₂, workLt⟩ :=
      udp_waiting_v6_deferred_egressWork_lt mem hM hRows live hnow hprep hwait hdef
    exact ⟨live₂, workLt, hstNow⟩

end Helpers

section UdpSteps

/-- Every returned `InterfaceOf.udp_step` preserves `UdpLive`, `set.tcp`, and
`stack.last_now`, never raises `udpEgressWork`, and strictly lowers it on
`Went.Sent` and `Went.Retry`. -/
theorem udp_step_egressWork
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n set.udp.udp)
    (hnow : s.stack.last_now.val < U64.max)
    (step : iface.egress.InterfaceOf.udp_step IS_IP driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n set'.udp.udp ∧
    udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set'.udp.udp ≤
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set.udp.udp ∧
    ((went = .Sent ∨ went = .Retry) →
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set'.udp.udp <
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set.udp.udp) ∧
    set'.tcp = set.tcp ∧
    s'.stack.last_now = s.stack.last_now := by
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  unfold iface.egress.InterfaceOf.udp_step at step
  cases IS_IP with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, st1, u1⟩, hprepIp, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    unfold tx.Stack.prepare_udp_ip at hprepIp
    obtain ⟨⟨o, u_p⟩, hprep, hprepRest⟩ := Library.bind_ok_inv hprepIp
    simp only [Std.uncurry_apply_pair] at hprepRest
    cases o with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at hprepRest
      obtain ⟨rfl, rfl, rfl⟩ := hprepRest
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₁, workLe⟩ := udp_prepare_egressWork_le mem hM hRows live hprep
      exact ⟨live₁, workLe, (fun h => by rcases h with h | h <;> cases h), rfl, rfl⟩
    | some unit =>
      obtain ⟨sending, _, hsendRest⟩ := Library.bind_ok_inv hprepRest
      cases sending with
      | Now ip_hdr =>
        obtain ⟨total, hadd, hok⟩ := Library.bind_ok_inv hsendRest
        simp only [Result.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl, rfl⟩ := hok
        obtain ⟨⟨sent, st2, set2, dev2⟩, hsend, hret⟩ := Library.bind_ok_inv rest
        simp only [Std.uncurry_apply_pair] at hret
        unfold iface.egress.InterfaceOf.send_udp_ip at hsend
        obtain ⟨⟨ol, back⟩, hlent, hsendBody⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsendBody
        cases ol with
        | none =>
          simp only [Result.ok.injEq, Prod.mk.injEq] at hsendBody
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hsendBody
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
          obtain ⟨live₁, workLe⟩ := udp_prepare_egressWork_le mem hM hRows live hprep
          exact ⟨live₁, workLe, (fun h => by rcases h with h | h <;> cases h), rfl, rfl⟩
        | some buf =>
          obtain ⟨⟨st3, u3, buf3⟩, hemit, hsendTail⟩ := Library.bind_ok_inv hsendBody
          simp only [Std.uncurry_apply_pair] at hsendTail
          obtain ⟨dev3, _, hsendOk⟩ := Library.bind_ok_inv hsendTail
          simp only [Result.ok.injEq, Prod.mk.injEq] at hsendOk
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hsendOk
          simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
          have hval : total.val = ip_hdr.len.val + unit.len.val := usize_add_val hadd
          have hord : ip_hdr.len ≤ total := by
            change ip_hdr.len.val ≤ total.val; omega
          have hlen : total.val - ip_hdr.len.val = unit.len.val := by omega
          have hbuf : total ≤ Slice.len buf := lent_some_ge hlent
          obtain ⟨live₃, workLt, hstNow⟩ :=
            emit_udp_ip_egressWork mem hM hRows hsendFacts live hprep hord hlen hbuf hemit
          exact ⟨live₃, Nat.le_of_lt workLt, fun _ => workLt, rfl, hstNow⟩
      | Later =>
        obtain ⟨i, _, hlat1⟩ := Library.bind_ok_inv hsendRest
        obtain ⟨u2, hdef, hok⟩ := Library.bind_ok_inv hlat1
        simp only [Result.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl, rfl⟩ := hok
        simp only [Result.ok.injEq, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
        obtain ⟨live₂, workLt⟩ := udp_deferred_egressWork_lt mem hM hRows live hnow hprep hdef
        exact ⟨live₂, Nat.le_of_lt workLt, fun _ => workLt, rfl, rfl⟩
      | Never why =>
        obtain ⟨u2, huns, hok⟩ := Library.bind_ok_inv hsendRest
        simp only [Result.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl, rfl⟩ := hok
        simp only [Result.ok.injEq, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
        obtain ⟨live₂, workLt⟩ := udp_unsent_egressWork_lt mem hM hRows facts hsendFacts live hprep huns
        exact ⟨live₂, Nat.le_of_lt workLt, fun _ => workLt, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, st1, u1⟩, hprepEth, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    unfold tx.Stack.prepare_udp_eth at hprepEth
    obtain ⟨⟨o, u_p⟩, hprep, hprepRest⟩ := Library.bind_ok_inv hprepEth
    simp only [Std.uncurry_apply_pair] at hprepRest
    cases o with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at hprepRest
      obtain ⟨rfl, rfl, rfl⟩ := hprepRest
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₁, workLe⟩ := udp_prepare_egressWork_le mem hM hRows live hprep
      exact ⟨live₁, workLe, (fun h => by rcases h with h | h <;> cases h), rfl, rfl⟩
    | some unit =>
      unfold tx.Stack.prepare_udp_eth_unit at hprepRest
      obtain ⟨⟨sending, ip1⟩, _, hunitRest⟩ := Library.bind_ok_inv hprepRest
      simp only [Std.uncurry_apply_pair] at hunitRest
      cases sending with
      | Now hdr =>
        obtain ⟨⟨st_to, link1⟩, _, hlinkRest⟩ := Library.bind_ok_inv hunitRest
        simp only [Std.uncurry_apply_pair] at hlinkRest
        cases st_to with
        | Now mac =>
          obtain ⟨hdr_len, hadd1, hmac1⟩ := Library.bind_ok_inv hlinkRest
          obtain ⟨total, hadd2, hmac2⟩ := Library.bind_ok_inv hmac1
          have hval1 : hdr_len.val = fictionet_layer_link.HEADER.val + hdr.len.val :=
            usize_add_val hadd1
          have hval2 : total.val = hdr_len.val + unit.len.val := usize_add_val hadd2
          have hlink : fictionet_layer_link.HEADER ≤ hdr_len := by
            change fictionet_layer_link.HEADER.val ≤ hdr_len.val; omega
          have hord : hdr_len ≤ total := by
            change hdr_len.val ≤ total.val; omega
          have hlen : total.val - hdr_len.val = unit.len.val := by omega
          have hplan : ∃ plan : tx.EthPlan,
              ues = .Emit plan ∧
              st1 = { s.stack with link := link1, ip := ip1, turn := .Second } ∧
              u1 = u_p ∧
              plan.hdr_len = hdr_len ∧
              plan.total = total ∧
              total ≤ plan.frame_len := by
            by_cases hmin : total < fictionet_layer_link.MIN_FRAME
            · simp only [hmin, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hmac2
              obtain ⟨rfl, rfl, rfl⟩ := hmac2
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, le_of_lt hmin⟩
            · simp only [hmin, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hmac2
              obtain ⟨rfl, rfl, rfl⟩ := hmac2
              exact ⟨_, rfl, rfl, rfl, rfl, rfl, le_refl _⟩
          obtain ⟨plan, rfl, rfl, rfl, hph, hpt, hframe⟩ := hplan
          obtain ⟨⟨sent, st2, set2, dev2⟩, hsend, hret⟩ := Library.bind_ok_inv rest
          simp only [Std.uncurry_apply_pair] at hret
          unfold iface.egress.InterfaceOf.send_udp_eth at hsend
          obtain ⟨⟨ol, back⟩, hlent, hsendBody⟩ := Library.bind_ok_inv hsend
          simp only [Std.uncurry_apply_pair] at hsendBody
          cases ol with
          | none =>
            simp only [Result.ok.injEq, Prod.mk.injEq] at hsendBody
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsendBody
            simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hret
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
            obtain ⟨live₁, workLe⟩ := udp_prepare_egressWork_le mem hM hRows live hprep
            exact ⟨live₁, workLe, (fun h => by rcases h with h | h <;> cases h), rfl, rfl⟩
          | some buf =>
            obtain ⟨⟨st3, u3, buf3⟩, hemit, hsendTail⟩ := Library.bind_ok_inv hsendBody
            simp only [Std.uncurry_apply_pair] at hsendTail
            obtain ⟨dev3, _, hsendOk⟩ := Library.bind_ok_inv hsendTail
            simp only [Result.ok.injEq, Prod.mk.injEq] at hsendOk
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsendOk
            simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hret
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
            have hbuf : plan.frame_len ≤ Slice.len buf := lent_some_ge hlent
            obtain ⟨live₃, workLt, hstNow⟩ :=
              emit_udp_eth_egressWork mem hM hRows hsendFacts
                (st := { s.stack with link := link1, ip := ip1, turn := .Second }) live hprep
                (hph ▸ hlink) (hph ▸ hpt ▸ hord) (hpt ▸ hframe) (hph ▸ hpt ▸ hlen) hbuf hemit
            exact ⟨live₃, Nat.le_of_lt workLt, fun _ => workLt, rfl, hstNow⟩
        | Later =>
          obtain ⟨⟨st_u, u_u⟩, hunres, hok⟩ := Library.bind_ok_inv hlinkRest
          simp only [Std.uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl, rfl⟩ := hok
          simp only [Result.ok.injEq, Prod.mk.injEq] at rest
          obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
          obtain ⟨live₂, workLt, hstNow⟩ :=
            prepare_udp_unresolved_eth_egressWork mem hM hRows
              (st := { s.stack with link := link1, ip := ip1, turn := .Second }) live hnow hprep hunres
          exact ⟨live₂, Nat.le_of_lt workLt, fun _ => workLt, rfl, hstNow⟩
        | Never why =>
          obtain ⟨sr, _, hnev1⟩ := Library.bind_ok_inv hlinkRest
          obtain ⟨u2, huns, hok⟩ := Library.bind_ok_inv hnev1
          simp only [Result.ok.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl, rfl⟩ := hok
          simp only [Result.ok.injEq, Prod.mk.injEq] at rest
          obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
          obtain ⟨live₂, workLt⟩ := udp_unsent_egressWork_lt mem hM hRows facts hsendFacts live hprep huns
          exact ⟨live₂, Nat.le_of_lt workLt, fun _ => workLt, rfl, rfl⟩
      | Later =>
        obtain ⟨i1, _, hlat1⟩ := Library.bind_ok_inv hunitRest
        obtain ⟨u2, hdef, hok⟩ := Library.bind_ok_inv hlat1
        simp only [Result.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl, rfl⟩ := hok
        simp only [Result.ok.injEq, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
        obtain ⟨live₂, workLt⟩ := udp_deferred_egressWork_lt mem hM hRows live hnow hprep hdef
        exact ⟨live₂, Nat.le_of_lt workLt, fun _ => workLt, rfl, rfl⟩
      | Never why =>
        obtain ⟨u2, huns, hok⟩ := Library.bind_ok_inv hunitRest
        simp only [Result.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl, rfl⟩ := hok
        simp only [Result.ok.injEq, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
        obtain ⟨live₂, workLt⟩ := udp_unsent_egressWork_lt mem hM hRows facts hsendFacts live hprep huns
        exact ⟨live₂, Nat.le_of_lt workLt, fun _ => workLt, rfl, rfl⟩

private theorem udp_turn_run_egressWork
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {tcpDue sent finalSent : Bool} {went : iface.Went}
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n set.udp.udp)
    (hnow : s.stack.last_now.val < U64.max)
    (run : UdpTurnRun IS_IP driver tcp udp ts tcpDue s dev set sent s' dev' set' finalSent went) :
    UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n set'.udp.udp ∧
    udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set'.udp.udp ≤
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set.udp.udp ∧
    ((went = .Sent ∨ went = .Retry) →
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set'.udp.udp <
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set.udp.udp) ∧
    set'.tcp = set.tcp ∧
    s'.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ step =>
    exact udp_step_egressWork IS_IP driver tcp udp hM hRows hsendFacts live hnow step
  | sentYield step _ =>
    exact udp_step_egressWork IS_IP driver tcp udp hM hRows hsendFacts live hnow step
  | sentMore step _ _ ih =>
    obtain ⟨liveMid, _, workLtMid, htcpMid, hnowMid⟩ :=
      udp_step_egressWork IS_IP driver tcp udp hM hRows hsendFacts live hnow step
    obtain ⟨liveEnd, workLeEnd, _, htcpEnd, hnowEnd⟩ :=
      ih liveMid (hnowMid.symm ▸ hnow)
    rw [hnowMid] at workLeEnd
    have workLt := Nat.lt_of_le_of_lt workLeEnd (workLtMid (Or.inl rfl))
    exact ⟨liveEnd, Nat.le_of_lt workLt, fun _ => workLt, htcpEnd.trans htcpMid,
      hnowEnd.trans hnowMid⟩

/-- Every returned `InterfaceOf.udp_turn` preserves `UdpLive`, `set.tcp`, and
`stack.last_now`, never raises `udpEgressWork`, and strictly lowers it on
`Went.Sent` and `Went.Retry`. -/
theorem udp_turn_egressWork
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {tcpDue changed changed' : Bool} {went : iface.Went}
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n set.udp.udp)
    (hnow : s.stack.last_now.val < U64.max)
    (turn : iface.egress.InterfaceOf.udp_turn IS_IP driver tcp udp s ts dev set tcpDue changed =
      ok (went, s', dev', set', changed')) :
    UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n set'.udp.udp ∧
    udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set'.udp.udp ≤
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set.udp.udp ∧
    ((went = .Sent ∨ went = .Retry) →
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set'.udp.udp <
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set.udp.udp) ∧
    set'.tcp = set.tcp ∧
    s'.stack.last_now = s.stack.last_now := by
  obtain ⟨finalSent, run, _⟩ := udp_turn_to_run turn
  exact udp_turn_run_egressWork IS_IP driver tcp udp hM hRows hsendFacts live hnow run

end UdpSteps

#print axioms udp_step_egressWork
#print axioms udp_turn_egressWork

end StackGlue.Poll
