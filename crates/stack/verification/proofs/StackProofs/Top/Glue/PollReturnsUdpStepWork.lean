import UdpLayer.Top.EgressWork
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.PaddedLen
import StackProofs.Effect.Tx.PrepareUdpEth

/-! # A step of UDP leaves it less to do, over any table that reads back

The walk over the native step is that of `PollRankUdp`. There the table is at one fixed
configuration; here it only reads back, which every reached state gives, whatever was configured. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerTop UdpLayerSim
open StackEffect.Iface (InsideTurn)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

section Helpers

private theorem usize_add_val {a b c : Usize} (h : a + b = ok c) :
    c.val = a.val + b.val := by
  have added := UScalar.add_equiv a b
  rw [h] at added
  exact added.2.1

private theorem sync_link_due_last_now {st st' : stackOn! lm im}
    (h : Stack.sync_link_due lm.mem im.mem st = ok st') :
    st'.last_now = st.last_now := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> obtain rfl := Library.ok_inj h <;> rfl

private theorem lent_some_ge {driver : device.Device D} {dev : D}
    {ts : fictionet_core.Time} {len : Usize} {buf : Slice U8} {back : Option (Slice U8) → D}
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

private theorem emit_udp_ip_work_lt
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (storage : StackEffect.StorageSliceVec.UdpStorageLaws mem)
    {n : Usize}
    {st st' : stackOn! lm im}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : layer.Header Rd} {plan : tx.IpPlan} {buf out' : Slice U8}
    (live : TableReads mem n u)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      mem u st.last_now = ok (some hd, u₁))
    (hord : plan.hdr_len ≤ plan.total)
    (hlen : plan.total.val - plan.hdr_len.val = hd.len.val)
    (hbuf : plan.total ≤ Slice.len buf)
    (hemit : tx.Stack.emit_udp_ip lm.mem im.mem mem st u₁ plan buf = ok (st', u₂, out')) :
    TableReads mem n u₂ ∧
    pullWork mem n st.last_now u₂ < pullWork mem n st.last_now u ∧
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
  have hslen : s.length = hd.len.val := by
    have long : s.length + plan.hdr_len.val = plan.total.val := (Counted.len_index_mut_range hslice).1
    omega
  obtain ⟨live₂, workLt⟩ :=
    udp_emit_work_lt storage.metas storage.payload storage.rows live hprep hslen hudpEmit
  exact ⟨live₂, workLt, rfl⟩

private theorem emit_udp_eth_work_lt
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (storage : StackEffect.StorageSliceVec.UdpStorageLaws mem)
    {n : Usize}
    {st st' : stackOn! lm im}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : layer.Header Rd} {plan : tx.EthPlan} {buf out' : Slice U8}
    (live : TableReads mem n u)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      mem u st.last_now = ok (some hd, u₁))
    (hlink : fictionet_layer_link.HEADER ≤ plan.hdr_len)
    (hord : plan.hdr_len ≤ plan.total)
    (hframe : plan.total ≤ plan.frame_len)
    (hlen : plan.total.val - plan.hdr_len.val = hd.len.val)
    (hbuf : plan.frame_len ≤ Slice.len buf)
    (hemit : tx.Stack.emit_udp_eth lm.mem im.mem mem st u₁ plan buf = ok (st', u₂, out')) :
    TableReads mem n u₂ ∧
    pullWork mem n st.last_now u₂ < pullWork mem n st.last_now u ∧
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
  have hslen : s.length = hd.len.val := by
    have long : s.length + plan.hdr_len.val = plan.total.val := (Counted.len_index_mut_range hslice).1
    omega
  obtain ⟨live₂, workLt⟩ :=
    udp_emit_work_lt storage.metas storage.payload storage.rows live hprep hslen hudpEmit
  exact ⟨live₂, workLt, hst1Now⟩

private theorem prepare_udp_unresolved_eth_work_le
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (storage : StackEffect.StorageSliceVec.UdpStorageLaws mem)
    {n : Usize}
    {st st' : stackOn! lm im}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : layer.Header Rd} {req : fictionet_interface_packets.Frame U32}
    (live : TableReads mem n u)
    (hnow : st.last_now.val < U64.max)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      mem u st.last_now = ok (some hd, u₁))
    (hunres : tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem st u₁ st.last_now req = ok (st', u₂)) :
    TableReads mem n u₂ ∧
    pullWork mem n st.last_now u₂ < pullWork mem n st.last_now u ∧
    st'.last_now = st.last_now := by
  cases StackEffect.Tx.DeferUdpEth.of_run hunres with
  | @waits _ _ o _ st1 _ asks _ hwait hsync hdef =>
    have hstNow : st'.last_now = st.last_now :=
      (sync_link_due_last_now hsync).trans (congrArg (·.last_now) (StackEffect.Tx.ask_frame asks))
    cases o with
    | none =>
      obtain rfl := Library.ok_inj hwait
      obtain ⟨live₂, workLt⟩ := udp_deferred_work_lt storage.rows live hnow hprep hdef
      exact ⟨live₂, workLt, hstNow⟩
    | some hop =>
      obtain ⟨live₂, workLt⟩ :=
        udp_waiting_v6_deferred_work_lt storage.metas storage.rows live hnow hprep hwait hdef
      exact ⟨live₂, workLt, hstNow⟩

end Helpers

section UdpSteps

/-- A step of UDP keeps the clock. Unless it takes a datagram of the host in, it never raises `pullWork`, lowers it on
`Sent` and `Retry`, and leaves the rows readable and TCP as it was. -/
theorem udp_step_work_le
    (IS_IP : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (storage : StackEffect.StorageSliceVec.UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {n : Usize}
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (live : TableReads udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp)
    (hnow : s.stack.last_now.val < U64.max)
    (step : iface.egress.InterfaceOf.udp_step IS_IP lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧ (InsideTurn went s s' ∨
      s'.local_turns = s.local_turns ∧ set'.tcp = set.tcp ∧
      TableReads udp.fictionet_layer_udpmemoryMemoryInst n set'.udp.udp ∧
      pullWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set'.udp.udp ≤
        pullWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set.udp.udp ∧
      ((went = .Sent ∨ went = .Retry) →
        pullWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set'.udp.udp <
          pullWork udp.fictionet_layer_udpmemoryMemoryInst n s.stack.last_now set.udp.udp)) := by
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  unfold iface.egress.InterfaceOf.udp_step at step
  cases IS_IP with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, st1, u1⟩, hprepIp, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareUdpIp.of_run hprepIp with
    | idle hprep =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₁, workLe⟩ := udp_prepare_work_le storage.rows live hprep
      exact ⟨rfl, .inr ⟨rfl, rfl, live₁, workLe, (fun h => by rcases h with h | h <;> cases h)⟩⟩
    | @emit _ unit ip_hdr total hprep _ hadd =>
      obtain ⟨⟨sent, st2, set2, dev2⟩, hsend, hret⟩ := Library.bind_ok_inv rest
      simp only [Std.uncurry_apply_pair] at hret
      cases StackEffect.Tx.SendUdpIp.of_run hsend with
      | refused _ =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
        obtain ⟨live₁, workLe⟩ := udp_prepare_work_le storage.rows live hprep
        exact ⟨rfl, .inr ⟨rfl, rfl, live₁, workLe, (fun h => by rcases h with h | h <;> cases h)⟩⟩
      | @sent _ buf _ _ _ _ hlent hemit _ =>
        simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
        have hval : total.val = ip_hdr.len.val + unit.len.val := usize_add_val hadd
        have hord : ip_hdr.len ≤ total := by
          change ip_hdr.len.val ≤ total.val; omega
        have hlen : total.val - ip_hdr.len.val = unit.len.val := by omega
        have hbuf : total ≤ Slice.len buf := lent_some_ge hlent
        obtain ⟨live₃, workLt, hstNow⟩ :=
          emit_udp_ip_work_lt mem storage live hprep hord hlen hbuf hemit
        exact ⟨hstNow, .inr ⟨rfl, rfl, live₃, Nat.le_of_lt workLt, fun _ => workLt⟩⟩
    | inside hprep =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
      rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨unsent, rfl, rfl⟩ | ⟨inside, clock⟩
      · obtain ⟨live₁, workLe⟩ := udp_prepare_work_le storage.rows live hprep
        rcases unsent with rfl | rfl <;> exact ⟨rfl, .inr ⟨rfl, rfl, live₁, workLe, nofun⟩⟩
      · exact ⟨clock, .inl ⟨inside.sent, inside.room, inside.counted⟩⟩
    | later hprep _ _ hdef =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₂, workLt⟩ := udp_deferred_work_lt storage.rows live hnow hprep hdef
      exact ⟨rfl, .inr ⟨rfl, rfl, live₂, Nat.le_of_lt workLt, fun _ => workLt⟩⟩
    | never hprep _ huns =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₂, workLt⟩ := udp_unsent_work_lt storage.metas storage.payload storage.rows live hprep huns
      exact ⟨rfl, .inr ⟨rfl, rfl, live₂, Nat.le_of_lt workLt, fun _ => workLt⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, st1, u1⟩, hprepEth, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareUdpEth.of_run hprepEth with
    | idle hprep =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₁, workLe⟩ := udp_prepare_work_le storage.rows live hprep
      exact ⟨rfl, .inr ⟨rfl, rfl, live₁, workLe, (fun h => by rcases h with h | h <;> cases h)⟩⟩
    | @emit _ unit hdr ip1 _ link1 hdr_len total hprep _ _ hadd1 hadd2 =>
      have hval1 : hdr_len.val = fictionet_layer_link.HEADER.val + hdr.len.val :=
        usize_add_val hadd1
      have hval2 : total.val = hdr_len.val + unit.len.val := usize_add_val hadd2
      have hlink : fictionet_layer_link.HEADER ≤ hdr_len := by
        change fictionet_layer_link.HEADER.val ≤ hdr_len.val; omega
      have hord : hdr_len ≤ total := by
        change hdr_len.val ≤ total.val; omega
      have hlen : total.val - hdr_len.val = unit.len.val := by omega
      obtain ⟨⟨sent, st2, set2, dev2⟩, hsend, hret⟩ := Library.bind_ok_inv rest
      simp only [Std.uncurry_apply_pair] at hret
      cases StackEffect.Tx.SendUdpEth.of_run hsend with
      | refused _ =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
        obtain ⟨live₁, workLe⟩ := udp_prepare_work_le storage.rows live hprep
        exact ⟨rfl, .inr ⟨rfl, rfl, live₁, workLe, (fun h => by rcases h with h | h <;> cases h)⟩⟩
      | @sent _ buf _ _ _ _ hlent hemit _ =>
        simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
        obtain ⟨live₃, workLt, hstNow⟩ :=
          emit_udp_eth_work_lt mem storage
            (st := { s.stack with link := link1, ip := ip1 }) live hprep
            hlink hord (StackEffect.Tx.le_padded ..) hlen (lent_some_ge hlent) hemit
        exact ⟨hstNow, .inr ⟨rfl, rfl, live₃, Nat.le_of_lt workLt, fun _ => workLt⟩⟩
    | @unresolved _ _ _ _ ip1 link1 _ hprep _ _ hunres =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₂, workLt, hstNow⟩ :=
        prepare_udp_unresolved_eth_work_le mem storage
          (st := { s.stack with link := link1, ip := ip1 }) live hnow hprep hunres.run
      exact ⟨hstNow, .inr ⟨rfl, rfl, live₂, Nat.le_of_lt workLt, fun _ => workLt⟩⟩
    | refused hprep _ _ _ huns | never hprep _ huns =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₂, workLt⟩ := udp_unsent_work_lt storage.metas storage.payload storage.rows live hprep huns
      exact ⟨rfl, .inr ⟨rfl, rfl, live₂, Nat.le_of_lt workLt, fun _ => workLt⟩⟩
    | inside hprep =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
      rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨unsent, rfl, rfl⟩ | ⟨inside, clock⟩
      · obtain ⟨live₁, workLe⟩ := udp_prepare_work_le storage.rows live hprep
        rcases unsent with rfl | rfl <;> exact ⟨rfl, .inr ⟨rfl, rfl, live₁, workLe, nofun⟩⟩
      · exact ⟨clock, .inl ⟨inside.sent, inside.room, inside.counted⟩⟩
    | later hprep _ _ hdef =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
      obtain ⟨live₂, workLt⟩ := udp_deferred_work_lt storage.rows live hnow hprep hdef
      exact ⟨rfl, .inr ⟨rfl, rfl, live₂, Nat.le_of_lt workLt, fun _ => workLt⟩⟩

theorem udp_step_work_falls (p : PublicProfile) : UdpStepWorkFalls p := fun early table run => by
  obtain ⟨clock, falls⟩ := udp_step_work_le _ p.driver p.tcp p.udp p.storage.udpLayer table early run
  refine ⟨clock, falls.imp_right fun ⟨turns, tcp, left, falls⟩ => ⟨turns, tcp, ?_⟩⟩
  rw [udpWork_eq p _ table.count, udpWork_eq p _ left.count]
  exact falls

end UdpSteps

#print axioms udp_step_work_falls

end StackGlue.Poll
