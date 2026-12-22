import StackProofs.Top.Glue.PollUdpColdWildcardEnqueue
import StackProofs.Top.Glue.PollPublicUdpLifecycleLayerMatch
import StackProofs.Top.Glue.PollBareIpLoopbackOwnedSend

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev ownedUdpMem := vecUdpMemory .Off
private abbrev ownedUdpSockMem := vecUdpSocketsMemory .Off
private abbrev OwnedUdpRow := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

private theorem owned_cold_rows_read {s : AppVecUdpState} {a b row : OwnedUdpRow} {j : Usize}
    (rows : s.rows.slice.val = [a, b])
    (read : ownedUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some row)) :
    (j = 0#usize ∧ row = a) ∨ (j = 1#usize ∧ row = b) := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice OwnedUdpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice OwnedUdpRow) s.rows j = _ at read
  unfold layer.Rows.Blanket.row at read
  rw [show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice OwnedUdpRow).as_ref s.rows = ok s.rows.slice from rfl,
    Std.bind_ok] at read
  change ok s.rows.slice.val[j.val]? = ok (some row) at read
  have hGet := Library.ok_inj read
  rw [rows] at hGet
  match hj : j.val with
  | 0 =>
    rw [hj] at hGet
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
    exact Or.inl ⟨UScalar.eq_of_val_eq hj, hGet.symm⟩
  | 1 =>
    rw [hj] at hGet
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hGet
    exact Or.inr ⟨UScalar.eq_of_val_eq hj, hGet.symm⟩
  | k + 2 =>
    rw [hj] at hGet
    simp only [List.getElem?_cons_succ, List.getElem?_nil] at hGet
    cases hGet

/-- Use the actual cold owned constructor and public bind pair to establish
the retained relation, then record the first wildcard datagram queued by the
public send on that same socket pair. -/
theorem owned_cold_wildcard_admission
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey 0#u32 ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (distinctPorts : portA ≠ portB)
    (ip : Array U8 4#usize) (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (s₃ s₄ queued : AppVecSockets) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
      (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (occ : ColdWildcardOccurrence),
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
        ownedUdpSend s₄ st a data ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
      RetainedUdpBundleRel ownedUdpMem c₀ facts₀ 2#usize s₄.udp.udp l h ∧
      LayerFactsOf c₀ facts₀ ∧
      occ.slot = 0#usize ∧ occ.family = .v4 ∧ occ.srcPort = portA ∧ occ.dstPort = portB ∧
      occ.remote = .V4 ip ∧ occ.payload = data.val ∧
      ColdWildcardAdmissionRel ownedUdpMem c₀ facts₀ 2#usize queued.udp.udp l h occ 0 .unchecked
        [.enqueueUnchecked occ 0] := by
  obtain ⟨s₃, s₄, rowA, rowB, hBind1, hBind2, rows4, hPortA, _, _, _, _, hTxA, hTxB,
    hAddrA, hCheckedA, _, _, _, _, _, _, hLookupA4, _, _, _, hRemoteA, _,
    rowEmpty, rows2, hFree, rows3, hLookupA2, hLookupB3⟩ :=
    standard_owned_udp_pair_bind start pair portA portB nonzeroA nonzeroB distinctPorts
  obtain ⟨s₃', s₄', queued, rowQueued, other, mPre, met, pay, _, hBind1', hBind2', hSend,
    rowsQueued, _, _, hViewQueued, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    standard_owned_udp_pair_send start pair portA portB nonzeroA nonzeroB distinctPorts
      ip remoteValid data nonempty fits
  have e3 : s₃' = s₃ := congrArg Prod.snd (Library.ok_inj (hBind1'.symm.trans hBind1))
  subst s₃'
  have e4 : s₄' = s₄ := congrArg Prod.snd (Library.ok_inj (hBind2'.symm.trans hBind2))
  subst s₄'
  obtain ⟨_, _, udp, _, mkUdp, _, _, eqUdp, _⟩ := start.before_sync
  rw [← eqUdp, ← pair.native] at mkUdp
  let storage := vecUdpStorageLaws .Off
  obtain ⟨c₀, n, facts₀, _, hLf, _, _, hRel2⟩ :=
    udpConfiguredStableRel_of_new ownedUdpMem storage.rows _ _ _ _ mkUdp
  have count2 := owned_udp_layer_two_rows s₂.udp.udp rowEmpty rowEmpty rows2
  have hn : n = 2#usize := by
    obtain ⟨_, _, body⟩ := hRel2
    exact Library.ok_inj (body.body.sim.count.symm.trans count2)
  subst n
  have hBind1Sock : sockets.udp_calls.UdpSockets.bind ownedUdpSockMem s₂.udp a { address := none, port := portA } =
      ok (.Ok (), s₃.udp) := by
    unfold ownedUdpBind at hBind1
    obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv hBind1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    obtain ⟨⟨res, uOut⟩, hCall, hRet⟩ := Library.bind_ok_inv h2
    obtain ⟨hOk, hS3⟩ := Prod.mk.inj (Library.ok_inj hRet)
    have hU : s₃.udp = uOut := by rw [← hS3]
    exact hCall.trans (congrArg ok (Prod.ext hOk hU.symm))
  have hBind2Sock : sockets.udp_calls.UdpSockets.bind ownedUdpSockMem s₃.udp b { address := none, port := portB } =
      ok (.Ok (), s₄.udp) := by
    unfold ownedUdpBind at hBind2
    obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv hBind2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    obtain ⟨⟨res, uOut⟩, hCall, hRet⟩ := Library.bind_ok_inv h2
    obtain ⟨hOk, hS4⟩ := Prod.mk.inj (Library.ok_inj hRet)
    have hU : s₄.udp = uOut := by rw [← hS4]
    exact hCall.trans (congrArg ok (Prod.ext hOk hU.symm))
  have hSendSock : ∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
      sockets.udp_calls.UdpSockets.send_slice ownedUdpSockMem s₄.udp st a data
        ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), queued.udp) := by
    intro RS MS st hSrc
    have hSend := hSend RS MS st hSrc
    unfold ownedUdpSend at hSend
    obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv hSend
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    obtain ⟨⟨res, uOut⟩, hCall, hRet⟩ := Library.bind_ok_inv h2
    obtain ⟨hOk, hS5⟩ := Prod.mk.inj (Library.ok_inj hRet)
    have hU : queued.udp = uOut := by rw [← hS5]
    exact hCall.trans (congrArg ok (Prod.ext hOk hU.symm))

  let out := Slice.new U8
  obtain ⟨_, hCallBind1⟩ := udpSockets_bind_eq_udp_call storage.rows 0#u64 out
    count2 hLookupA2 (by decide)
    (fun j _ hj => by exfalso; change j.val < 0 at hj; omega)
    (fun _ impossible => by cases impossible)
    (fun j row _ _ read nonzero _ => by
      rcases owned_cold_rows_read rows2 read with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact (nonzero hFree).elim)
    hBind1Sock
  obtain ⟨_, hCallBind2⟩ := udpSockets_bind_eq_udp_call storage.rows 0#u64 out
    (owned_udp_layer_two_rows s₃.udp.udp rowA rowEmpty rows3)
    hLookupB3 (by decide)
    (fun j row hj read => by
      rcases owned_cold_rows_read rows3 read with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rwa [hPortA]
      · exfalso; change 1 < 1 at hj; omega)
    (fun _ impossible => by cases impossible)
    (fun _ _ rp _ read nonzero hRp => by
      rcases owned_cold_rows_read rows3 read with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp only [UdpEffect.socket_receive_port_eq] at hRp
        obtain rfl := Library.ok_inj hRp
        simp [overlaps, port_family, hAddrA, hRemoteA, hPortA, distinctPorts]
      · exact (nonzero hFree).elim)
    hBind2Sock
  have hMetas := UdpLayerRfc.Lawful.of_chain storage.metas
  have hRowsOk := udpRowsOkOfLawful storage.rows
  obtain ⟨q2, tagged4, st2⟩ := hRel2
  let reqA : fictionet_interface_datagrams_with_ports.BindRequest :=
    { address := none, port := portA, remote := none }
  let reqB : fictionet_interface_datagrams_with_ports.BindRequest :=
    { address := none, port := portB, remote := none }
  obtain ⟨ansA, nextA, q3, evA, nativeA, st3, _⟩ :=
    st2.bind hMetas hRowsOk hLf 0#u64 reqA out
  have hNextA : nextA = s₃.udp.udp :=
    congrArg (fun x => x.2.1) (Library.ok_inj (nativeA.symm.trans hCallBind1))
  subst nextA
  obtain ⟨ansB, nextB, q4, evB, nativeB, st4, _⟩ :=
    st3.bind hMetas hRowsOk hLf 0#u64 reqB out
  have hNextB : nextB = s₄.udp.udp :=
    congrArg (fun x => x.2.1) (Library.ok_inj (nativeB.symm.trans hCallBind2))
  subst nextB
  have hAcc4 : RetainedTableAccepted ownedUdpMem (cfgWithLive c₀ q4.live) q4.res 2#usize s₄.udp.udp tagged4 := by
    intro i sock hi hR
    have hTx0 : sock.tx.len = 0#usize := by
      rcases owned_cold_rows_read rows4 hR with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hTxA
      · exact hTxB
    obtain ⟨es, met4, pay4, hTx4⟩ := (st4.body.fifo i sock hi hR).tx
    have hEsLen : es.length = 0 := by have := hTx4.view.len; rw [hTx0] at this; exact this.symm
    have hPendLen : (pendingAtRow i tagged4).length = 0 := by
      simpa only [List.length_map, hEsLen] using (List.Forall₂.length_eq hTx4.sends).symm
    exact ⟨es, met4, pay4, hTx4.view, by omega, fun k hk => by omega⟩
  let l₄ : List RetainedUdpEvent := (evA ++ evB).map RetainedUdpEvent.configured
  let h₄ : List UdpPullHistoryItem :=
    [.above (.call (.inl (.Bind reqA, out))), .up (.answer (.inl (ansA, out))),
     .above (.call (.inl (.Bind reqB, out))), .up (.answer (.inl (ansB, out)))]
  have hRet4 : RetainedUdpBundleRel ownedUdpMem c₀ facts₀ 2#usize s₄.udp.udp l₄ h₄ :=
    ⟨q4, tagged4, RetainedUdpBundleState.of_configuredStable st4 hAcc4⟩

  have hRow40 := owned_udp_layer_row_at s₄.udp.udp 0#usize rowA (by rw [rows4]; rfl)
  -- The send is the same for every stack; any stack serves, here a bare IP loopback interface's.
  obtain ⟨anyIface, _, _⟩ := bare_ip_loopback_interface
    ⟨⟨Array.repeat 32#usize 0#u8⟩, ⟨Array.repeat 32#usize 0#u8⟩⟩ ⟨Array.repeat 32#usize 0#u8⟩ ⟨0#i64⟩
  obtain ⟨occ, pos, hSlot, hSrc, hDst, hRem, hPay, hRel, _⟩ :=
    coldWildcardAdmission_of_send_slice storage (vecUdpEntriesLawful .Off) hRet4 hLookupA4
      (by decide) hRow40 hAddrA rfl ⟨fun _ _ => hCheckedA, fun _ impossible => by cases impossible⟩
      (hSendSock _ _ { anyIface.stack with sources := (1#u32, 0#u128) } (show (1#u32 : U32) ≠ 0#u32 by decide))
  have hFamily : occ.family = .v4 := by
    cases hF : occ.family with
    | v4 => rfl
    | v6 =>
      have hR := occ.remoteOk
      rw [hF] at hR
      obtain ⟨_, hV6, _⟩ := hR
      rw [hRem] at hV6
      cases hV6
  have hPos : pos = 0 := by
    obtain ⟨_, _, st⟩ := hRel
    obtain ⟨row, reads, seen⟩ := st.body.fifoAtSlot
    obtain ⟨before, m, after, _, _, queuedView⟩ := seen.tx
    rw [hSlot] at reads
    rcases owned_cold_rows_read rowsQueued reads with ⟨_, hSameRow⟩ | ⟨bad, _⟩
    · have hOne : rowQueued.tx.len.val = 1 := hViewQueued.len
      subst row
      have hLen := queuedView.view.len
      simp only [List.length_append, List.length_singleton] at hLen
      have hPos := queuedView.posEq
      omega
    · cases bad
  subst pos
  exact ⟨s₃, s₄, queued, c₀, facts₀, l₄, h₄, occ, hBind1, hBind2, hSend,
    hRet4, hLf, hSlot, hFamily, hSrc.trans hPortA, hDst, hRem, hPay, hRel⟩

#print axioms owned_cold_wildcard_admission

end StackGlue.Poll
