import StackProofs.Top.Glue.PollUdpColdWildcardEnqueue
import StackProofs.Top.Glue.PollUdpColdWildcardElim
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeCold
import StackProofs.Top.Glue.PollPublicUdpLifecycleLayerMatch
import StackProofs.Top.Glue.PollConfiguredUdpBundle

/-! # Concrete verified borrowed-fixture cold wildcard admission and continuation

Instantiates the complete single-wildcard admission lifecycle directly on the
verified cold builder-order borrowed `&mut [T]` fixture
(`StandardBorrowedSocketStartBeforeSync` + `standard_borrowed_cold_udp_pair_send_without_poll`
+ `borrow_cold_sync_sockets_slow`):
1. Cold `Udp.new` enters `UdpConfiguredStableRel`, and the two pre-poll
   wildcard `UdpSockets.bind` calls (`portA ≠ portB`) match `Udp.call .Bind`
   and enter `RetainedUdpBundleRel` (with empty TX queues);
2. Public facade `UdpSockets.send_slice` enters `ColdWildcardAdmissionRel` at
   `(0, 0)` in `.unchecked`, explicitly distinct from lower `Udp.call .Send`
   (which refuses every optionless send with `DoesNotFit`) and refuting
   `RetainedTableAccepted`;
3. Actual native `InterfaceOf.sync_sockets_slow` yields
   `RetainedUdpSyncReportReceipt` and promotes the tracked wildcard to
   `.syncedHeld` at `(0, 0)` with unchanged family-zero `local` and payload
   bytes (still refuting `RetainedTableAccepted` and `CheckedSource`), while
   installing `device_mtu = 1500#u32 = iface1.cx.device_ip_mtu`;
4. Actual native `Udp.prepare` selects `192.0.2.1 ≠ 0.0.0.0`, and actual native
   `Udp.emit` pops row 0, emits exact `Udp.Encodes` with `wireOut.val.drop 8 = data.val`,
   and re-enters `RetainedUdpBundleRel` on the post-emit borrowed state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardBorrowedExample

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev borrowUdpMemEx := borrowUdpMemory .Off
private abbrev borrowUdpSockMemEx := borrowUdpSocketsMemory .Off
private abbrev bMetaRead := borrowUdpMemEx.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMemEx.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMemEx.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMemEx.coreconvertAsMutSelf_PayloadSliceU8Inst
private abbrev BorrowRowEx := Socket (Slice Meta) (Slice U8)

private theorem borrow_udp_addresses_lawful : UdpAddressesLawful borrowUdpSockMemEx := by
  intro _ target _ hSet
  obtain rfl := Library.ok_inj hSet
  exact ⟨rfl, rfl, rfl⟩

private theorem borrow_iface1_sources_valid
    {s0 iface1 : iface.InterfaceOf R0 MB0}
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {stamp : time.Instant}
    (cfg : BareIpLoopbackConfigured s0 iface1 sources ports stamp) :
    StackUdpSourcesValid iface1.stack := by
  have hG4 : group4 0#u32 = ok false := by rw [UdpEffect.group4_eq]; rfl
  have hG6 : group6 0#u128 = ok false := by rw [UdpEffect.group6_eq]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cfg.sourcesEq]; exact fun _ => bareIpLoopbackAddr_not_group4
  · rw [cfg.sourcesEq]; exact fun h => (h rfl).elim
  · unfold addressListsOf
    simp only [Array.val_to_slice, cfg.addressesV4, cfg.sourcesEq, List.mem_cons, List.not_mem_nil, or_false]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨bareIpLoopbackAddr_not_group4, fun h => (bareIpLoopbackAddr_ne_zero h).elim⟩
    all_goals exact ⟨hG4, fun _ => rfl⟩
  · unfold addressListsOf
    simp only [Array.val_to_slice, cfg.addressesV6, List.mem_cons, List.not_mem_nil, or_false]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hG6

/-- End-to-end concrete verification of cold wildcard admission and
reached-source continuation on the verified cold borrowed `&mut [T]` bare-IP
loopback fixture (`StandardBorrowedSocketStartBeforeSync`): witnesses facade
enqueue, separate lower `Udp.call .Send` refusal (`DoesNotFit`), native
`sync_sockets_slow` with `RetainedUdpSyncReportReceipt`, native `Udp.prepare`
selecting `192.0.2.1 ≠ 0.0.0.0`, native `Udp.emit` producing exact `Udp.Encodes`
and payload bytes, and re-entry into `RetainedUdpBundleRel`. -/
theorem borrowed_cold_wildcard_admission_continuation_example
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (stamp : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (distinctPorts : portA ≠ portB)
    (data out outEmit : Slice U8) (nonempty : 0 < data.length)
    (fits : data.length ≤ 1452) (outEmitRoom : outEmit.length = 8 + data.length) :
    ∃ (iface0 iface1 : iface.InterfaceOf R0 MB0)
      (tcpHost : AppBorrowTcpHost) (udpState : AppBorrowUdpState)
      (ss s₁ s₂ s₃ s₄ s₅ sSync : AppBorrowSockets)
      (hA hB : sockets.UdpHandle) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
      (l₄ lSync : List RetainedUdpEvent) (h₄ hSync : List UdpPullHistoryItem)
      (occ : ColdWildcardOccurrence)
      (preRep postRep : List Ab) (addrs' : UdpAddresses)
      (uPre uSized uDrained uChecked : AppBorrowUdpState) (tMtu : AppBorrowTcpHost)
      (len : Usize) (uAfterEmit : AppBorrowUdpState) (wireOut : Slice U8),
      -- 1. Cold builder construction (`device_mtu = 0`, `HostConfig.ZERO`, `NONE`).
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ⟨[], none⟩ stamp =
        ok (some iface0, ⟨[], none⟩) ∧
      iface.InterfaceOf.set_ip_addrs iface0 bareIpLoopbackCidrs = ok (true, iface1) ∧
      StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss ∧
      -- 2. Pre-poll `add_udp` × 2, wildcard `bind` × 2 (entering `RetainedUdpBundleRel`),
      --    separate lower `Udp.call .Send = DoesNotFit`, and public `send_slice` enqueue.
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMemEx ss = ok (.Ok hA, s₁) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMemEx s₁ = ok (.Ok hB, s₂) ∧
      borrowedUdpBind s₂ hA portA = ok (.Ok (), s₃) ∧
      borrowedUdpBind s₃ hB portB = ok (.Ok (), s₄) ∧
      RetainedUdpBundleRel borrowUdpMemEx c₀ facts₀ 2#usize s₄.udp.udp l₄ h₄ ∧
      (∀ (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
          (sendOut : Slice U8), req.options.val = [] →
        Udp.call borrowUdpMemEx s₄.udp.udp now (.Send req) sendOut =
          ok (some (.Sent (.Refused .DoesNotFit)), s₄.udp.udp, sendOut)) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
        borrowedUdpSend s₄ st hA data ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), s₅)) ∧
      occ.slot = 0#usize ∧ occ.family = .v4 ∧ occ.srcPort = portA ∧ occ.dstPort = portB ∧
      occ.remote = .V4 borrowedBareIpLoopbackOctets ∧ occ.payload = data.val ∧
      ColdWildcardAdmissionRel borrowUdpMemEx c₀ facts₀ 2#usize s₅.udp.udp l₄ h₄
        occ 0 .unchecked [.enqueueUnchecked occ 0] ∧
      (∀ qAny taggedAny, ¬ RetainedTableAccepted borrowUdpMemEx (cfgWithLive c₀ none) qAny 2#usize s₅.udp.udp taggedAny) ∧
      -- 3. Native `sync_sockets_slow` with `RetainedUdpSyncReportReceipt` promoting `.unchecked -> .syncedHeld`.
      RetainedUdpSyncReportReceipt borrowTcpSocketsMemory borrowUdpSockMemEx iface1
        (clockedSockets s₅ iface1.stack.last_now) sSync addrs' uPre uSized uDrained uChecked tMtu preRep postRep ∧
      sSync.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      sSync.udp.udp.source4 = bareIpLoopbackCidr.address ∧
      ColdWildcardAdmissionRel borrowUdpMemEx c₀ facts₀ 2#usize sSync.udp.udp lSync hSync
        occ 0 .syncedHeld
        [.enqueueUnchecked occ 0, .syncPromoteHeld occ 0 0
          { s4 := bareIpLoopbackCidr.address, s6 := 0#u128,
            addrs := addressListsOf iface1.stack.addresses, z4 := 1480#usize, z6 := 1460#usize }] ∧
      -- 4. Native `Udp.prepare` selects `192.0.2.1 ≠ 0.0.0.0`, and native `Udp.emit` pops row 0,
      --    emits exact `Udp.Encodes` and payload bytes, and re-enters `RetainedUdpBundleRel`.
      addresses.Address.V4 borrowedBareIpLoopbackOctets ≠ coldWildcardZeroAddr .v4 ∧
      len.val = 8 + data.length ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare borrowUdpMemEx
        sSync.udp.udp iface1.stack.last_now =
        ok (some
          { len := len, least := 0#usize
            requested :=
              { source := .V4 borrowedBareIpLoopbackOctets
                destination := .V4 borrowedBareIpLoopbackOctets
                protocol := PROTOCOL, tos := 0#u8, hop_limit := none, df_mode := .Want
                options := (), payload := UScalar.cast .U32 len
                receiver_limit := none, initializing := false } },
          { sSync.udp.udp with chosen := 0#usize }) ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit borrowUdpMemEx
        { sSync.udp.udp with chosen := 0#usize } iface1.stack.last_now outEmit =
        ok (uAfterEmit, wireOut) ∧
      wireOut.length = 8 + data.length ∧
      wireOut.val.drop 8 = data.val ∧
      Udp.Encodes
        { addrs := emittedUdpIpv4Addrs borrowedBareIpLoopbackOctets borrowedBareIpLoopbackOctets }
        ⟨portA.val, portB.val, octs data.val⟩ (octs wireOut.val) ∧
      RetainedUdpBundleRel borrowUdpMemEx c₀ facts₀ 2#usize uAfterEmit lSync hSync ∧
      ∃ iface2 s₆ pkt udpOut d,
        s₆.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
        Poll1EgressOut iface1 iface2 s₅ s₆ pkt udpOut data portA portB d ∧
        RetainedUdpBundleRel borrowUdpMemEx c₀ facts₀ 2#usize s₆.udp.udp lSync hSync := by
  obtain ⟨iface0, iface1, cfg⟩ := bare_ip_loopback_configured sources ports stamp
  obtain ⟨tcpHost, udpState, ss, start⟩ := standard_borrowed_socket_start_before_sync id tcpKey udpKey
  have hRemoteValid : core.num.U32.from_be_bytes borrowedBareIpLoopbackOctets ≠ 0#u32 := by
    rw [borrowedBareIpLoopbackOctets_from_be_bytes]; decide
  obtain ⟨hA, hB, s₁, s₂, s₃, s₄, s₅, qTx, mPre, met, pay,
    hAdd1, hAdd2, hBind1, hBind2, hSend, hColdCallSend,
    _, _, _, _, _, hTcp5, hGen0, _, _, hUdpCount, _, _, _, hUdp5,
    hView5, hLoc5, hRem5, hPort5, hEnt5, hOct5, _, _, _, _, _, _,
    hS2Udp, hS3Udp, hS4Udp, hRowOfA2, hRowOfB3, hRowOfA4⟩ :=
    standard_borrowed_cold_udp_pair_send_without_poll start portA portB nonzeroA nonzeroB distinctPorts
      borrowedBareIpLoopbackOctets hRemoteValid data out nonempty fits
  -- Establish `UdpConfiguredStableRel` on `ss.udp.udp` and advance across the two `bind` calls.
  have storage := borrowUdpStorageLaws .Off
  have hEntriesLaw := borrowUdpEntriesLawful .Off
  have hStartUdp : Udp.new borrowUdpMemEx concreteUdpCfg (coldBorrowedUdpHost udpKey)
      coldBorrowedUdpArenas = ok (some ss.udp.udp) := by
    have hF := socket_set_new_fields start.sockNew
    rw [hF.udpLayerEq]; exact start.udpNew
  obtain ⟨c₀, n, facts₀, _, hLf, _, _, hRel0⟩ :=
    udpConfiguredStableRel_of_new borrowUdpMemEx storage.rows concreteUdpCfg
      (coldBorrowedUdpHost udpKey) coldBorrowedUdpArenas ss.udp.udp hStartUdp
  have hN2 : n = 2#usize := by
    obtain ⟨_, _, st⟩ := hRel0
    have hCnt2 : borrowUdpMemEx.fictionet_corelayerRowsSelf_RowsSocketInst.count ss.udp.udp.rows = ok 2#usize := by
      rw [start.udpRows]
      simp [borrowUdpMemEx, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        concreteUdpArenas, mkSlice_len [concreteEmptySocket, concreteEmptySocket] (by decide) 2#usize rfl]
    exact Library.ok_inj (st.body.sim.count.symm.trans hCnt2)
  subst n
  -- Extract `UdpSockets.bind` calls from `borrowedUdpBind`.
  have hBind1Sock : sockets.udp_calls.UdpSockets.bind borrowUdpSockMemEx s₂.udp hA { address := none, port := portA } =
      ok (.Ok (), s₃.udp) := by
    unfold borrowedUdpBind at hBind1
    obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv hBind1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    obtain ⟨⟨res, uOut⟩, hCall, hRet⟩ := Library.bind_ok_inv h2
    obtain ⟨hOk, hS3⟩ := Prod.mk.inj (Library.ok_inj hRet)
    have hU : s₃.udp = uOut := by rw [← hS3]
    exact hCall.trans (congrArg ok (Prod.ext hOk hU.symm))
  have hBind2Sock : sockets.udp_calls.UdpSockets.bind borrowUdpSockMemEx s₃.udp hB { address := none, port := portB } =
      ok (.Ok (), s₄.udp) := by
    unfold borrowedUdpBind at hBind2
    obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv hBind2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    obtain ⟨⟨res, uOut⟩, hCall, hRet⟩ := Library.bind_ok_inv h2
    obtain ⟨hOk, hS4⟩ := Prod.mk.inj (Library.ok_inj hRet)
    have hU : s₄.udp = uOut := by rw [← hS4]
    exact hCall.trans (congrArg ok (Prod.ext hOk hU.symm))
  have hSendSock : ∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
      sockets.udp_calls.UdpSockets.send_slice borrowUdpSockMemEx s₄.udp st hA data
        ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), s₅.udp) := by
    intro RS MS st hSrc
    have hSend := hSend RS MS st hSrc
    unfold borrowedUdpSend at hSend
    obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv hSend
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    obtain ⟨⟨res, uOut⟩, hCall, hRet⟩ := Library.bind_ok_inv h2
    obtain ⟨hOk, hS5⟩ := Prod.mk.inj (Library.ok_inj hRet)
    have hU : s₅.udp = uOut := by rw [← hS5]
    exact hCall.trans (congrArg ok (Prod.ext hOk hU.symm))
  let rowA0 : BorrowRowEx := { concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked }
  let rowB0 : BorrowRowEx := { concreteEmptySocket with port := portB, checked4 := .Unchecked, checked6 := .Unchecked }
  have hRowLookup2 : ∀ (r0 r1 : BorrowRowEx) (j : Usize) (sk : BorrowRowEx),
      (udpRowsOf borrowUdpSockMemEx).row (mkSlice [r0, r1] (by simp)) j = ok (some sk) →
      (j = 0#usize ∧ sk = r0) ∨ (j = 1#usize ∧ sk = r1) := by
    intro r0 r1 j sk hR
    simp only [udpRowsOf, borrowUdpSockMemEx, borrowUdpSocketsMemory, borrowUdpMemory,
      layer.Rows.Blanket, layer.Rows.Blanket.row, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice.as_ref, core.slice.Slice.get,
      core.slice.index.Usize.get, slice_getElem?_eq_val, Std.bind_ok, mkSlice_val] at hR
    have hGet := Library.ok_inj hR
    match hj : j.val with
    | 0 =>
      rw [hj] at hGet; simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      exact Or.inl ⟨UScalar.eq_of_val_eq hj, hGet.symm⟩
    | 1 =>
      rw [hj] at hGet; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hGet
      exact Or.inr ⟨UScalar.eq_of_val_eq hj, hGet.symm⟩
    | k + 2 =>
      rw [hj] at hGet; simp only [List.getElem?_cons_succ, List.getElem?_nil] at hGet; cases hGet
  have hCnt2Of : ∀ (r0 r1 : BorrowRowEx),
      (udpRowsOf borrowUdpSockMemEx).count (mkSlice [r0, r1] (by simp)) = ok 2#usize := by
    intro r0 r1
    simp [udpRowsOf, borrowUdpSockMemEx, borrowUdpSocketsMemory, borrowUdpMemory,
      layer.Rows.Blanket, layer.Rows.Blanket.count, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice.as_ref, mkSlice_len [r0, r1] (by simp) 2#usize rfl]
  -- Advance `UdpConfiguredStableRel` across both wildcard binds via `udpSockets_bind_eq_udp_call`.
  obtain ⟨bo1, hCallBind1⟩ := udpSockets_bind_eq_udp_call storage.rows 0#u64 out
    (by rw [hS2Udp, start.udpRows]; exact hCnt2Of concreteEmptySocket concreteEmptySocket)
    hRowOfA2 (by decide)
    (fun j _ hj => by exfalso; change j.val < 0 at hj; omega)
    (fun _ h => by cases h)
    (fun j s _ _ hR hP => by
      rw [hS2Udp, start.udpRows] at hR
      rcases hRowLookup2 _ _ j s hR with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact (hP rfl).elim)
    hBind1Sock
  obtain ⟨bo2, hCallBind2⟩ := udpSockets_bind_eq_udp_call storage.rows 0#u64 out
    (by rw [hS3Udp]; exact hCnt2Of rowA0 concreteEmptySocket)
    hRowOfB3 (by decide)
    (fun j s hj hR => by
      rw [hS3Udp] at hR
      rcases hRowLookup2 _ _ j s hR with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact nonzeroA
      · exfalso; change 1 < 1 at hj; omega)
    (fun _ h => by cases h)
    (fun j s rp _ hR hP hRp => by
      rw [hS3Udp] at hR
      rcases hRowLookup2 _ _ j s hR with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp only [UdpEffect.socket_receive_port_eq] at hRp
        obtain rfl := Library.ok_inj hRp
        simp [overlaps, port_family, concreteEmptySocket, distinctPorts]
      · exact (hP rfl).elim)
    hBind2Sock
  have hMetas := UdpLayerRfc.Lawful.of_chain storage.metas
  have hRowsOk := udpRowsOkOfLawful storage.rows
  have hRel2 : UdpConfiguredStableRel borrowUdpMemEx c₀ facts₀ 2#usize s₂.udp.udp [] [] := by
    rw [hS2Udp]; exact hRel0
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
  have hAcc4 : RetainedTableAccepted borrowUdpMemEx (cfgWithLive c₀ q4.live) q4.res 2#usize s₄.udp.udp tagged4 := by
    intro i sock hi hR
    have hTx0 : sock.tx.len = 0#usize := by
      rw [hS4Udp] at hR
      rcases hRowLookup2 _ _ i sock hR with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    obtain ⟨es, met4, pay4, hTx4⟩ := (st4.body.fifo i sock hi hR).tx
    have hEsLen : es.length = 0 := by have := hTx4.view.len; rw [hTx0] at this; exact this.symm
    have hPendLen : (pendingAtRow i tagged4).length = 0 := by
      simpa only [List.length_map, hEsLen] using (List.Forall₂.length_eq hTx4.sends).symm
    exact ⟨es, met4, pay4, hTx4.view, by omega, fun k hk => by omega⟩
  let l₄ : List RetainedUdpEvent := (evA ++ evB).map RetainedUdpEvent.configured
  let h₄ : List UdpPullHistoryItem :=
    [.above (.call (.inl (.Bind reqA, out))), .up (.answer (.inl (ansA, out))),
     .above (.call (.inl (.Bind reqB, out))), .up (.answer (.inl (ansB, out)))]
  have hRet4 : RetainedUdpBundleRel borrowUdpMemEx c₀ facts₀ 2#usize s₄.udp.udp l₄ h₄ :=
    ⟨q4, tagged4, RetainedUdpBundleState.of_configuredStable st4 hAcc4⟩
  -- Step 2: Public `send_slice` enters `ColdWildcardAdmissionRel` at `(0, 0)` in `.unchecked`.
  have hRow40 : (udpRowsOf borrowUdpSockMemEx).row s₄.udp.udp.rows 0#usize = ok (some rowA0) := by
    rw [hS4Udp]
    simp [udpRowsOf, borrowUdpSockMemEx, borrowUdpSocketsMemory, borrowUdpMemory,
      layer.Rows.Blanket, layer.Rows.Blanket.row, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice.as_ref, core.slice.Slice.get,
      core.slice.index.Usize.get, mkSlice_val]
    rfl
  obtain ⟨occ, pos, hOccSlot, hOccSrc, hOccDst, hOccRem, hOccPay, hWc5Raw, _⟩ :=
    coldWildcardAdmission_of_send_slice storage hEntriesLaw hRet4 hRowOfA4 (by decide) hRow40 rfl rfl
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (hSendSock _ _ iface1.stack (by rw [cfg.sourcesEq]; decide))
  have hOccFam : occ.family = .v4 := by
    cases hF : occ.family with
    | v4 => rfl
    | v6 =>
      have hR := occ.remoteOk; rw [hF] at hR
      obtain ⟨_, hV6, _⟩ := hR; rw [hOccRem] at hV6; cases hV6
  have hPos0 : pos = 0 := by
    obtain ⟨_, _, st5⟩ := hWc5Raw
    obtain ⟨sk5, hR5, hW5⟩ := st5.body.fifoAtSlot
    obtain ⟨esB, mWc, esA, _, _, hTx5⟩ := hW5.tx
    rw [hOccSlot, hUdp5] at hR5
    rcases hRowLookup2 _ _ 0#usize sk5 hR5 with ⟨_, rfl⟩ | ⟨h01, _⟩
    · have hL1 : qTx.len.val = 1 := by simpa using hView5.len
      have hL2 : qTx.len.val = (esB ++ [mWc] ++ esA).length := hTx5.view.len
      have hPosEq := hTx5.posEq
      simp only [List.length_append, List.length_singleton] at hL2; omega
    · cases h01
  subst hPos0
  have hNotAcc5 : ∀ qAny taggedAny,
      ¬ RetainedTableAccepted borrowUdpMemEx (cfgWithLive c₀ none) qAny 2#usize s₅.udp.udp taggedAny := by
    intro qAny taggedAny hAcc
    have hR50 : borrowUdpMemEx.fictionet_corelayerRowsSelf_RowsSocketInst.row s₅.udp.udp.rows 0#usize =
        ok (some { concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked, tx := qTx }) := by
      rw [hUdp5]
      simp [borrowUdpMemEx, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
        core.convert.AsRefMut.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        core.slice.Slice.get, core.slice.index.Usize.get, mkSlice_val]
    obtain ⟨es, met', pay', hV', hLen, hEntAcc⟩ := hAcc 0#usize _ (by decide) hR50
    obtain ⟨rfl, rfl, rfl⟩ := view_det hView5 hV'
    have h0 := hEntAcc 0 (by exact Nat.zero_lt_succ 0) (by rw [← hLen]; exact Nat.zero_lt_succ 0)
    have hw : WildcardPlaceholderEntry mPre :=
      ⟨by rw [hLoc5]; decide, ⟨⟨portA, .Unchecked, 0#u8, none, .Want⟩, hEnt5⟩⟩
    exact wildcard_placeholder_not_accepted hw h0
  -- Step 3: Native `sync_sockets_slow` yields `RetainedUdpSyncReportReceipt` and promotes `.unchecked -> .syncedHeld`.
  have hMLen : mPre.len.val = data.length := by
    have hO : (UdpQueue.octetsOf pay.val mPre).length = data.val.length := congrArg List.length hOct5
    rcases hView5.layout with ⟨u', w', hs⟩
    have hS := hs.split; simp only [List.map_nil] at hS
    have hFits := hs.fits
    cases u' with
    | nil => exact (hs.nonempty rfl).elim
    | cons r rs =>
      simp only [List.cons_append, List.cons.injEq] at hS; obtain ⟨rfl, -⟩ := hS
      have hPL : pay.val.length = pay.length := rfl
      have hDL : data.val.length = data.length := rfl
      have := UdpRing.lastEnd_ge (UdpQueue.run mPre) rs hs.contig; dsimp [UdpQueue.run] at this hFits
      simp only [UdpQueue.octetsOf, List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : mPre.len.val ≤ pay.val.length - mPre.offset.val)] at hO
      omega
  obtain ⟨qTx', metSync, sSync, hSyncRun, _, _, _, _, _, hSyncMtuEq,
    _, _, _, _, _, hSyncUdp, hViewSync, hMSyncLoc, _, _, hMSyncEnt, _⟩ :=
    borrow_cold_sync_sockets_slow (s₅ := (clockedSockets s₅ iface1.stack.last_now)) cfg
      (by rw [clockedSockets_udp, hUdp5]) (by rw [clockedSockets_config_gen, hGen0])
      (by rw [clockedSockets_udp, hUdp5]; exact start.udpSendErr)
      (by rw [clockedSockets_udp, hUdp5]; exact start.udpDeferredAt)
      (by change s₅.tcp.host.deferred_mask = 0#u8; rw [hTcp5]; exact start.tcpDeferredMask)
      hView5 hLoc5 hRem5 hEnt5 (by omega)
  rw [clockedSockets_udp] at hSyncUdp
  obtain ⟨preRep, postRep, addrs', uPre, uSized, uDrained, uChecked, tMtu,
    hReceipt, hOutcome, hSyncQuiet⟩ :=
    coldWildcardAdmission_sync_sockets_slow storage borrow_udp_addresses_lawful hLf.send_facts
      (borrow_iface1_sources_valid cfg) (Or.inl rfl) (ss := (clockedSockets s₅ iface1.stack.last_now)) hWc5Raw hSyncRun
  have hLiveEq :
      ({ s4 := UdpEffect.source4Of iface1.stack.sources.1 (addressListsOf iface1.stack.addresses),
         s6 := iface1.stack.sources.2,
         addrs := addressListsOf iface1.stack.addresses,
         z4 := iface1.stack.sizes.1,
         z6 := iface1.stack.sizes.2 } : UdpLiveCfg) =
      { s4 := bareIpLoopbackCidr.address, s6 := 0#u128,
        addrs := addressListsOf iface1.stack.addresses, z4 := 1480#usize, z6 := 1460#usize } := by
    have hSrc4 : UdpEffect.source4Of iface1.stack.sources.1 (addressListsOf iface1.stack.addresses) =
        bareIpLoopbackCidr.address := by
      rw [cfg.sourcesEq]
      unfold UdpEffect.source4Of addressListsOf
      simp [cfg.addressesV4, Array.val_to_slice]
      decide
    have hSrc6 : iface1.stack.sources.2 = 0#u128 := by rw [cfg.sourcesEq]
    have hZ4 : iface1.stack.sizes.1 = 1480#usize := by rw [cfg.sizesEq]
    have hZ6 : iface1.stack.sizes.2 = 1460#usize := by rw [cfg.sizesEq]
    simp [hSrc4, hSrc6, hZ4, hZ6]
  have hFbTrue : coldWildcardFallbackOk occ.family bareIpLoopbackCidr.address 0#u128 = true := by
    rw [hOccFam]; decide
  have hRowSync0 : borrowUdpMemEx.fictionet_corelayerRowsSelf_RowsSocketInst.row sSync.udp.udp.rows 0#usize =
      ok (some { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx' }) := by
    rw [hSyncUdp]
    simp [borrowUdpMemEx, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
      core.convert.AsRefMut.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.Usize.get, mkSlice_val]
  -- Eliminate `.droppedBeforePrepare`, `.stayedUnchecked`, and `.lostFallbackToUnchecked`.
  have hPromoted : ∃ es,
      ColdWildcardAdmissionRel borrowUdpMemEx c₀ facts₀ 2#usize sSync.udp.udp (l₄ ++ es)
        (h₄ ++ pullHistoryOfReports (preRep ++ postRep)) occ 0 .syncedHeld
        [.enqueueUnchecked occ 0, .syncPromoteHeld occ 0 0
          { s4 := bareIpLoopbackCidr.address, s6 := 0#u128,
            addrs := addressListsOf iface1.stack.addresses, z4 := 1480#usize, z6 := 1460#usize }] := by
    rw [hLiveEq] at hOutcome
    cases hOutcome with
    | droppedBeforePrepare _ _ _ _ hEntered _ _ =>
      exfalso
      obtain ⟨qS, tagS, stS⟩ := hEntered
      obtain ⟨es, _, _, hV, hLen, hEnt⟩ := stS.body.toTableAccepted 0#usize _ (by decide) hRowSync0
      obtain ⟨rfl, rfl, rfl⟩ := view_det hViewSync hV
      have h0 := hEnt 0 (by exact Nat.zero_lt_succ 0) (by rw [← hLen]; exact Nat.zero_lt_succ 0)
      rcases h0.origin with ⟨o, hn | hn, _, _, _⟩ | ⟨_, _, _, hn, _, _⟩
      · cases (Entry.Outbound.inj (hMSyncEnt.symm.trans hn)).2.1
      · cases (Entry.Outbound.inj (hMSyncEnt.symm.trans hn)).2.1
      · have hz : (toAddress ({ mPre with entry := .Outbound portA .Held 0#u8 none .Want }).local).zero = true := by
          change (toAddress mPre.local).zero = true
          rw [hLoc5]; decide
        change (toAddress mPre.local).zero = false at hn
        change (toAddress mPre.local).zero = true at hz
        rw [hz] at hn
        cases hn
    | promotedHeld es pos' hPosLe _ hStill =>
      have hP0 : pos' = 0 := Nat.eq_zero_of_le_zero hPosLe
      subst hP0; exact ⟨es, hStill⟩
    | stayedUnchecked _ _ _ _ hFbOff _ =>
      rw [hFbTrue] at hFbOff; cases hFbOff
    | lostFallbackToUnchecked _ _ hWasHeld _ _ _ =>
      cases hWasHeld
  obtain ⟨esSync, hWcSync⟩ := hPromoted
  -- Step 4: Native `Udp.prepare` selects `192.0.2.1 ≠ 0.0.0.0`, and `Udp.emit` pops row 0 and re-enters `RetainedUdpBundleRel`.
  have hSyncS4 : sSync.udp.udp.source4 = bareIpLoopbackCidr.address := by rw [hSyncUdp]
  have hSyncS6 : sSync.udp.udp.source6 = 0#u128 := by rw [hSyncUdp]
  have hSyncZ4 : sSync.udp.udp.size4_max = 1480#usize := by rw [hSyncUdp]
  have hSyncZ6 : sSync.udp.udp.size6_max = 1460#usize := by rw [hSyncUdp]
  have hSyncIdle : sSync.udp.udp.deferred_at = core.num.U64.MAX := by
    rw [hSyncUdp, hUdp5]; exact start.udpDeferredAt
  have hNextSync : Udp.next_sender borrowUdpMemEx sSync.udp.udp = ok (some 0#usize) := by
    have hTurn0 : sSync.udp.udp.turn = 0#usize := by rw [hSyncUdp, hUdp5]; exact start.udpTurn
    have hCntSync : borrowUdpMemEx.fictionet_corelayerRowsSelf_RowsSocketInst.count sSync.udp.udp.rows = ok 2#usize := by
      rw [hSyncUdp]; exact hCnt2Of _ _
    have hLen : 0#usize < qTx'.len := by
      change 0 < qTx'.len.val
      rw [hViewSync.len]
      exact Nat.zero_lt_succ 0
    have hLt2 : (0#usize : Usize) < 2#usize := by decide
    unfold Udp.next_sender
    simp only [hCntSync, hTurn0, hLt2, ↓reduceIte, Std.bind_ok]
    unfold Udp.next_sender_loop
    simp only [hLt2, ↓reduceIte, hRowSync0, Std.bind_ok, hLen]
  have hLenBound : 8 + occ.payload.length ≤ Udp.maxLength := by
    rw [hOccPay]
    unfold Udp.maxLength
    change 8 + data.length ≤ 65535
    omega
  let payloadLen : Usize := UScalar.ofNatCore occ.payload.length (by
    unfold Udp.maxLength at hLenBound
    scalar_tac)
  have hDataLen : payloadLen.val = data.length := by
    dsimp only [payloadLen]
    rw [UScalar.ofNatCore_val_eq, hOccPay]
  have hFitsSync : fits_family occ.remote payloadLen
      sSync.udp.udp.size4_max sSync.udp.udp.size6_max = ok true := by
    rw [hOccRem, hSyncZ4, hSyncZ6]
    change fictionet_layer_udp.fits payloadLen LENGTH4_MAX 1480#usize = ok true
    obtain ⟨b, run, hSpec⟩ := UdpLayerSend.fits_spec payloadLen LENGTH4_MAX 1480#usize (by rw [UdpLayerSend.length4_val]; decide)
    have yes : b = true := hSpec.2 (by
      rw [hDataLen, UdpLayerSend.length4_val]
      change data.length + 8 ≤ 65515 ∧ data.length + 8 ≤ 1480
      omega)
    rwa [yes] at run
  have hToBe : core.num.U32.to_be_bytes bareIpLoopbackCidr.address = borrowedBareIpLoopbackOctets := by
    apply Std.Array.ext
    rw [CodecMeaning.u32_to_be_bytes]
    rfl
  have hResAddrEq : coldWildcardResolvedAddr occ.family sSync.udp.udp.source4 sSync.udp.udp.source6 =
      .V4 borrowedBareIpLoopbackOctets := by
    rw [hOccFam, hSyncS4]
    simp only [coldWildcardResolvedAddr, hToBe]
  have hHeaderFields : occ.hop = none ∧ occ.df = .Want := by
    obtain ⟨_, _, stS⟩ := hWcSync
    obtain ⟨skS, hRS, _, hWS⟩ := stS.body.fifoAtSlot
    obtain ⟨esB, mW, _, _, _, hTxW⟩ := hWS.tx
    have hBNil : esB = [] := List.eq_nil_of_length_eq_zero hTxW.posEq
    subst hBNil
    rw [hOccSlot] at hRS
    obtain rfl := Option.some.inj (Library.ok_inj (hRS.symm.trans hRowSync0))
    have hEqV : mW :: _ = [{ mPre with entry := .Outbound portA .Held 0#u8 none .Want }] :=
      (view_det (by simpa using hTxW.view) hViewSync).1
    have hEqM := (List.cons.inj hEqV).1
    have hE := hTxW.entry.entryEq
    rw [hEqM, hMSyncEnt] at hE
    have hFields := Entry.Outbound.inj hE
    exact ⟨hFields.2.2.2.1.symm, hFields.2.2.2.2.symm⟩
  obtain ⟨hHopNone, hDfWant⟩ := hHeaderFields
  obtain ⟨hNeZero, len, hLenVal, hPrep, hWcPrep⟩ :=
    coldWildcardAdmission_prepare_select_source (now := iface1.stack.last_now)
      hWcSync hSyncQuiet hSyncIdle (by rw [hOccSlot]; exact hNextSync) hLenBound hFitsSync
  obtain ⟨uAfterEmit, wireOut, hEmit, hWLen, hWDrop, hWEnc, _, _, _, hRetAfterEmit⟩ :=
    coldWildcardAdmission_emit_enters_retained storage.rows (now := iface1.stack.last_now)
      hWcPrep (by rw [hOccSlot]; scalar_tac) hLenBound (by rw [hOccPay]; exact outEmitRoom)
  rw [hResAddrEq, hOccFam] at hNeZero
  rw [hOccPay] at hLenVal hWLen hWDrop
  rw [hResAddrEq, hOccRem, hOccSlot, hHopNone, hDfWant] at hPrep
  rw [hOccSlot] at hEmit
  rw [hOccFam, hSyncS4, hOccRem, hOccSrc, hOccDst, hOccPay] at hWEnc
  simp only [coldWildcardEmittedAddrs, hToBe] at hWEnc
  obtain ⟨iface2, sameSync, s₆, pkt, udpOut, d, sameRun,
    _, _, _, _, _, _, _, _, _, _, _, _, _, publicMtu, publicPoll, nativeEmit⟩ :=
    borrowed_udp_cold_poll1_egress cfg start hTcp5 hGen0 hUdpCount hUdp5
      hView5 hLoc5 hRem5 hPort5 hEnt5 hOct5 fits
  have hSame : sameSync = sSync := Library.ok_inj (sameRun.symm.trans hSyncRun)
  subst sameSync
  obtain ⟨scratch, hScratchLen, hNativeEmit⟩ := nativeEmit
  obtain ⟨emitted, frame, hActualEmit, _, _, _, _, _, _, hActualRetained⟩ :=
    coldWildcardAdmission_emit_enters_retained storage.rows (now := iface1.stack.last_now)
      hWcPrep (by rw [hOccSlot]; scalar_tac) hLenBound (by rw [hOccPay]; exact hScratchLen)
  rw [hOccSlot] at hActualEmit
  have hSameEmitted : emitted = s₆.udp.udp :=
    congrArg Prod.fst (Library.ok_inj (hActualEmit.symm.trans hNativeEmit))
  subst emitted
  refine ⟨iface0, iface1, tcpHost, udpState, ss, s₁, s₂, s₃, s₄, s₅, sSync,
    hA, hB, c₀, facts₀, l₄, l₄ ++ esSync, h₄, h₄ ++ pullHistoryOfReports (preRep ++ postRep),
    occ, preRep, postRep, addrs', uPre, uSized, uDrained, uChecked, tMtu,
    len, uAfterEmit, wireOut,
    cfg.ifaceNew, cfg.ifaceSetIpAddrs, start,
    hAdd1, hAdd2, hBind1, hBind2, hRet4, hColdCallSend, hSend,
    hOccSlot, hOccFam, hOccSrc, hOccDst, hOccRem, hOccPay,
    hWc5Raw, hNotAcc5,
    hReceipt, hSyncMtuEq, hSyncS4, hWcSync,
    hNeZero, hLenVal, hPrep, hEmit, hWLen, hWDrop, hWEnc, hRetAfterEmit,
    iface2, s₆, pkt, udpOut, d, publicMtu, publicPoll, hActualRetained⟩

end ColdWildcardBorrowedExample

#print axioms borrowed_cold_wildcard_admission_continuation_example

end StackGlue.Poll
