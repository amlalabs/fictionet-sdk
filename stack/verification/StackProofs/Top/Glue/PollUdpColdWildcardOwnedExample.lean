import StackProofs.Top.Glue.PollUdpColdWildcardOwnedAdmission
import StackProofs.Top.Glue.PollUdpColdWildcardElim
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeSync

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev ownedUdpMem := vecUdpMemory .Off
private abbrev ownedUdpSockMem := vecUdpSocketsMemory .Off

private theorem owned_iface_sources_valid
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


/-- The actual owned cold first poll selects the reached local source,
transmits the queued datagram, and returns its UDP state to the retained
relation on the very same public device write. -/
theorem owned_cold_wildcard_public_poll_returns_retained
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (stamp : time.Instant) (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (distinctPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (fresh configured polled : iface.InterfaceOf R0 MB0)
      (ss s₁ s₂ s₃ s₄ queued synced final : AppVecSockets)
      (a b : sockets.UdpHandle) (frame : Slice U8) (packet : FictionetSpec.Ip.Ipv4Datagram)
      (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (l l' : List RetainedUdpEvent)
      (h h' : List UdpPullHistoryItem) (occ : ColdWildcardOccurrence),
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.set_ip_addrs fresh bareIpLoopbackCidrs = ok (true, configured) ∧
      StandardOwnedSocketStartBeforeSync id tcpKey udpKey ss ∧
      StandardOwnedUdpPair ss s₁ s₂ a b ∧
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
        ownedUdpSend s₄ st a data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
      RetainedUdpBundleRel ownedUdpMem c₀ facts₀ 2#usize s₄.udp.udp l h ∧
      occ.slot = 0#usize ∧ occ.payload = data.val ∧
      ColdWildcardAdmissionRel ownedUdpMem c₀ facts₀ 2#usize queued.udp.udp l h occ 0 .unchecked
        [.enqueueUnchecked occ 0] ∧
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory ownedUdpSockMem configured
        (clockedSockets queued configured.stack.last_now) = ok synced ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory ownedUdpSockMem
        configured stamp ⟨[], none⟩ queued = ok (.SocketStateChanged, polled, ⟨[frame], none⟩, final) ∧
      final.tcp.host.device_mtu = configured.cx.device_ip_mtu ∧
      FictionetSpec.Ip.Ipv4Encodes packet (octs frame.val) ∧
      (frame.val.drop 20).drop 8 = data.val ∧
      Udp.Encodes { addrs := bareIpLoopbackUdpAddresses }
        ⟨portA.val, portB.val, octs data.val⟩ packet.payload ∧
      RetainedUdpBundleRel ownedUdpMem c₀ facts₀ 2#usize final.udp.udp l' h' := by
  obtain ⟨fresh, configured, ss, s₁, s₂, s₃, s₄, queued, synced, a, b, rowA, rowB, m, met, pay, _,
    ifaceNew, configure, _, _, _, _, _, start, pair, bindA, bindB, send, _, sync,
    rows, source4, source6, _, size4, size6, _, _, _, _, _, _, _, emptyB,
    localAddr, _, _, _, ⟨_, _, held, _, _, _, _⟩, view, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, run⟩ :=
    bare_ip_loopback_owned_send_and_sync sources ports stamp id tcpKey udpKey portA portB
      nonzeroA nonzeroB distinctPorts data nonempty fits 0#u32
  obtain ⟨polled, _, final, _, frame, packet,
    _sentStep, _sentRows, _drained, _sentRx, _entries, _finalUdp, _gen,
    finalMtu, _nextFrame, publicPoll, _frameLength, ipEnc,
    _ihl, _ipLen, _df, _mf, _offset, _proto, _src, _dst, _packetBytes,
    payload, udpEnc, _receiveRun, noDeferred, scratch, _udpWire, scratchLength, nativeEmit, _⟩ := run
  have remoteValid : core.num.U32.from_be_bytes bareIpLoopbackOctets ≠ 0#u32 := by
    unfold bareIpLoopbackOctets
    rw [AddressOctets.u32_from_to]
    decide
  obtain ⟨s₃', s₄', queued', c₀, facts₀, l, h, occ, bindA', bindB', send', retained, layerFacts,
    slot, family, src, dst, remote, bytes, admitted⟩ :=
    owned_cold_wildcard_admission start pair portA portB nonzeroA nonzeroB distinctPorts
      bareIpLoopbackOctets remoteValid data nonempty fits
  have eq₃ : s₃' = s₃ := (Prod.mk.inj (Library.ok_inj (bindA'.symm.trans bindA))).2
  subst s₃'
  have eq₄ : s₄' = s₄ := (Prod.mk.inj (Library.ok_inj (bindB'.symm.trans bindB))).2
  subst s₄'
  obtain ⟨fresh', configured', cfg⟩ := bare_ip_loopback_configured sources ports stamp
  have eqFresh : fresh' = fresh := Option.some.inj (Prod.mk.inj (Library.ok_inj (cfg.ifaceNew.symm.trans ifaceNew))).1
  subst fresh'
  have eqConfigured : configured' = configured := (Prod.mk.inj (Library.ok_inj (cfg.ifaceSetIpAddrs.symm.trans configure))).2
  subst configured'
  have hSrc : configured.stack.sources.1 ≠ 0#u32 := by rw [cfg.sourcesEq]; decide
  have eqQueued : queued' = queued := (Prod.mk.inj (Library.ok_inj
    ((send' _ _ configured.stack hSrc).symm.trans (send _ _ configured.stack hSrc)))).2
  subst queued'
  let storage := vecUdpStorageLaws .Off
  have sourcesValid := owned_iface_sources_valid cfg
  obtain ⟨pre, post, _, _, _, _, _, _, _, outcome, noError⟩ :=
    coldWildcardAdmission_sync_sockets_slow storage (vecUdpSocketsMemory_addressesLawful .Off) layerFacts.send_facts
      sourcesValid (Or.inl rfl) (ss := clockedSockets queued configured.stack.last_now) admitted sync
  let live : UdpLiveCfg :=
    { s4 := UdpEffect.source4Of configured.stack.sources.1 (addressListsOf configured.stack.addresses),
      s6 := configured.stack.sources.2, addrs := addressListsOf configured.stack.addresses,
      z4 := configured.stack.sizes.1, z6 := configured.stack.sizes.2 }
  have sourceLive : live.s4 = bareIpLoopbackCidr.address := by
    change UdpEffect.source4Of configured.stack.sources.1 (addressListsOf configured.stack.addresses) = _
    rw [cfg.sourcesEq]
    unfold UdpEffect.source4Of addressListsOf
    simp [cfg.addressesV4, Array.val_to_slice]
    decide
  have sourceLive6 : live.s6 = 0#u128 := by change configured.stack.sources.2 = _; rw [cfg.sourcesEq]
  have fallback : coldWildcardFallbackOk occ.family live.s4 live.s6 = true := by
    rw [family, sourceLive, sourceLive6]
    decide
  have row0 := owned_udp_layer_row_at synced.udp.udp 0#usize rowA (by rw [rows]; rfl)
  have promoted : ∃ es, ColdWildcardAdmissionRel ownedUdpMem c₀ facts₀ 2#usize synced.udp.udp
      (l ++ es) (h ++ pullHistoryOfReports (pre ++ post)) occ 0 .syncedHeld
      [.enqueueUnchecked occ 0, .syncPromoteHeld occ 0 0 live] := by
    change ColdWildcardSyncOutcome ownedUdpMem c₀ facts₀ 2#usize synced.udp.udp
      l h occ 0 .unchecked [.enqueueUnchecked occ 0] live pre post at outcome
    cases outcome with
    | droppedBeforePrepare _ _ _ _ entered _ _ =>
      exfalso
      obtain ⟨_, _, state⟩ := entered
      obtain ⟨_, _, _, otherView, hLen, hEntry⟩ :=
        state.body.toTableAccepted 0#usize rowA (by decide) row0
      obtain ⟨rfl, rfl, rfl⟩ := view_det view otherView
      have h0 := hEntry 0 (Nat.zero_lt_succ 0) (by rw [← hLen]; exact Nat.zero_lt_succ 0)
      rcases h0.origin with ⟨_, bad | bad, _, _, _⟩ | ⟨_, _, _, bad, _, _⟩
      · cases (Entry.Outbound.inj (held.symm.trans bad)).2.1
      · cases (Entry.Outbound.inj (held.symm.trans bad)).2.1
      · change (toAddress m.local).zero = false at bad
        have zero : (toAddress m.local).zero = true := by rw [localAddr]; decide
        rw [zero] at bad
        cases bad
    | promotedHeld es pos hLe _ still =>
      have hp : pos = 0 := Nat.eq_zero_of_le_zero hLe
      subst pos
      exact ⟨es, still⟩
    | stayedUnchecked _ _ _ _ off _ => rw [fallback] at off; cases off
    | lostFallbackToUnchecked _ _ wasHeld _ _ _ => cases wasHeld
  obtain ⟨events, samePending⟩ := promoted
  have hasData : 0#usize < rowA.tx.len := by
    change 0 < rowA.tx.len.val
    rw [view.len]
    exact Nat.zero_lt_succ 0
  have next : Udp.next_sender ownedUdpMem synced.udp.udp = ok (some occ.slot) := by
    rw [slot]
    exact bare_ip_loopback_next_sender synced.udp.udp rowA rowB rows hasData emptyB
  have length : 8 + occ.payload.length ≤ Udp.maxLength := by
    rw [bytes]
    change 8 + data.length ≤ 65535
    omega
  let payLen : Usize := UScalar.ofNatCore occ.payload.length (by
    unfold Udp.maxLength at length
    scalar_tac)
  have fitsNow : fits_family occ.remote payLen synced.udp.udp.size4_max synced.udp.udp.size6_max =
      ok true := by
    rw [remote, size4, size6]
    change fictionet_layer_udp.fits payLen LENGTH4_MAX 1480#usize = ok true
    obtain ⟨answer, ran, hSpec⟩ := UdpLayerSend.fits_spec payLen LENGTH4_MAX 1480#usize
      (by rw [UdpLayerSend.length4_val]; decide)
    have y : answer = true := hSpec.2 (by
      dsimp only [payLen]
      rw [UScalar.ofNatCore_val_eq, bytes, UdpLayerSend.length4_val]
      change data.length + 8 ≤ 65515 ∧ data.length + 8 ≤ 1480
      omega)
    rwa [y] at ran
  obtain ⟨_, _, _, _, prepared⟩ :=
    coldWildcardAdmission_prepare_select_source (now := configured.stack.last_now)
      samePending noError noDeferred next length fitsNow
  obtain ⟨emitted, _, emit, _, _, _, _, _, _, finalRetained⟩ :=
    coldWildcardAdmission_emit_enters_retained storage.rows (now := configured.stack.last_now)
      prepared (by rw [slot]; scalar_tac) length (by rw [bytes]; exact scratchLength)
  rw [slot] at emit
  have sameFinal : emitted = final.udp.udp :=
    congrArg Prod.fst (Library.ok_inj (emit.symm.trans nativeEmit))
  subst emitted
  exact ⟨fresh, configured, polled, ss, s₁, s₂, s₃, s₄, queued, synced, final, a, b, frame, packet,
    c₀, facts₀, l, l ++ events, h, h ++ pullHistoryOfReports (pre ++ post), occ,
    ifaceNew, configure, start.before_sync, pair, bindA, bindB, send, retained, slot, bytes, admitted,
    sync, publicPoll, finalMtu, ipEnc, payload, udpEnc, finalRetained⟩

#print axioms owned_cold_wildcard_public_poll_returns_retained

end StackGlue.Poll
