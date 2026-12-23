import StackProofs.Top.Glue.PollEntryUdpSizeReplay
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources

/-! # Native UDP synchronization drain order and bootstrap/ended-permit preservation

Establishes the purely native synchronization properties of
`InterfaceOf.sync_sockets_slow` and `Udp.check_sources`:
1. Exact native drain order, payload limits, and `send_error = none` receipts for
   `set_sizes_loop0`, `Udp.set_sizes`, `set_sizes_loop1`, and `Udp.check_sources`,
   unconditionally discharging `.setSizes` and `.checkSources` admission.
2. Preservation of `BootstrapMode`, per-row socket bootstrap/port/address/remote
   fields, and queued `SourceCheck.Unspecified` / `SourceCheck.Revoked` entries
   across `Udp.check_sources` and `sync_sockets_slow`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeDrainAndOrder

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private abbrev uMemOf (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

private abbrev uRowsOf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Complete native receipt for one successful `InterfaceOf.sync_sockets_slow`,
recording every intermediate layer state, the exact pre- and post-size report
drain traces, the two-phase `DoesNotFit` then `IpResult` post-drain order,
payload limit updates, and final `send_error = none` postcondition. -/
structure UdpSyncDrainReceipt
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : Socks) (n : Usize)
    (addrs' : Addr) (uPre uSized uDrained uChecked : UdpState) (tMtu : TcpState)
    (preReports postReports : List Ab) (k : Nat) (ipReports : List Ab) : Prop where
  steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
  preTrace : SetSizesDrainTrace (uMemOf udp) s.stack.last_now n
    { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
    uPre preReports
  preOnlyIpIfNormal : (ss.udp.udp.send_error = none ∨ ss.udp.udp.send_error_at ≠ UNFIT) →
    ∀ r ∈ preReports, ∃ h why, r = .IpResult (some h) (.Refused why)
  dropOutcome : DropUnfitOutcome (uMemOf udp)
    { uPre with size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2 } uSized n
  postTrace : SetSizesDrainTrace (uMemOf udp) s.stack.last_now n uSized uDrained postReports
  postOrder : postReports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports
  postIpReports : ∀ r ∈ ipReports, ∃ h why, r = .IpResult (some h) (.Refused why)
  postFrontsFit : ipReports = [] →
    AllFrontsFitBelow (uMemOf udp) uDrained.rows s.stack.sizes.1 s.stack.sizes.2 n
  payload4Max : sockets.udp.payload_max s.stack.sizes.1 LENGTH4_MAX = ok ss'.udp.payload4_max
  payload6Max : sockets.udp.payload_max s.stack.sizes.2 LENGTH6_MAX = ok ss'.udp.payload6_max
  checkedSource4 : source4_of (uMemOf udp).AddressListInst s.stack.sources.1 addrs' = ok uChecked.source4
  checkedSource6 : uChecked.source6 = s.stack.sources.2
  checkedAddresses : uChecked.addresses = addrs'
  checkedSize4 : uChecked.size4_max = s.stack.sizes.1
  checkedSize6 : uChecked.size6_max = s.stack.sizes.2
  checkedSendErrorNone : uChecked.send_error = none
  finalSendErrorNone : ss'.udp.udp.send_error = none
  finalCount : (uRowsOf (uMemOf udp)).count ss'.udp.udp.rows = ok n

private theorem clear_deferred_keeps_fields
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState}
    (run : Udp.clear_deferred mem u = ok u') :
    u'.send_error = u.send_error ∧ u'.bootstrap = u.bootstrap ∧
      u'.source4 = u.source4 ∧ u'.source6 = u.source6 ∧ u'.addresses = u.addresses ∧
      u'.size4_max = u.size4_max ∧ u'.size6_max = u.size6_max := by
  unfold Udp.clear_deferred at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem unblocked_keeps_fields
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok u') :
    u'.send_error = u.send_error ∧ u'.bootstrap = u.bootstrap ∧
      u'.source4 = u.source4 ∧ u'.source6 = u.source6 ∧ u'.addresses = u.addresses ∧
      u'.size4_max = u.size4_max ∧ u'.size6_max = u.size6_max := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · exact clear_deferred_keeps_fields mem run
  · cases Library.ok_inj run; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem unblocked_keeps_count
    (mem : memory.Memory UM U P Rows Addr) (hRows : RowsLawful (uRowsOf mem))
    {u u' : UdpState} {n : Usize}
    (hcount : (uRowsOf mem).count u.rows = ok n)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok u') :
    (uRowsOf mem).count u'.rows = ok n := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · unfold Udp.clear_deferred at run
    obtain ⟨cnt, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨out, hloop, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    have hloopCnt : ∀ t i out, Udp.clear_deferred_loop mem t cnt i = ok out →
        (uRowsOf mem).count t = ok n → (uRowsOf mem).count out = ok n := by
      apply Udp.clear_deferred_loop.fixpoint_induct mem cnt
        (motive := fun loop => ∀ t i out, loop t i = ok out →
          (uRowsOf mem).count t = ok n → (uRowsOf mem).count out = ok n)
      · exact Loop.answers_admissible2 _
      · intro loop ih t i out hstep hc
        dsimp only at hstep
        split at hstep
        · obtain ⟨⟨o, back⟩, hrm, hstep⟩ := Library.bind_ok_inv hstep
          obtain ⟨t2, hupd, hstep⟩ := Library.bind_ok_inv hstep
          obtain ⟨i1, _, hstep⟩ := Library.bind_ok_inv hstep
          apply ih t2 i1 out hstep
          cases o with
          | none => cases Library.ok_inj hupd; rw [hRows.2.2.2 _ _ _ hrm]; exact hc
          | some sock =>
            cases Library.ok_inj hupd
            exact (hRows.2.1 t i sock back hrm { sock with deferred := false }).1.trans hc
        · cases Library.ok_inj hstep; exact hc
    exact hloopCnt u.rows 0#usize out hloop hcount
  · cases Library.ok_inj run; exact hcount

private theorem drainTrace_det
    {mem : memory.Memory UM U P Rows Addr} {now : U64} {n : Usize} {u out : UdpState}
    {r₁ r₂ : List Ab}
    (t1 : SetSizesDrainTrace mem now n u out r₁) (t2 : SetSizesDrainTrace mem now n u out r₂) :
    r₁ = r₂ := by
  induction t1 generalizing r₂ with
  | done h0 =>
    cases t2 with
    | done _ => rfl
    | unfit hS _ _ _ _ _ _ _ => rw [h0] at hS; cases hS
    | ipRefusal hS _ _ _ _ => rw [h0] at hS; cases hS
  | unfit hS hU hP _ _ _ _ _ ih =>
    cases t2 with
    | done h0 => rw [h0] at hS; cases hS
    | unfit _ _ hP2 _ _ _ _ rest2 =>
      cases (Library.ok_pair_inj (hP.symm.trans hP2)).2
      exact congrArg _ (ih rest2)
    | ipRefusal _ hNe _ _ _ => exact (hNe hU).elim
  | ipRefusal hS hNe hP _ _ ih =>
    cases t2 with
    | done h0 => rw [h0] at hS; cases hS
    | unfit _ hU _ _ _ _ _ _ => exact (hNe hU).elim
    | ipRefusal hS2 _ hP2 _ rest2 =>
      cases Option.some.inj (hS.symm.trans hS2)
      cases (Library.ok_pair_inj (hP.symm.trans hP2)).2
      exact congrArg _ (ih rest2)

/-- Every successful native `InterfaceOf.sync_sockets_slow` yields its exact
7-step receipt, pre/post error-drain traces, two-phase report ordering,
updated payload limits, and `send_error = none` postconditions. -/
theorem sync_sockets_slow_native_drain_and_payload_order
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (hRows : RowsLawful (uRowsOf (uMemOf udp)))
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {n : Usize}
    (hcount : (uRowsOf (uMemOf udp)).count ss.udp.udp.rows = ok n)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ addrs' uPre uSized uDrained uChecked tMtu preReports postReports k ipReports,
      UdpSyncDrainReceipt tcp udp s ss ss' n addrs' uPre uSized uDrained uChecked tMtu
        preReports postReports k ipReports := by
  have hraw := run
  unfold iface.InterfaceOf.sync_sockets_slow at hraw
  simp only [StackEffect.sources_eq, StackEffect.sizes_eq, StackEffect.last_now_eq, StackEffect.addresses_eq,
  StackEffect.config_gen_eq] at hraw
  rcases hsrc : s.stack.sources with ⟨v4, v6⟩
  rcases hsz : s.stack.sizes with ⟨s4, s6⟩
  rw [hsrc, hsz] at hraw
  simp only [Std.bind_ok] at hraw
  obtain ⟨addrs', haddr, hraw⟩ := Library.bind_ok_inv hraw
  obtain ⟨udp1, hsizes, hraw⟩ := Library.bind_ok_inv hraw
  obtain ⟨uChecked, hchk, hraw⟩ := Library.bind_ok_inv hraw
  obtain ⟨tMtu, hmtu, hraw⟩ := Library.bind_ok_inv hraw
  obtain ⟨_, _, hraw⟩ := Library.bind_ok_inv hraw
  obtain ⟨gen', _, hraw⟩ := Library.bind_ok_inv hraw
  have hunb : ∀ turn holder,
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst (uMemOf udp)).LayerInst.unblocked
        ⟨tMtu, fictionet_layer_tcp.PROTOCOL, uChecked, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
        ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩ := by
    intro turn holder
    have hupper : (socketUpper tcp udp).unblocked
        { ss with
          tcp := { ss.tcp with host := tMtu },
          udp := { udp1 with udp := uChecked },
          config_gen := gen' } = ok ss' := hraw
    exact (pair_unblocked_socket_eq tcp udp turn holder hupper).1
  have hPayKeep : ss'.udp.payload4_max = udp1.payload4_max ∧
      ss'.udp.payload6_max = udp1.payload6_max := by
    unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at hraw
    rw [Std.bind_ok] at hraw
    obtain ⟨_, _, hraw⟩ := Library.bind_ok_inv hraw
    obtain ⟨_, hunbUdp, hraw⟩ := Library.bind_ok_inv hraw
    cases Library.ok_inj hraw
    unfold sockets.udp.UdpSockets.unblock at hunbUdp
    split at hunbUdp
    · unfold sockets.udp.UdpSockets.unblock_cold at hunbUdp
      obtain ⟨_, _, hunbUdp⟩ := Library.bind_ok_inv hunbUdp
      cases Library.ok_inj hunbUdp; exact ⟨rfl, rfl⟩
    · cases Library.ok_inj hunbUdp; exact ⟨rfl, rfl⟩
  obtain ⟨uPre, uSized, preRep, postRep, k, ipR, hPreTr, hpreDrain, hpreNone, hsetSizes, hDrop,
      hPostTr, hpostDrain, hPostEq, hIpAll, hPostNone, hPostS4, hPostS6, hPostSrc4, hPostSrc6,
      hPostAddr, hPostFit, hp4, hp6, _, _, _, _, _⟩ :=
    udp_sockets_set_sizes_native_exact udp hRows
      (us := { ss.udp with udp := { ss.udp.udp with source4 := v4, source6 := v6, addresses := addrs' } })
      hcount hsizes
  obtain ⟨preRep2, hPreTr2, _, hPreCnt, _, _, _, _, _, preK2, preIp2, hPreEq2, hPreIpAll2, hPreKZero2, _⟩ :=
    udp_send_error_drain_exact_trace (uMemOf udp) hRows
      (u := { ss.udp.udp with source4 := v4, source6 := v6, addresses := addrs' }) hcount hpreDrain
  have hPreOnlyIp : (ss.udp.udp.send_error = none ∨ ss.udp.udp.send_error_at ≠ UNFIT) →
      ∀ r ∈ preRep, ∃ h why, r = .IpResult (some h) (.Refused why) := by
    intro hNorm
    rw [drainTrace_det hPreTr hPreTr2, hPreEq2, hPreKZero2 hNorm, List.replicate_zero, List.nil_append]
    exact hPreIpAll2
  have hSizedCnt : (uRowsOf (uMemOf udp)).count uSized.rows = ok n := by
    cases hDrop with
    | none _ heq => rw [heq]; exact hPreCnt
    | dropped _ _ _ _ _ _ _ _ _ href _ _ heq =>
      rw [heq]; unfold Udp.refuse at href
      obtain ⟨⟨o, back⟩, hrm, href⟩ := Library.bind_ok_inv href
      cases o with
      | none => cases Library.ok_inj href; rw [hRows.2.2.2 _ _ _ hrm]; exact hPreCnt
      | some sk =>
        obtain ⟨q, _, href⟩ := Library.bind_ok_inv href; cases Library.ok_inj href
        exact (hRows.2.1 _ _ _ _ hrm { sk with wait_v6 := .None, tx := q }).1.trans hPreCnt
  obtain ⟨_, _, _, hDrainedCnt, _⟩ :=
    udp_send_error_drain_exact_trace (uMemOf udp) hRows hSizedCnt hpostDrain
  have hChkUnpack := hchk
  unfold Udp.check_sources at hChkUnpack
  obtain ⟨s4Out, hs4Out, hChkUnpack⟩ := Library.bind_ok_inv hChkUnpack
  obtain ⟨cntChk, _, hChkUnpack⟩ := Library.bind_ok_inv hChkUnpack
  obtain ⟨rowsChk, hloopChk, hChkUnpack⟩ := Library.bind_ok_inv hChkUnpack
  cases Library.ok_inj hChkUnpack
  have hChkCnt : (uRowsOf (uMemOf udp)).count rowsChk = ok n := by
    have hloopC : ∀ t i out,
        Udp.check_sources_loop (uMemOf udp) t s4Out udp1.udp.source6 udp1.udp.addresses cntChk i = ok out →
        (uRowsOf (uMemOf udp)).count t = ok n → (uRowsOf (uMemOf udp)).count out = ok n := by
      apply Udp.check_sources_loop.fixpoint_induct (uMemOf udp) s4Out udp1.udp.source6 udp1.udp.addresses cntChk
        (motive := fun loop => ∀ t i out, loop t i = ok out →
          (uRowsOf (uMemOf udp)).count t = ok n → (uRowsOf (uMemOf udp)).count out = ok n)
      · exact Loop.answers_admissible2 _
      · intro loop ih t i out hstep hc
        dsimp only at hstep
        split at hstep
        · obtain ⟨⟨o, back⟩, hrm, hstep⟩ := Library.bind_ok_inv hstep
          obtain ⟨t2, hupd, hstep⟩ := Library.bind_ok_inv hstep
          obtain ⟨i1, _, hstep⟩ := Library.bind_ok_inv hstep
          apply ih t2 i1 out hstep
          cases o with
          | none => cases Library.ok_inj hupd; rw [hRows.2.2.2 _ _ _ hrm]; exact hc
          | some sk =>
            obtain ⟨sk', _, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
            exact (hRows.2.1 t i sk back hrm sk').1.trans hc
        · cases Library.ok_inj hstep; exact hc
    exact hloopC udp1.udp.rows 0#usize rowsChk hloopChk hDrainedCnt
  have hUnbPair := hunb s.stack.turn .First
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer (uMemOf udp)).unblocked { udp1.udp with rows := rowsChk, source4 := s4Out }
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, .First⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at hUnbPair
  obtain ⟨_, _, hUnbPair⟩ := Library.bind_ok_inv hUnbPair
  obtain ⟨uFinal, hUnbUdp, hUnbPair⟩ := Library.bind_ok_inv hUnbPair
  have hFinalEq : uFinal = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj hUnbPair)
  rw [hFinalEq] at hUnbUdp
  have hUnbFields := unblocked_keeps_fields (uMemOf udp) hUnbUdp
  have hFinalCnt := unblocked_keeps_count (uMemOf udp) hRows hChkCnt hUnbUdp
  refine ⟨addrs', uPre, uSized, udp1.udp, { udp1.udp with rows := rowsChk, source4 := s4Out },
    tMtu, preRep, postRep, k, ipR,
    { steps := ⟨haddr, by rw [hsrc]; exact hpreDrain, hpreNone, by rw [hsz]; exact hsetSizes,
        hpostDrain, hPostNone, hchk, hmtu, hunb⟩
      preTrace := by rw [hsrc]; exact hPreTr
      preOnlyIpIfNormal := hPreOnlyIp
      dropOutcome := by rw [hsz]; exact hDrop
      postTrace := hPostTr
      postOrder := hPostEq
      postIpReports := hIpAll
      postFrontsFit := by rw [hsz]; exact hPostFit
      payload4Max := by rw [hsz, hPayKeep.1]; exact hp4
      payload6Max := by rw [hsz, hPayKeep.2]; exact hp6
      checkedSource4 := by
        have hS4 : udp1.udp.source4 = v4 := hPostSrc4
        have hAd : udp1.udp.addresses = addrs' := hPostAddr
        rw [hsrc, ← hS4, ← hAd]; exact hs4Out
      checkedSource6 := by rw [hsrc]; exact hPostSrc6
      checkedAddresses := hPostAddr
      checkedSize4 := by rw [hsz]; exact hPostS4
      checkedSize6 := by rw [hsz]; exact hPostS6
      checkedSendErrorNone := hPostNone
      finalSendErrorNone := hUnbFields.1.trans hPostNone
      finalCount := hFinalCnt }⟩

/-- Both `.setSizes` and `.checkSources` native preconditions
(`send_error = none ∨ send_error_at ≠ UNFIT`) hold unconditionally from
`SyncSocketsSlowSteps.preDrainEmpty` and `SyncSocketsSlowSteps.postDrainEmpty`. -/
theorem sync_sockets_slow_setSizes_and_checkSources_unconditional
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {addrs' uPre uSized uDrained uChecked tMtu}
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu) :
    (uPre.send_error = none ∨ uPre.send_error_at ≠ UNFIT) ∧
      (uDrained.send_error = none ∨ uDrained.send_error_at ≠ UNFIT) :=
  ⟨Or.inl steps.preDrainEmpty, Or.inl steps.postDrainEmpty⟩

end NativeDrainAndOrder

section BootstrapAndRevokedPreservation

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

private abbrev uMemOf' (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

private abbrev uRowsOf' (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `UdpQueue.SameBut` leaves every `SourceCheck.Unspecified` (active bootstrap)
and `SourceCheck.Revoked` (ended bootstrap permit) queued entry byte-for-byte
identical. -/
theorem sameBut_preserves_unspecified_and_revoked
    {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists} {m m' : Meta}
    (h : SameBut s4 s6 a m m') :
    (∀ sp tos ttl df, m.entry = .Outbound sp .Unspecified tos ttl df → m' = m) ∧
    (∀ sp tos ttl df, m.entry = .Outbound sp .Revoked tos ttl df → m' = m) := by
  refine ⟨fun sp tos ttl df hm => ?_, fun sp tos ttl df hm => ?_⟩
  · rcases h.entry with heq | ⟨o, sc', hr⟩
    · rw [h.rest, heq]
    · have ho := hr.outbound; rw [hm] at ho; cases o; cases ho; exact (hr.specified rfl).elim
  · rcases h.entry with heq | ⟨o, sc', hr⟩
    · rw [h.rest, heq]
    · have ho := hr.outbound; rw [hm] at ho; cases o; cases ho; exact (hr.not_revoked rfl).elim

/-- `Udp.check_sources` preserves `BootstrapMode`, row count, per-row
bootstrap/port/address/remote/receive-queue/resolution state, and every queued
`SourceCheck.Unspecified` and `SourceCheck.Revoked` send entry verbatim. -/
theorem udp_check_sources_preserves_bootstrap_and_revoked
    (mem : memory.Memory UM U P Rows Addr)
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsOf' mem))
    {u u' : Udp UM U P Rows Addr} {n : Usize} {a : UdpEffect.AddressLists}
    (hcount : (uRowsOf' mem).count u.rows = ok n)
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses a)
    (run : Udp.check_sources mem u = ok u') :
    u'.bootstrap = u.bootstrap ∧
    u'.source4 = UdpEffect.source4Of u.source4 a ∧
    (uRowsOf' mem).count u'.rows = ok n ∧
    ∀ j : Usize, j.val < n.val →
      ((uRowsOf' mem).row u.rows j = ok none → (uRowsOf' mem).row u'.rows j = ok none) ∧
      (∀ sock, (uRowsOf' mem).row u.rows j = ok (some sock) →
        ∃ sock', (uRowsOf' mem).row u'.rows j = ok (some sock') ∧
          sock'.bootstrap = sock.bootstrap ∧ sock'.port = sock.port ∧
          sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
          sock'.rx = sock.rx ∧ sock'.wait_v6 = sock.wait_v6 ∧
          sock'.tx.len = sock.tx.len ∧
          ∀ es met pay,
            View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              sock.tx es met pay →
            ∃ es' met',
              View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
                sock'.tx es' met' pay ∧
              List.Forall₂ (SameBut u'.source4 u.source6 a) es es') := by
  have hM' := UdpLayerRfc.Lawful.of_chain hM
  unfold Udp.check_sources at run
  obtain ⟨s4', hs4', run⟩ := Library.bind_ok_inv run
  obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hloop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have hs4Eq : s4' = UdpEffect.source4Of u.source4 a :=
    Library.ok_inj (hs4'.symm.trans (UdpEffect.source4_of_eq reads u.source4))
  have hcntEq : cnt = n := Library.ok_inj (hcnt.symm.trans hcount)
  subst cnt
  have hloopSpec : ∀ t i out,
      Udp.check_sources_loop mem t s4' u.source6 u.addresses n i = ok out →
      (uRowsOf' mem).count t = ok n →
      (uRowsOf' mem).count out = ok n ∧
      (∀ j : Usize, j.val < i.val → (uRowsOf' mem).row out j = (uRowsOf' mem).row t j) ∧
      (∀ j : Usize, i.val ≤ j.val → j.val < n.val →
        ((uRowsOf' mem).row t j = ok none → (uRowsOf' mem).row out j = ok none) ∧
        (∀ sock, (uRowsOf' mem).row t j = ok (some sock) →
          ∃ sock', (uRowsOf' mem).row out j = ok (some sock') ∧
            Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
              mem.coreconvertAsMutSelf_MetaSliceMetaInst
              mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              mem.coreconvertAsMutSelf_PayloadSliceU8Inst
              mem.AddressListInst sock s4' u.source6 u.addresses = ok sock')) := by
    apply Udp.check_sources_loop.fixpoint_induct mem s4' u.source6 u.addresses n
      (motive := fun loop => ∀ t i out, loop t i = ok out →
        (uRowsOf' mem).count t = ok n →
        (uRowsOf' mem).count out = ok n ∧
        (∀ j : Usize, j.val < i.val → (uRowsOf' mem).row out j = (uRowsOf' mem).row t j) ∧
        (∀ j : Usize, i.val ≤ j.val → j.val < n.val →
          ((uRowsOf' mem).row t j = ok none → (uRowsOf' mem).row out j = ok none) ∧
          (∀ sock, (uRowsOf' mem).row t j = ok (some sock) →
            ∃ sock', (uRowsOf' mem).row out j = ok (some sock') ∧
              Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
                mem.coreconvertAsMutSelf_MetaSliceMetaInst
                mem.coreconvertAsRefSelf_PayloadSliceU8Inst
                mem.coreconvertAsMutSelf_PayloadSliceU8Inst
                mem.AddressListInst sock s4' u.source6 u.addresses = ok sock')))
    · exact Loop.answers_admissible2 _
    · intro loop ih t i out hstep hc
      dsimp only at hstep
      split at hstep
      · rename_i hlt
        obtain ⟨⟨o, back⟩, hrm, hstep⟩ := Library.bind_ok_inv hstep
        obtain ⟨t2, hupd, hstep⟩ := Library.bind_ok_inv hstep
        obtain ⟨i1, hi1, hstep⟩ := Library.bind_ok_inv hstep
        have hi1v : i1.val = i.val + 1 := by
          have hspec := UScalar.add_equiv i 1#usize; rw [hi1] at hspec; exact hspec.2.1
        obtain ⟨oRead, _, hread, hmut⟩ := hRows.1 t i
        have hoEq := (Library.ok_pair_inj (hmut.symm.trans hrm)).1
        subst oRead
        cases o with
        | none =>
          cases Library.ok_inj hupd
          rw [hRows.2.2.2 _ _ _ hrm] at hstep
          obtain ⟨hCntOut, hBefore, hAfter⟩ := ih t i1 out hstep hc
          refine ⟨hCntOut, fun j hj => hBefore j (by omega), fun j hge hj => ?_⟩
          by_cases hji : j = i
          · subst hji
            exact ⟨fun _ => (hBefore j (by omega)).trans hread,
              fun sock hs => by cases Library.ok_inj (hread.symm.trans hs)⟩
          · have hne : j.val ≠ i.val := fun e => hji (UScalar.eq_of_val_eq e)
            exact hAfter j (by omega) hj
        | some sock =>
          obtain ⟨sock', hck, hupd⟩ := Library.bind_ok_inv hupd
          cases Library.ok_inj hupd
          have hwr := hRows.2.1 t i sock back hrm sock'
          obtain ⟨hCntOut, hBefore, hAfter⟩ := ih (back (some sock')) i1 out hstep (hwr.1.trans hc)
          refine ⟨hCntOut, fun j hj => ?_, fun j hge hj => ?_⟩
          · have hne : j ≠ i := fun e => by subst e; omega
            rw [hBefore j (by omega), hwr.2 j, ite_eq_right hne]
          · by_cases hji : j = i
            · subst hji
              refine ⟨(fun hnone => by cases Library.ok_inj (hread.symm.trans hnone)), fun s0 hs0 => ?_⟩
              obtain rfl := Option.some.inj (Library.ok_inj (hread.symm.trans hs0))
              exact ⟨sock', by rw [hBefore j (by omega), hwr.2 j, ite_eq_left rfl], hck⟩
            · have hne : j.val ≠ i.val := fun e => hji (UScalar.eq_of_val_eq e)
              have hsame : (uRowsOf' mem).row (back (some sock')) j = (uRowsOf' mem).row t j := by
                rw [hwr.2 j, ite_eq_right hji]
              rw [← hsame]; exact hAfter j (by omega) hj
      · rename_i hge
        cases Library.ok_inj hstep
        exact ⟨hc, fun _ _ => rfl, fun j h1 h2 => by have : ¬ i.val < n.val := hge; omega⟩
  obtain ⟨hCntOut, _, hRowsOut⟩ := hloopSpec u.rows 0#usize out hloop hcount
  refine ⟨rfl, hs4Eq, hCntOut, fun j hj => ?_⟩
  obtain ⟨hNone, hSome⟩ := hRowsOut j (Nat.zero_le _) hj
  refine ⟨hNone, fun sock hrow => ?_⟩
  obtain ⟨sock', hrow', hck⟩ := hSome sock hrow
  have hProps : sock'.bootstrap = sock.bootstrap ∧ sock'.port = sock.port ∧
      sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
      sock'.rx = sock.rx ∧ sock'.wait_v6 = sock.wait_v6 ∧
      sock'.tx.len = sock.tx.len := by
    unfold Socket.check_source at hck
    obtain ⟨⟨a', _, _⟩, hMatch, hck⟩ := Library.bind_ok_inv hck
    obtain ⟨q', hq', hck⟩ := Library.bind_ok_inv hck
    cases Library.ok_inj hck
    have haEq : a' = sock.address := by
      cases ha : sock.address with
      | none =>
        rw [ha] at hMatch
        obtain ⟨_, _, hMatch⟩ := Library.bind_ok_inv hMatch
        obtain ⟨_, _, hMatch⟩ := Library.bind_ok_inv hMatch
        exact (Prod.mk.inj (Library.ok_inj hMatch)).1.symm
      | some addr =>
        rw [ha] at hMatch
        cases addr with
        | V4 _ | V6 _ =>
          obtain ⟨_, _, hMatch⟩ := Library.bind_ok_inv hMatch
          exact (Prod.mk.inj (Library.ok_inj hMatch)).1.symm
    have hqLen : q'.len = sock.tx.len := by
      unfold Queue.check_sources at hq'
      obtain ⟨_, _, hq'⟩ := Library.bind_ok_inv hq'
      obtain ⟨_, _, hq'⟩ := Library.bind_ok_inv hq'
      cases Library.ok_inj hq'; rfl
    exact ⟨rfl, rfl, haEq, rfl, rfl, rfl, hqLen⟩
  refine ⟨sock', hrow', hProps.1, hProps.2.1, hProps.2.2.1, hProps.2.2.2.1,
    hProps.2.2.2.2.1, hProps.2.2.2.2.2.1, hProps.2.2.2.2.2.2, fun es met pay hv => ?_⟩
  obtain ⟨sockView, es', met', hout⟩ := check_source_view
    mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
    mem.AddressListInst hM' sock hv s4' u.source6 u.addresses a reads
  cases Library.ok_inj (hck.symm.trans hout.call)
  exact ⟨es', met', hout.view, hout.same_but⟩

private theorem refuse_keeps_bootstrap
    (mem : memory.Memory UM U P Rows Addr) {u u' : Udp UM U P Rows Addr} {at_ : Usize}
    (run : Udp.refuse mem u at_ = ok u') : u'.bootstrap = u.bootstrap := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => cases Library.ok_inj run; rfl
  | some _ => obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; rfl

private theorem queue_failed_v6_keeps_bootstrap
    (mem : memory.Memory UM U P Rows Addr) {u u' : Udp UM U P Rows Addr}
    (run : Udp.queue_failed_v6 mem u = ok u') : u'.bootstrap = u.bootstrap := by
  unfold Udp.queue_failed_v6 at run
  dsimp only at run
  split at run
  · cases Library.ok_inj run; rfl
  · obtain ⟨cnt, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨res, hloop, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    have hloopB : ∀ at_ res,
        Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses
          u.size4_max u.size6_max u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds
          u.deferred_at u.bootstrap u.too_big u.config cnt at_ = ok res →
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.bootstrap := by
      apply Udp.queue_failed_v6_loop.fixpoint_induct mem u.rows u.turn u.chosen u.source4 u.source6
        u.addresses u.size4_max u.size6_max u.send_error u.send_error_at u.ephemeral_key
        u.ephemeral_binds u.deferred_at u.bootstrap u.too_big u.config cnt
        (motive := fun loop => ∀ at_ res, loop at_ = ok res →
          res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.bootstrap)
      · exact Loop.answers_admissible1 _
      · intro loop ih at_ res hstep
        dsimp only at hstep; split at hstep
        · obtain ⟨o, _, hstep⟩ := Library.bind_ok_inv hstep
          cases o with
          | none => obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
          | some _ =>
            obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep; split at hstep
            · split at hstep
              · obtain ⟨_, href, hstep⟩ := Library.bind_ok_inv hstep
                cases Library.ok_inj hstep; exact refuse_keeps_bootstrap mem href
              · obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
            · obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
        · cases Library.ok_inj hstep; rfl
    exact hloopB 0#usize res hloop

private theorem drop_unfit_keeps_bootstrap
    (mem : memory.Memory UM U P Rows Addr) {u u' : Udp UM U P Rows Addr}
    (run : Udp.drop_unfit mem u = ok u') : u'.bootstrap = u.bootstrap := by
  rcases udp_drop_unfit_case mem run with rfl | ⟨_, uRef, _, href, rfl⟩
  · rfl
  · exact refuse_keeps_bootstrap mem (u' := uRef) href

private theorem drain_keeps_bootstrap
    (mem : memory.Memory UM U P Rows Addr) {now : U64} {u u' : Udp UM U P Rows Addr}
    (drain : UdpSendErrorDrain mem now u u') : u'.bootstrap = u.bootstrap := by
  induction drain with
  | done _ => rfl
  | @step u mid _ _ _ someErr once _ ih =>
    obtain ⟨_, hpull⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, once⟩
    dsimp only [udpLayerTakes,
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at hpull
    unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at hpull
    simp only [someErr] at hpull
    split at hpull
    · obtain ⟨_, hd, hpull⟩ := Library.bind_ok_inv hpull
      obtain ⟨_, hq, hpull⟩ := Library.bind_ok_inv hpull
      cases (Library.ok_pair_inj hpull).2
      exact ih.trans ((queue_failed_v6_keeps_bootstrap mem hq).trans
        (drop_unfit_keeps_bootstrap mem (u := { u with send_error := none }) hd))
    · obtain ⟨_, hq, hpull⟩ := Library.bind_ok_inv hpull
      cases (Library.ok_pair_inj hpull).2
      exact ih.trans (queue_failed_v6_keeps_bootstrap mem (u := { u with send_error := none }) hq)

/-- `InterfaceOf.sync_sockets_slow` always preserves the UDP layer's
`BootstrapMode` (whether bootstrap acquisition is active or ended). -/
theorem sync_sockets_slow_preserves_bootstrap_mode
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ss'.udp.udp.bootstrap = ss.udp.udp.bootstrap := by
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  have hPre : uPre.bootstrap = ss.udp.udp.bootstrap :=
    drain_keeps_bootstrap (uMemOf' udp)
      (u := { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' })
      steps.preDrain
  have hSized : uSized.bootstrap = uPre.bootstrap := by
    have hset := steps.setSizes; unfold Udp.set_sizes at hset; dsimp only at hset
    split at hset
    · exact drop_unfit_keeps_bootstrap (uMemOf' udp)
        (u := { uPre with size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2 }) hset
    · cases Library.ok_inj hset; rfl
  have hPost : uDrained.bootstrap = uSized.bootstrap := drain_keeps_bootstrap (uMemOf' udp) steps.postDrain
  have hChk : uChecked.bootstrap = uDrained.bootstrap := by
    have hck := steps.checkSources; unfold Udp.check_sources at hck
    obtain ⟨_, _, hck⟩ := Library.bind_ok_inv hck
    obtain ⟨_, _, hck⟩ := Library.bind_ok_inv hck
    obtain ⟨_, _, hck⟩ := Library.bind_ok_inv hck
    cases Library.ok_inj hck; rfl
  have hPair := steps.unblocked s.stack.turn .First
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer (uMemOf' udp)).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, .First⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at hPair
  obtain ⟨_, _, hPair⟩ := Library.bind_ok_inv hPair
  obtain ⟨uFin, hUnb, hPair⟩ := Library.bind_ok_inv hPair
  have hFinEq : uFin = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj hPair)
  rw [hFinEq] at hUnb
  exact (unblocked_keeps_fields (uMemOf' udp) hUnb).2.1.trans (hChk.trans (hPost.trans (hSized.trans hPre)))

end BootstrapAndRevokedPreservation

#print axioms sync_sockets_slow_native_drain_and_payload_order
#print axioms sync_sockets_slow_setSizes_and_checkSources_unconditional
#print axioms sameBut_preserves_unspecified_and_revoked
#print axioms udp_check_sources_preserves_bootstrap_and_revoked
#print axioms sync_sockets_slow_preserves_bootstrap_mode

end StackGlue.Poll
