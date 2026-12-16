import StackProofs.Top.Glue.PollUdpRetainedMixedProvenance
import StackProofs.Top.Glue.PollEntryUdpSizeNative

/-! Post-`unblocked` lift of `RetainedRefreshPreservation` onto `ss'.udp.udp`,
`TableAcceptedTags` preservation across `Udp.refuse` / `Udp.drop_unfit` /
`Udp.set_sizes` / `UdpSendErrorDrain`, and repeated `Udp.check_sources`
recheck directly on an existing `RetainedCheckSourcesReceipt` via
`UdpQueue.check_sources_loop_spec` (supporting repeated drift, withdrawal to
`SourceCheck.Withdrawn`, and an address returning to `SourceCheck.Held`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section RefreshAfterUnblockedAndRecheck

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
private abbrev uRowsMix (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Combined view and accepted-origin tag discipline across every populated row
`j < n`, preserved verbatim across `Udp.refuse`, `Udp.drop_unfit`,
`Udp.set_sizes`, `Udp.queue_failed_v6`, and `UdpSendErrorDrain`. -/
def TableAcceptedViews (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u : UdpState) : Prop :=
  (uRowsMix mem).count u.rows = ok n ∧
  ∀ j sock, j.val < n.val → (uRowsMix mem).row u.rows j = ok (some sock) →
    ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧
      ∀ m ∈ es, MetaAcceptedTag m

theorem TableAcceptedViews.toTableAcceptedTags {mem : memory.Memory UM U P Rows Addr}
    {n : Usize} {u : UdpState} (h : TableAcceptedViews mem n u) :
    TableAcceptedTags mem n u := by
  intro j sock es met pay hj hRow hV m hm
  obtain ⟨es2, met2, pay2, hV2, hTag⟩ := h.2 j sock hj hRow
  obtain ⟨rfl, -, -⟩ := view_det hV hV2
  exact hTag m hm

theorem TableAcceptedViews.of_tableAccepted {mem : memory.Memory UM U P Rows Addr}
    {cNow : Cfg} {q : Udp.Host.RunWithResolution} {n : Usize} {u : UdpState}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (hCnt : (uRowsMix mem).count u.rows = ok n)
    (hAcc : RetainedTableAccepted mem cNow q n u tagged) :
    TableAcceptedViews mem n u := by
  refine ⟨hCnt, fun j sock hj hRow => ?_⟩
  obtain ⟨es, met, pay, hV, _, _⟩ := hAcc j sock hj hRow
  exact ⟨es, met, pay, hV, hAcc.toTableAcceptedTags j sock es met pay hj hRow hV⟩

theorem TableAcceptedViews.after_refuse {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n at_ : Usize} {u u' : UdpState}
    (h : TableAcceptedViews mem n u)
    (hRef : Udp.refuse mem u at_ = ok u') :
    TableAcceptedViews mem n u' := by
  unfold Udp.refuse at hRef
  obtain ⟨⟨o, back⟩, hrm, hRef⟩ := Library.bind_ok_inv hRef
  obtain ⟨_, _, hread, hmut⟩ := hRows.law.agree u.rows at_
  cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
  cases o with
  | none =>
    cases Library.ok_inj hRef
    refine ⟨by rw [hRows.none_back u.rows at_ back hrm]; exact h.1, fun j sock hj hR => ?_⟩
    rw [hRows.none_back u.rows at_ back hrm] at hR
    exact h.2 j sock hj hR
  | some sock =>
    obtain ⟨q', hpop, hRef⟩ := Library.bind_ok_inv hRef
    cases Library.ok_inj hRef
    have hwrit := hRows.law.write u.rows at_ sock back hrm { sock with tx := q', wait_v6 := .None }
    refine ⟨hwrit.count.trans h.1, fun j sock' hj hRow' => ?_⟩
    rw [hwrit.rows j] at hRow'
    by_cases hEq : j = at_
    · subst hEq
      simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hRow'; subst sock'
      obtain ⟨es0, met0, pay0, hV0, hTag0⟩ := h.2 j sock hj hread
      cases es0 with
      | nil =>
        have hLen0 : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by simpa using hV0.len)
        unfold Queue.pop at hpop
        simp [hLen0] at hpop
        subst q'
        exact ⟨[], met0, pay0, hV0, hTag0⟩
      | cons hd tl =>
        obtain ⟨qPop, hPopV, hVTl⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hV0
        obtain rfl := Library.ok_inj (hPopV.symm.trans hpop)
        exact ⟨tl, met0, pay0, hVTl, fun m hm => hTag0 m (List.mem_cons_of_mem _ hm)⟩
    · rw [ite_eq_right hEq] at hRow'
      exact h.2 j sock' hj hRow'

theorem TableAcceptedViews.after_drop_unfit {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n : Usize} {u u' : UdpState}
    (h : TableAcceptedViews mem n u)
    (hDrop : Udp.drop_unfit mem u = ok u') :
    TableAcceptedViews mem n u' := by
  cases drop_unfit_exact mem h.1 hDrop with
  | none _ hEq => rw [hEq]; exact h
  | dropped _ _ _ uRef _ _ _ _ _ hRef _ _ hEq =>
    have hAfter := h.after_refuse hRows hRef
    rw [hEq]; exact hAfter

theorem TableAcceptedViews.after_set_sizes {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n z4 z6 : Usize} {u u' : UdpState}
    (h : TableAcceptedViews mem n u)
    (hSet : Udp.set_sizes mem u z4 z6 = ok u') :
    TableAcceptedViews mem n u' := by
  have hEx := set_sizes_exact mem h.1 hSet
  cases hse : u.send_error with
  | none =>
    cases hEx.1 hse with
    | none _ hEq => rw [hEq]; exact h
    | dropped _ _ _ uRef _ _ _ _ _ hRef _ _ hEq =>
      have hAfter := (show TableAcceptedViews mem n { u with size4_max := z4, size6_max := z6 } from h).after_refuse hRows hRef
      rw [hEq]; exact hAfter
  | some _ => rw [hEx.2 (by simp [hse])]; exact h

theorem TableAcceptedViews.after_queue_failed_v6 {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n : Usize} {u u' : UdpState}
    (h : TableAcceptedViews mem n u)
    (hQf : Udp.queue_failed_v6 mem u = ok u') :
    TableAcceptedViews mem n u' := by
  unfold Udp.queue_failed_v6 at hQf
  cases hse : u.send_error with
  | some _ =>
    simp only [hse, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, ok.injEq] at hQf
    rw [← hQf]; exact h
  | none =>
    simp only [hse, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      h.1, bind_ok] at hQf
    obtain ⟨res, hloop, hok⟩ := Library.bind_ok_inv hQf
    cases Library.ok_inj hok
    let mkU (r : Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
        Option Nr × Usize × Std.Array U8 32#usize × U64 × U64 × BootstrapMode UM ×
        Option fictionet_interface_datagrams.TooBig) : UdpState :=
      { rows := r.1, turn := r.2.1, chosen := r.2.2.1, source4 := r.2.2.2.1,
        source6 := r.2.2.2.2.1, addresses := r.2.2.2.2.2.1, size4_max := r.2.2.2.2.2.2.1,
        size6_max := r.2.2.2.2.2.2.2.1, send_error := r.2.2.2.2.2.2.2.2.1,
        send_error_at := r.2.2.2.2.2.2.2.2.2.1, ephemeral_key := r.2.2.2.2.2.2.2.2.2.2.1,
        ephemeral_binds := r.2.2.2.2.2.2.2.2.2.2.2.1, deferred_at := r.2.2.2.2.2.2.2.2.2.2.2.2.1,
        bootstrap := r.2.2.2.2.2.2.2.2.2.2.2.2.2.1, too_big := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
    have hLoop : ∀ at_ res,
        Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses
          u.size4_max u.size6_max none u.send_error_at u.ephemeral_key
          u.ephemeral_binds u.deferred_at u.bootstrap u.too_big n at_ = ok res →
        TableAcceptedViews mem n (mkU res) := by
      apply Udp.queue_failed_v6_loop.fixpoint_induct mem u.rows u.turn u.chosen u.source4 u.source6
        u.addresses u.size4_max u.size6_max none u.send_error_at u.ephemeral_key
        u.ephemeral_binds u.deferred_at u.bootstrap u.too_big n
        (motive := fun loop => ∀ at_ res, loop at_ = ok res → TableAcceptedViews mem n (mkU res))
      · exact Loop.answers_admissible1 _
      · intro loop ih at_ res hstep
        dsimp only at hstep; split at hstep
        · obtain ⟨o2, _, hstep⟩ := Library.bind_ok_inv hstep
          cases o2 with
          | none => obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih _ _ hstep
          | some s =>
            obtain ⟨b, _, hstep⟩ := Library.bind_ok_inv hstep
            split at hstep
            · split at hstep
              · obtain ⟨uRef, hRef, hstep⟩ := Library.bind_ok_inv hstep
                cases Library.ok_inj hstep
                have hAfter : TableAcceptedViews mem n uRef :=
                  TableAcceptedViews.after_refuse hRows (u := { u with send_error := none }) h hRef
                exact hAfter
              · obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih _ _ hstep
            · obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih _ _ hstep
        · cases Library.ok_inj hstep; exact h
    exact hLoop 0#usize res hloop

theorem TableAcceptedViews.after_send_error_drain {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n : Usize} {now : U64} {u u' : UdpState}
    (h : TableAcceptedViews mem n u)
    (hDrain : UdpSendErrorDrain mem now u u') :
    TableAcceptedViews mem n u' := by
  induction hDrain with
  | done _ => exact h
  | @step u0 u1 u2 why had hErr hPullOnce _ ih =>
    apply ih
    have hPull : ∃ p,
        Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
          mem u0 now = ok (p, u1) := by
      unfold sockets.udp.pull_once at hPullOnce
      obtain ⟨⟨p, uMid⟩, hp, hres⟩ := Library.bind_ok_inv hPullOnce
      cases p <;>
        (obtain ⟨-, rfl⟩ := Library.ok_pair_inj hres; exact ⟨_, hp⟩)
    obtain ⟨p, hPull⟩ := hPull
    by_cases hUnf : u0.send_error_at = UNFIT
    · obtain ⟨_, uMid, hDrop, _, hQf, _⟩ := pull_unfit_exact mem hErr hUnf h.1 hPull
      exact (TableAcceptedViews.after_drop_unfit hRows (u := { u0 with send_error := none }) h hDrop).after_queue_failed_v6 hRows hQf
    · unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at hPull
      rw [hErr] at hPull; dsimp only at hPull
      rw [ite_eq_right hUnf] at hPull
      obtain ⟨uPost, hQf, hok⟩ := Library.bind_ok_inv hPull
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj hok
      exact TableAcceptedViews.after_queue_failed_v6 hRows (u := { u0 with send_error := none }) h hQf

/-- Lift `RetainedRefreshPreservation` directly through `(udpLayer mem).unblocked`
onto `uOut` itself so `retained_refresh_select_and_complete` applies directly
to `ss'.udp.udp`. -/
theorem RetainedRefreshPreservation.after_unblocked
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem))
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lvNew : UdpLiveCfg}
    {uPre uChecked uOut : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (pres : RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew uPre uChecked l h q n tagged)
    (hCntPre : (uRowsMix mem).count uPre.rows = ok n)
    (hUnb : (udpLayer mem).unblocked uChecked = ok uOut) :
    ∃ uPreOut,
      RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew uPreOut uOut l h q n tagged ∧
      (uRowsMix mem).count uPreOut.rows = ok n ∧
      (TableAcceptedTags mem n uPre → TableAcceptedTags mem n uPreOut) ∧
      uOut.send_error = uChecked.send_error ∧
      uOut.deferred_at = core.num.U64.MAX ∧
      (∀ j, j.val < n.val →
        ((uRowsMix mem).row uOut.rows j = ok none ↔ (uRowsMix mem).row uChecked.rows j = ok none)) ∧
      (∀ j sockOut, j.val < n.val → (uRowsMix mem).row uOut.rows j = ok (some sockOut) →
        ∃ sock', (uRowsMix mem).row uChecked.rows j = ok (some sock') ∧
          (sockOut = sock' ∨ sockOut = { sock' with deferred := false })) := by
  dsimp only [udpLayer, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal] at hUnb
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at hUnb
  by_cases hQuiet : uChecked.deferred_at = core.num.U64.MAX
  · simp [hQuiet] at hUnb; subst uOut
    exact ⟨uPre, pres, hCntPre, id, rfl, hQuiet, fun _ _ => Iff.rfl,
      fun j sockOut _ hRow => ⟨sockOut, hRow, Or.inl rfl⟩⟩
  · have hbne : (uChecked.deferred_at != core.num.U64.MAX) = true := bne_iff_ne.mpr hQuiet
    simp only [hbne, ↓reduceIte] at hUnb
    obtain ⟨rowsOut, hclOut⟩ := clear_deferred_loop_spec mem hRows n n.val 0#usize uChecked.rows
      (by simp) (by simp) pres.receipt.count
    have hClearOut : Udp.clear_deferred mem uChecked =
        ok { uChecked with rows := rowsOut, deferred_at := core.num.U64.MAX } := by
      unfold Udp.clear_deferred; simp [pres.receipt.count, hclOut.loop]
    have hEq := Library.ok_inj (hClearOut.symm.trans hUnb)
    subst uOut
    obtain ⟨rowsPreOut, hclPre⟩ := clear_deferred_loop_spec mem hRows n n.val 0#usize uPre.rows
      (by simp) (by simp) hCntPre
    let uPreOut : UdpState := { uPre with rows := rowsPreOut, deferred_at := core.num.U64.MAX }
    have hRowNoneIff : ∀ j, j.val < n.val →
        ((uRowsMix mem).row rowsOut j = ok none ↔ (uRowsMix mem).row uChecked.rows j = ok none) := by
      intro j hj; constructor
      · intro hN; obtain ⟨o, _, hA⟩ := hRows.law.agree uChecked.rows j
        cases o with
        | none => exact hA.row
        | some sk => rw [(hclOut.after j (Nat.zero_le _) hj).2 sk hA.row] at hN; cases Library.ok_inj hN
      · exact (hclOut.after j (Nat.zero_le _) hj).1
    have hRowSomeBack : ∀ j sockOut, j.val < n.val →
        (uRowsMix mem).row rowsOut j = ok (some sockOut) →
        ∃ sock', (uRowsMix mem).row uChecked.rows j = ok (some sock') ∧
          sockOut = { sock' with deferred := false } := by
      intro j sockOut hj hR; obtain ⟨o, _, hA⟩ := hRows.law.agree uChecked.rows j
      cases o with
      | none => rw [(hclOut.after j (Nat.zero_le _) hj).1 hA.row] at hR; cases Library.ok_inj hR
      | some sock' =>
        exact ⟨sock', hA.row, (Option.some.inj (Library.ok_inj
          ((hclOut.after j (Nat.zero_le _) hj).2 sock' hA.row |>.symm.trans hR))).symm⟩
    have hRecOut : RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew))
        uPreOut { uChecked with rows := rowsOut, deferred_at := core.num.U64.MAX }
        q.res (ups (projectUdpHistory h)) n tagged := by
      refine
        { cNewCap := pres.receipt.cNewCap, cNewEph := pres.receipt.cNewEph
          cNewSlots := pres.receipt.cNewSlots, cNewBoot := pres.receipt.cNewBoot
          cNewZ4 := pres.receipt.cNewZ4, cNewZ6 := pres.receipt.cNewZ6
          config := pres.receipt.config, turnEq := pres.receipt.turnEq
          chosenEq := pres.receipt.chosenEq, deferredAtEq := rfl
          sendErrorEq := pres.receipt.sendErrorEq, sendErrorAtEq := pres.receipt.sendErrorAtEq
          bootstrapEq := pres.receipt.bootstrapEq, bootstrapMode := pres.receipt.bootstrapMode
          tooBigEq := pres.receipt.tooBigEq, ephemeral := pres.receipt.ephemeral
          count := hclOut.row_count
          slots := by
            rw [udpSlotCount_eq (uRowsMix mem) rowsOut n hclOut.row_count,
              ← pres.receipt.slots, udpSlotCount_eq (uRowsMix mem) uChecked.rows n pres.receipt.count]
            congr 1; apply List.filter_congr; intro k hk
            have hkLt : k < n.val := List.mem_range.mp hk
            have hkB : k < 2 ^ UScalarTy.Usize.numBits := Nat.lt_trans hkLt n.hBounds
            let j : Usize := UScalar.ofNatCore k hkB
            have hjv : j.val = k := UScalar.ofNatCore_val_eq hkB
            simp only [decide_eq_decide]; constructor
            · rintro ⟨_, sk, hR⟩
              obtain ⟨sk', hR', _⟩ := hRowSomeBack j sk (by rw [hjv]; exact hkLt) hR
              exact ⟨hkB, sk', hR'⟩
            · rintro ⟨_, sk', hR'⟩
              exact ⟨hkB, { sk' with deferred := false },
                (hclOut.after j (Nat.zero_le _) (by rw [hjv]; exact hkLt)).2 sk' hR'⟩
          ports := fun p => by
            rw [pres.receipt.ports p]; constructor
            · rintro ⟨j, sk', hb, rfl⟩
              exact ⟨j, { sk' with deferred := false },
                ⟨hb.lt, (hclOut.after j (Nat.zero_le _) hb.lt).2 sk' hb.row, hb.bound⟩, rfl⟩
            · rintro ⟨j, sk, hb, rfl⟩
              obtain ⟨sk', hR', rfl⟩ := hRowSomeBack j sk hb.lt hb.row
              exact ⟨j, sk', ⟨hb.lt, hR', hb.bound⟩, rfl⟩
          nodup := pres.receipt.nodup
          apart := fun j k sj sk hj hk hRj hRk hPj hPk hNe => by
            obtain ⟨sj', hRj', rfl⟩ := hRowSomeBack j sj hj hRj
            obtain ⟨sk', hRk', rfl⟩ := hRowSomeBack k sk hk hRk
            exact pres.receipt.apart j k sj' sk' hj hk hRj' hRk' hPj hPk hNe
          heldPorts := pres.receipt.heldPorts, errs := pres.receipt.errs
          sentBound := pres.receipt.sentBound, perm := pres.receipt.perm, far := pres.receipt.far
          boot := by
            have hB := pres.receipt.boot
            refine ⟨hB.mode, fun p => ⟨fun hp => ?_, fun ⟨i, s', hba, hp⟩ => ?_⟩, fun i s' hi hR hAcq => ?_⟩
            · obtain ⟨i, s', hba, rfl⟩ := (hB.ports p).mp hp
              exact ⟨i, { s' with deferred := false },
                ⟨hba.lt, (hclOut.after i (Nat.zero_le _) hba.lt).2 s' hba.row, hba.bound, hba.acquiring, hba.boot⟩, rfl⟩
            · obtain ⟨sk', hR', rfl⟩ := hRowSomeBack i s' hba.lt hba.row
              exact (hB.ports p).mpr ⟨i, sk', ⟨hba.lt, hR', hba.bound, hba.acquiring, hba.boot⟩, hp⟩
            · obtain ⟨sk', hR', rfl⟩ := hRowSomeBack i s' hi hR
              have hb := hB.acquiring i sk' hi hR' hAcq
              exact ⟨hb.port_ne, hb.address, hb.remote⟩
          agrees := pres.receipt.agrees, queueMap := pres.receipt.queueMap
          heads := fun j sk hj hR hLen => by
            obtain ⟨sk', hR', rfl⟩ := hRowSomeBack j sk hj hR
            exact pres.receipt.heads j sk' hj hR' hLen
          tailsReady := pres.receipt.tailsReady
          tagPresent := fun e he => by
            obtain ⟨hLt, sk', hR'⟩ := pres.receipt.tagPresent e he
            exact ⟨hLt, { sk' with deferred := false }, (hclOut.after e.1 (Nat.zero_le _) hLt).2 sk' hR'⟩
          emptyReady := fun j sk hj hR hLen => by
            obtain ⟨sk', hR', rfl⟩ := hRowSomeBack j sk hj hR
            exact pres.receipt.emptyReady j sk' hj hR' hLen
          rowNone := fun j hj hN => by
            obtain ⟨hPreN, hPend, hHand⟩ := pres.receipt.rowNone j hj ((hRowNoneIff j hj).mp hN)
            exact ⟨(hclPre.after j (Nat.zero_le _) hj).1 hPreN, hPend, hHand⟩
          rowSome := fun j skOut hj hR => by
            obtain ⟨sk', hR', rfl⟩ := hRowSomeBack j skOut hj hR
            obtain ⟨sk, hRPre, hrc⟩ := pres.receipt.rowSome j sk' hj hR'
            obtain ⟨esR, metR, payR, hrq⟩ := hrc.rxQueue
            refine ⟨{ sk with deferred := false },
              (hclPre.after j (Nat.zero_le _) hj).2 sk hRPre,
              { port := hrc.port, address := hrc.address, remote := hrc.remote, rx := hrc.rx
                deferred := rfl, bootstrap := hrc.bootstrap, wait_v6 := hrc.wait_v6
                tx_payload := hrc.tx_payload, tx_start := hrc.tx_start, tx_len := hrc.tx_len
                tx_tail := hrc.tx_tail, checkedCache := hrc.checkedCache, handle := hrc.handle
                rxQueue := ⟨esR, metR, payR, ⟨hrq.view, hrq.cap, hrq.datagrams, hrq.unbound, hrq.held⟩⟩
                txReadback := hrc.txReadback }⟩ }
    have hPreTagsLift : TableAcceptedTags mem n uPre → TableAcceptedTags mem n uPreOut := by
      intro hT j sk es met pay hj hR hV m hm
      obtain ⟨o, _, hA⟩ := hRows.law.agree uPre.rows j
      cases o with
      | none => rw [(hclPre.after j (Nat.zero_le _) hj).1 hA.row] at hR; cases Library.ok_inj hR
      | some sk0 =>
        have hEqS := Option.some.inj (Library.ok_inj
          ((hclPre.after j (Nat.zero_le _) hj).2 sk0 hA.row |>.symm.trans hR))
        subst hEqS
        exact hT j sk0 es met pay hj hA.row hV m hm
    exact ⟨uPreOut, ⟨hRecOut, pres.run, pres.kept⟩, hclPre.row_count, hPreTagsLift, rfl, rfl, hRowNoneIff,
      fun j sockOut hj hR => by
        obtain ⟨sock', hR', hSk⟩ := hRowSomeBack j sockOut hj hR
        exact ⟨sock', hR', Or.inr hSk⟩⟩

private theorem socket_check_source_recheck_retained_row {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {cOld c₁ c₂ : Cfg} (hOkOld : CfgOk cOld) (hOk₂ : CfgOk c₂)
    (hCap12 : c₂.cap = c₁.cap) (hBoot : c₂.boot = cOld.boot)
    {q : Udp.Host.Run} {ups : List Up'} {j : Usize}
    {sock₀ sock₁ : Socket U P} {pending : List Udp.Host.PendingSend}
    (hrc₁ : RetainedRowReceipt mem cOld c₁ q ups j sock₀ sock₁ pending)
    (hTag₀ : ∀ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock₀.tx es met pay →
      ∀ m ∈ es, MetaAcceptedTag m)
    (ad : Addr) (reads : UdpEffect.ReadsAs mem.AddressListInst ad c₂.addrs) :
    let cOld' : Cfg := { cOld with z4 := c₂.z4, z6 := c₂.z6 }
    ∃ sock₂, Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst sock₁ c₂.s4 c₂.s6 ad = ok sock₂ ∧
      RetainedRowReceipt mem cOld' c₂ q ups j sock₀ sock₂ pending := by
  intro cOld'
  obtain ⟨es₀, es₁, met₀, met₁, pay, hV₀, hV₁, hCap₁, hL₀, hL₁, _, hStrict₀₁, hEntries₁⟩ := hrc₁.txReadback
  have hml := slice_len_val met₁
  obtain ⟨t', met₂, hlo⟩ :=
    UdpQueue.check_sources_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.AddressListInst hM c₂.s4 c₂.s6 ad c₂.addrs reads
      sock₁.tx.start sock₁.tx.len (Slice.len met₁)
      (by rw [hml]; exact hV₁.entries) (by rw [hml]; exact hV₁.room)
      (by rw [hml]; exact hV₁.start) (by rw [hml]; exact hV₁.fitsM)
      es₁ hV₁.len.symm (sock₁.tx.len.val - 0) 0#usize sock₁.tx.meta met₁
      (by simp) (by simp) hV₁.hmeta hml.symm (fun k hk _ => by rw [hml]; exact hV₁.slots k hk)
  have hex : ∀ k (hk : k < es₁.length), ∃ m₂, met₂.val[(sock₁.tx.start.val + k) % met₁.length]? = some m₂ ∧
      StrictRechecked c₂.s4 c₂.s6 c₂.addrs es₁[k] m₂ := fun k hk => by
    have := hlo.after k hk (Nat.zero_le _); rwa [hml] at this
  choose gM hgSlot hgRec using hex
  let es₂ := List.ofFn (fun i : Fin es₁.length => gM i.val i.isLt)
  have hEs₂Len : es₂.length = es₁.length := by simp [es₂]
  have hStrict₀₂ : List.Forall₂ (StrictRechecked c₂.s4 c₂.s6 c₂.addrs) es₀ es₂ := by
    rw [List.forall₂_iff_get]
    refine ⟨by omega, fun k hk0 hk2 => ?_⟩
    have hk1 : k < es₁.length := by omega
    have hkp : k < pending.length := by omega
    have h01 := (List.forall₂_iff_get.mp hStrict₀₁).2 k hk0 hk1
    have h12 : StrictRechecked c₂.s4 c₂.s6 c₂.addrs es₁[k] es₂[k] := by
      simpa only [es₂, List.getElem_ofFn] using hgRec k hk1
    have hEnt₁ := hEntries₁ k hk0 hk1 hkp
    have hFam₀ : same_family es₀[k].local es₀[k].remote = ok true := by
      rcases hEnt₁.status with ⟨_, _, hB, _⟩ | ⟨_, _, hR, _⟩ | ⟨_, _, _, hF, _, _, _, _⟩ |
        ⟨_, _, _, hF, _, _, _, _, _, _, _⟩ | ⟨_, _, _, hF, _, _, _, _⟩
      · rw [← hEnt₁.localEq, ← hEnt₁.remoteEq]; exact same_family_of_bootSend hB.boot_send
      · rw [← hEnt₁.localEq, ← hEnt₁.remoteEq]; exact same_family_of_bootSend hR.boot.boot_send
      · rw [← hEnt₁.localEq, ← hEnt₁.remoteEq]; exact hF
      · rw [← hEnt₁.localEq, ← hEnt₁.remoteEq]; exact hF
      · rw [← hEnt₁.localEq, ← hEnt₁.remoteEq]; exact hF
    exact strictRechecked_trans (hTag₀ es₀ met₀ pay hV₀ es₀[k] (List.getElem_mem hk0)) hFam₀ h01 h12
  have hSameBut₀₂ : List.Forall₂ (SameBut c₂.s4 c₂.s6 c₂.addrs) es₀ es₂ :=
    hStrict₀₂.imp (fun _ _ h => UdpQueue.QueueRechecked.sameBut h)
  have hLayout₂ : UdpRing.Layout pay.length sock₁.tx.tail.val (es₂.map UdpQueue.run) := by
    have hRuns : es₂.map UdpQueue.run = es₁.map UdpQueue.run := by
      apply List.ext_getElem (by simp [hEs₂Len])
      intro k hk1 _; simp only [List.getElem_map, es₂, List.getElem_ofFn]
      have ⟨hR, _⟩ := hgRec k (by simpa [hEs₂Len] using hk1); unfold UdpQueue.run; rw [hR]
    rw [hRuns]; exact hV₁.layout
  have hView₂ : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      { sock₁.tx with «meta» := t' } es₂ met₂ pay :=
    ⟨hlo.metas, hV₁.hpay, hlo.length ▸ hV₁.entries, (by rw [hEs₂Len]; exact hV₁.len),
      hlo.length ▸ hV₁.room, hlo.length ▸ hV₁.start,
      (fun k hk => by rw [hlo.length]; simp only [es₂, List.getElem_ofFn]; exact hgSlot k (hEs₂Len ▸ hk)),
      hLayout₂, hV₁.fitsP, hlo.length ▸ hV₁.fitsM⟩
  have hQCall : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst sock₁.tx c₂.s4 c₂.s6 ad = ok { sock₁.tx with «meta» := t' } := by
    unfold Queue.check_sources; simp only [hV₁.hmeta, bind_ok, hlo.call]
  have hOkOld' : CfgOk cOld' :=
    ⟨hOkOld.min_receive_buffer, hOkOld.s4_not_group, hOkOld.s6_not_group,
     hOkOld.addrs4, hOkOld.addrs6_not_group, hOkOld.no_any_ip⟩
  have hPosEntry : ∀ k (hk0 : k < es₀.length) (hk2 : k < es₂.length) (hkp : k < pending.length),
      RetainedSendEntry cOld' c₂ pay.val es₀[k] es₂[k] pending[k] := fun k hk0 hk2 hkp => by
    have hSend0 := (hEntries₁ k hk0 (by omega) hkp).histSend
    have hSend' : SendOf cOld' pay.val es₀[k] pending[k].taken :=
      ⟨by
          obtain ⟨o, ho⟩ := hSend0.outbound
          refine ⟨o, ⟨ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df, ?_⟩⟩
          rcases ho.source with hcs | hbs | hrv
          · exact Or.inl ⟨hcs.specified, hcs.not_revoked, hcs.resolved, hcs.held⟩
          · exact Or.inr (Or.inl ⟨hbs.unspecified, hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, hbs.asked⟩)
          · exact Or.inr (Or.inr ⟨hrv.revoked, ⟨hrv.boot.unspecified, hrv.boot.acquiring,
              hrv.boot.v4, hrv.boot.zero, hrv.boot.boot_send, hrv.boot.asked⟩⟩),
       hSend0.destination, hSend0.dst_port, hSend0.data, hSend0.no_options,
       hSend0.reported, hSend0.source, hSend0.fits, hSend0.ended⟩
    exact retainedSendEntry_of_strictRechecked hOkOld' hOk₂ hBoot
      ((List.forall₂_iff_get.mp hStrict₀₂).2 k hk0 hk2) hSend'
  obtain ⟨esR, metR, payR, hrq⟩ := hrc₁.rxQueue
  have buildR : ∀ (sOut : Socket U P),
      sOut.port = sock₁.port → sOut.address = sock₁.address → sOut.remote = sock₁.remote →
      sOut.rx = sock₁.rx → sOut.deferred = sock₁.deferred → sOut.bootstrap = sock₁.bootstrap →
      sOut.wait_v6 = sock₁.wait_v6 → sOut.tx = { sock₁.tx with «meta» := t' } →
      (match sock₀.address with
        | none =>
            sOut.checked4 = UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs (.V4 (Array.repeat 4#usize 0#u8)) ∧
            sOut.checked6 = UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs (.V6 (Array.repeat 16#usize 0#u8))
        | some (.V4 o) =>
            sOut.checked4 = UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs (.V4 o) ∧ sOut.checked6 = .Unchecked
        | some (.V6 o) =>
            sOut.checked4 = .Unchecked ∧ sOut.checked6 = UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs (.V6 o)) →
      RetainedRowReceipt mem cOld' c₂ q ups j sock₀ sOut pending := by
    intro sOut hp ha hr hrx hd hb hw htxEq hCache
    have hpo : portOfSock sOut = portOfSock sock₁ := by simp [portOfSock, hp, ha, hr]
    have hent : heldOfEntry sOut payR.val = heldOfEntry sock₁ payR.val := by funext m; simp [heldOfEntry, hpo, hp]
    refine ⟨hp.trans hrc₁.port, ha.trans hrc₁.address, hr.trans hrc₁.remote, hrx.trans hrc₁.rx,
      hd.trans hrc₁.deferred, hb.trans hrc₁.bootstrap, hw.trans hrc₁.wait_v6,
      (by rw [htxEq]; exact hrc₁.tx_payload), (by rw [htxEq]; exact hrc₁.tx_start),
      (by rw [htxEq]; exact hrc₁.tx_len), (by rw [htxEq]; exact hrc₁.tx_tail),
      hCache, by rw [hrc₁.handle, hp, hpo],
      ⟨esR, metR, payR, ⟨by rw [hrx]; exact hrq.view, hCap12 ▸ hrq.cap, hrq.datagrams,
        fun e => hrq.unbound (by rw [← hp]; exact e),
        fun e => by rw [hent, hpo]; exact hrq.held (by rw [← hp]; exact e)⟩⟩,
      ⟨es₀, es₂, met₀, met₂, pay, hV₀, by rw [htxEq]; exact hView₂, hCap12 ▸ hCap₁,
        hL₀, hEs₂Len.trans hL₁, hSameBut₀₂, hStrict₀₂, hPosEntry⟩⟩
  rcases ha : sock₁.address with _ | a'
  · have ha0 : sock₀.address = none := hrc₁.address.symm.trans ha
    let sOut : Socket U P := { sock₁ with
      address := none,
      checked4 := UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs (.V4 (Array.repeat 4#usize 0#u8)),
      checked6 := UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs (.V6 (Array.repeat 16#usize 0#u8)),
      tx := { sock₁.tx with «meta» := t' } }
    exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
      buildR sOut rfl ha.symm rfl rfl rfl rfl rfl rfl (by simp [ha0, sOut])⟩
  · rcases a' with o | o
    · have ha0 : sock₀.address = some (.V4 o) := hrc₁.address.symm.trans ha
      let sOut : Socket U P := { sock₁ with
        checked4 := UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs (.V4 o), checked6 := .Unchecked,
        tx := { sock₁.tx with «meta» := t' } }
      exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
        buildR sOut rfl rfl rfl rfl rfl rfl rfl rfl (by simp [ha0, sOut])⟩
    · have ha0 : sock₀.address = some (.V6 o) := hrc₁.address.symm.trans ha
      let sOut : Socket U P := { sock₁ with
        checked4 := .Unchecked, checked6 := UdpEffect.checkOf c₂.s4 c₂.s6 c₂.addrs (.V6 o),
        tx := { sock₁.tx with «meta» := t' } }
      exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
        buildR sOut rfl rfl rfl rfl rfl rfl rfl rfl (by simp [ha0, sOut])⟩

/-- Run a subsequent `Udp.check_sources` pass directly on an existing
`RetainedCheckSourcesReceipt` (after a prior drift or withdrawal, allowing new
addresses, source drift, further withdrawal to `SourceCheck.Withdrawn`, or an
address returning to `SourceCheck.Held`). -/
theorem RetainedCheckSourcesReceipt.recheck_again
    {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRowsLaw : RowsLawful (uRowsMix mem)) (hRows : RowsOk (uRowsMix mem))
    {cOld c₁ c₂ : Cfg} {u₀ u₁ uBase uOut : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld c₁ u₀ u₁ q ups n tagged)
    (hPreTags : TableAcceptedTags mem n u₀)
    (hOkOld : CfgOk cOld) (hOk₂ : CfgOk c₂)
    (hCap : c₂.cap = cOld.cap) (hEph : c₂.ephemeralKey = cOld.ephemeralKey)
    (hSlots : c₂.slotCount = cOld.slotCount) (hBoot : c₂.boot = cOld.boot)
    (hRowsEq : uBase.rows = u₁.rows) (hTurn : uBase.turn = u₁.turn)
    (hChosen : uBase.chosen = u₁.chosen) (hDef : uBase.deferred_at = u₁.deferred_at)
    (hErr : uBase.send_error = u₁.send_error) (hErrAt : uBase.send_error_at = u₁.send_error_at)
    (hBootEq : uBase.bootstrap = u₁.bootstrap) (hTooBig : uBase.too_big = u₁.too_big)
    (hEphKey : uBase.ephemeral_key = u₁.ephemeral_key) (hEphB : uBase.ephemeral_binds = u₁.ephemeral_binds)
    (hS4 : UdpEffect.source4Of uBase.source4 c₂.addrs = c₂.s4)
    (hS6 : uBase.source6 = c₂.s6) (hZ4 : uBase.size4_max = c₂.z4) (hZ6 : uBase.size6_max = c₂.z6)
    (hReads : UdpEffect.ReadsAs mem.AddressListInst uBase.addresses c₂.addrs)
    (hCheck : Udp.check_sources mem uBase = ok uOut) :
    RetainedCheckSourcesReceipt mem { cOld with z4 := c₂.z4, z6 := c₂.z6 } c₂ u₀ uOut q ups n tagged := by
  let cOld' : Cfg := { cOld with z4 := c₂.z4, z6 := c₂.z6 }
  have hCap12 : c₂.cap = c₁.cap := hCap.trans rec.cNewCap.symm
  unfold Udp.check_sources at hCheck
  have hS4Call : source4_of mem.AddressListInst uBase.source4 uBase.addresses = ok c₂.s4 := by
    rw [UdpEffect.source4_of_eq hReads, hS4]
  rw [hS4Call, bind_ok, hRowsEq, rec.count, bind_ok] at hCheck
  obtain ⟨rowsOut, hLoop, hOkOut⟩ := Library.bind_ok_inv hCheck
  cases Library.ok_inj hOkOut
  have hLoopRec : ∀ t i out,
      Udp.check_sources_loop mem t c₂.s4 c₂.s6 uBase.addresses n i = ok out →
      (∀ j, j.val < n.val → i.val ≤ j.val → (uRowsMix mem).row t j = (uRowsMix mem).row u₁.rows j) →
      (∀ j, j.val < n.val → j.val < i.val → (uRowsMix mem).row t j = ok none →
        (uRowsMix mem).row u₀.rows j = ok none ∧ pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (∀ j sock₂, j.val < n.val → j.val < i.val → (uRowsMix mem).row t j = ok (some sock₂) →
        ∃ sock₀, (uRowsMix mem).row u₀.rows j = ok (some sock₀) ∧
          RetainedRowReceipt mem cOld' c₂ q.udp ups j sock₀ sock₂ (pendingAtRow j tagged)) →
      (uRowsMix mem).count t = ok n → Udp.Host.udpSlotCount (uRowsMix mem) t = c₂.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsMix mem).row t j = ok (some sj) →
        (uRowsMix mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      BootOk mem c₂ t q.udp.host.bootstrap n →
      ResolutionHeads mem t n (fun j => (pendingAtRow j tagged).head?) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsMix mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsMix mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      RetainedCheckSourcesReceipt mem cOld' c₂ u₀ { uBase with rows := out, source4 := c₂.s4 } q ups n tagged := by
    apply Udp.check_sources_loop.fixpoint_induct mem c₂.s4 c₂.s6 uBase.addresses n
      (motive := fun loop => ∀ t i out, loop t i = ok out →
        (∀ j, j.val < n.val → i.val ≤ j.val → (uRowsMix mem).row t j = (uRowsMix mem).row u₁.rows j) →
        (∀ j, j.val < n.val → j.val < i.val → (uRowsMix mem).row t j = ok none →
          (uRowsMix mem).row u₀.rows j = ok none ∧ pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
        (∀ j sock₂, j.val < n.val → j.val < i.val → (uRowsMix mem).row t j = ok (some sock₂) →
          ∃ sock₀, (uRowsMix mem).row u₀.rows j = ok (some sock₀) ∧
            RetainedRowReceipt mem cOld' c₂ q.udp ups j sock₀ sock₂ (pendingAtRow j tagged)) →
        (uRowsMix mem).count t = ok n → Udp.Host.udpSlotCount (uRowsMix mem) t = c₂.slotCount →
        (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
        (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsMix mem).row t j = ok (some sj) →
          (uRowsMix mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
          ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
        BootOk mem c₂ t q.udp.host.bootstrap n →
        ResolutionHeads mem t n (fun j => (pendingAtRow j tagged).head?) →
        (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsMix mem).row t e.1 = ok (some sock)) →
        (∀ j sock, j.val < n.val → (uRowsMix mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
        RetainedCheckSourcesReceipt mem cOld' c₂ u₀ { uBase with rows := out, source4 := c₂.s4 } q ups n tagged)
    · exact Loop.answers_admissible2 _
    · intro loop ih t i out run hTail hDoneN hDoneS hCnt hSl hPorts hApart hBootT hHeads hTagP hEmpR
      dsimp only at run; split at run
      · rename_i hlt
        obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run
        obtain ⟨t2, hupd, run⟩ := Library.bind_ok_inv run
        obtain ⟨i1, hi1, run⟩ := Library.bind_ok_inv run
        obtain ⟨v1, hv1, hv1Val⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        cases Library.ok_inj (hv1.symm.trans hi1)
        have hi1Val : i1.val = i.val + 1 := by rw [hv1Val]; rfl
        cases o with
        | none =>
          cases Library.ok_inj hupd; rw [hRows.none_back t i back hrm] at run
          obtain ⟨_, _, hreadI, hmutI⟩ := hRowsLaw.1 t i; cases (Library.ok_pair_inj (hmutI.symm.trans hrm)).1
          exact ih t i1 out run (fun j hj hge => hTail j hj (by omega))
            (fun j hj hj1 hr => by
              by_cases hji : j.val < i.val
              · exact hDoneN j hj hji hr
              · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
                subst hjeq; exact rec.rowNone j hj ((hTail j hj (le_refl _)).symm.trans hr))
            (fun j sj hj hj1 hr => by
              by_cases hji : j.val < i.val
              · exact hDoneS j sj hj hji hr
              · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
                subst hjeq; rw [hreadI] at hr; cases Library.ok_inj hr)
            hCnt hSl hPorts hApart hBootT hHeads hTagP hEmpR
        | some sock₁ =>
          obtain ⟨sock₂, hck, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
          obtain ⟨_, _, hread, hmut⟩ := hRowsLaw.1 t i; cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
          have hRead1 : (uRowsMix mem).row u₁.rows i = ok (some sock₁) := (hTail i hlt (le_refl _)).symm.trans hread
          obtain ⟨sock₀, hRead0, hrc₁⟩ := rec.rowSome i sock₁ hlt hRead1
          obtain ⟨sockSim, hckSim, hrc₂⟩ :=
            socket_check_source_recheck_retained_row hM hOkOld hOk₂ hCap12 hBoot hrc₁
              (fun es met pay hV m hm => hPreTags i sock₀ es met pay hlt hRead0 hV m hm)
              uBase.addresses hReads
          obtain rfl := Library.ok_inj (hck.symm.trans hckSim)
          have hwrit := hRows.law.write t i sock₁ back hrm sock₂
          have hP2 : sock₂.port = sock₁.port := hrc₂.port.trans hrc₁.port.symm
          have hA2 : sock₂.address = sock₁.address := hrc₂.address.trans hrc₁.address.symm
          have hR2 : sock₂.remote = sock₁.remote := hrc₂.remote.trans hrc₁.remote.symm
          have hB2 : sock₂.bootstrap = sock₁.bootstrap := hrc₂.bootstrap.trans hrc₁.bootstrap.symm
          have hW2 : sock₂.wait_v6 = sock₁.wait_v6 := hrc₂.wait_v6.trans hrc₁.wait_v6.symm
          have hL2 : sock₂.tx.len = sock₁.tx.len := hrc₂.tx_len.trans hrc₁.tx_len.symm
          have hpo : portOfSock sock₂ = portOfSock sock₁ := by simp [portOfSock, hP2, hA2, hR2]
          refine ih (back (some sock₂)) i1 out run ?_ ?_ ?_ (hwrit.count.trans hCnt)
            ((udpSlotCount_row_mut (uRowsMix mem) hRows hCnt hread hrm).trans hSl) ?_ ?_ ?_ ?_ ?_ ?_
          · intro j hj hge; have hne : j ≠ i := fun e => by subst e; omega
            rw [hwrit.rows j, ite_eq_right hne]; exact hTail j hj (by omega)
          · intro j hj hj1 hr; rw [hwrit.rows j] at hr
            by_cases e : j = i
            · subst e; simp at hr
            · rw [ite_eq_right e] at hr
              exact hDoneN j hj (by have : j.val ≠ i.val := fun h => e (UScalar.eq_of_val_eq h); omega) hr
          · intro j sj hj hj1 hr; rw [hwrit.rows j] at hr
            by_cases e : j = i
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr; subst sj
              exact ⟨sock₀, hRead0, hrc₂⟩
            · rw [ite_eq_right e] at hr
              exact hDoneS j sj hj (by have : j.val ≠ i.val := fun h => e (UScalar.eq_of_val_eq h); omega) hr
          · intro p; rw [hPorts p]; constructor
            · rintro ⟨j, sj, hb, rfl⟩; by_cases e : j = i
              · subst e; have hbr := hb.row; rw [hread, ok.injEq, Option.some.injEq] at hbr; subst sj
                exact ⟨j, sock₂, ⟨hb.lt, by rw [hwrit.rows j]; simp, by rw [hP2]; exact hb.bound⟩, hpo.symm⟩
              · exact ⟨j, sj, ⟨hb.lt, by rw [hwrit.rows j, ite_eq_right e]; exact hb.row, hb.bound⟩, rfl⟩
            · rintro ⟨j, sj, hb, rfl⟩; have hr := hb.row; rw [hwrit.rows j] at hr
              by_cases e : j = i
              · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr; subst sj
                exact ⟨j, sock₁, ⟨hb.lt, hread, by rw [← hP2]; exact hb.bound⟩, hpo⟩
              · rw [ite_eq_right e] at hr; exact ⟨j, sj, ⟨hb.lt, hr, hb.bound⟩, rfl⟩
          · intro j k sj sk hj hk hsj hsk hpj hpk hjk; rw [hwrit.rows j] at hsj; rw [hwrit.rows k] at hsk
            by_cases ej : j = i <;> by_cases ek : k = i
            · exact absurd (ej.trans ek.symm) hjk
            · subst ej; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hsj; subst sj; rw [ite_eq_right ek] at hsk; rw [hpo]
              exact hApart j k sock₁ sk hj hk hread hsk (by rw [← hP2]; exact hpj) hpk hjk
            · subst ek; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hsk; subst sk; rw [ite_eq_right ej] at hsj; rw [hpo]
              exact hApart j k sj sock₁ hj hk hsj hread hpj (by rw [← hP2]; exact hpk) hjk
            · rw [ite_eq_right ej] at hsj; rw [ite_eq_right ek] at hsk; exact hApart j k sj sk hj hk hsj hsk hpj hpk hjk
          · exact boot_replace hBootT rfl i sock₁ sock₂ hread hwrit.rows hP2 hB2 hA2 hR2
          · intro j sj hj hrowj hne; rw [hwrit.rows j] at hrowj
            by_cases e : j = i
            · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj; rw [hW2]
              exact hHeads j sock₁ hj hread (by rwa [← hL2])
            · rw [ite_eq_right e] at hrowj; exact hHeads j sj hj hrowj hne
          · intro entry hmem; obtain ⟨hltE, sk, hsk⟩ := hTagP entry hmem; refine ⟨hltE, ?_⟩
            by_cases e : entry.1 = i
            · exact ⟨sock₂, by rw [hwrit.rows entry.1, ite_eq_left e]⟩
            · exact ⟨sk, by rw [hwrit.rows entry.1, ite_eq_right e]; exact hsk⟩
          · intro j sj hj hrowj hzero; rw [hwrit.rows j] at hrowj
            by_cases e : j = i
            · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj; rw [hW2]
              exact hEmpR j sock₁ hj hread (hL2.symm.trans hzero)
            · rw [ite_eq_right e] at hrowj; exact hEmpR j sj hj hrowj hzero
      · rename_i hge; cases Library.ok_inj run
        refine
          { cNewCap := hCap, cNewEph := hEph, cNewSlots := hSlots, cNewBoot := hBoot,
            cNewZ4 := rfl, cNewZ6 := rfl
            config := ⟨rfl, hS6, hZ4, hZ6, hReads, by rw [hErr, hErrAt]; exact rec.config.send_error, hOk₂⟩
            turnEq := hTurn.trans rec.turnEq, chosenEq := hChosen.trans rec.chosenEq
            deferredAtEq := hDef.trans rec.deferredAtEq
            sendErrorEq := hErr.trans rec.sendErrorEq, sendErrorAtEq := hErrAt.trans rec.sendErrorAtEq
            bootstrapEq := hBootEq.trans rec.bootstrapEq
            bootstrapMode := by rw [hBootEq, rec.bootstrapMode, rec.cNewBoot, hBoot]
            tooBigEq := hTooBig.trans rec.tooBigEq
            ephemeral := ⟨hEphKey.trans (rec.ephemeral.1.trans (rec.cNewEph.trans hEph.symm)),
              by rw [hEphB]; exact rec.ephemeral.2⟩
            count := hCnt, slots := hSl, ports := hPorts, nodup := rec.nodup, apart := hApart
            heldPorts := rec.heldPorts, errs := by rw [hErr]; exact rec.errs
            sentBound := rec.sentBound, perm := rec.perm, far := rec.far, boot := hBootT
            agrees := rec.agrees, queueMap := rec.queueMap, heads := hHeads
            tailsReady := rec.tailsReady, tagPresent := hTagP, emptyReady := hEmpR
            rowNone := fun j hj => hDoneN j hj (by scalar_tac)
            rowSome := fun j sj hj => hDoneS j sj hj (by scalar_tac) }
  exact hLoopRec u₁.rows 0#usize rowsOut (by rw [← hS6]; exact hLoop) (fun _ _ _ => rfl)
    (fun _ _ h => (Nat.not_lt_zero _ h).elim) (fun _ _ _ h => (Nat.not_lt_zero _ h).elim)
    rec.count (rec.slots.trans (rec.cNewSlots.trans hSlots.symm)) rec.ports rec.apart
    (by
      have hB := rec.boot
      exact ⟨by rw [hBoot, ← rec.cNewBoot]; exact hB.mode,
        fun p => by
          have hp := hB.ports p
          constructor
          · intro hIn; obtain ⟨i, s', hba, rfl⟩ := hp.mp hIn
            exact ⟨i, s', ⟨hba.lt, hba.row, hba.bound, hba.acquiring, by rw [hBoot, ← rec.cNewBoot]; exact hba.boot⟩, rfl⟩
          · rintro ⟨i, s', hba, rfl⟩
            exact hp.mpr ⟨i, s', ⟨hba.lt, hba.row, hba.bound, hba.acquiring, by rw [rec.cNewBoot, ← hBoot]; exact hba.boot⟩, rfl⟩,
        hB.acquiring⟩)
    rec.heads rec.tagPresent rec.emptyReady

end RefreshAfterUnblockedAndRecheck

#print axioms RetainedRefreshPreservation.after_unblocked
#print axioms RetainedCheckSourcesReceipt.recheck_again

end StackGlue.Poll
