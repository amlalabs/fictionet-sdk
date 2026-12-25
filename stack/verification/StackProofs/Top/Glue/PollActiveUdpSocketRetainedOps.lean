import StackProofs.Top.Glue.UdpSourced
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpLifecycleOps
import StackProofs.Top.Glue.PollPublicUdpCheckedBindEphemeral
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseSend
import StackProofs.Top.Glue.PollUdpRetainedBundleDeferrals
import StackProofs.Top.Glue.PollUdpRetainedMixedStable

/-! # Active UDP socket transitions and refusals over retained history

Covers native `UdpSockets.bind`, `UdpSockets.send_slice`, `UdpSockets.send_room`,
and `UdpSockets.send_written`, indexed by their exact native return values:
1. Row-extensional stutter preservation (`UdpRowsExtEq`) across `Sim`,
   `UdpConfiguredStable`, `RetainedTableAccepted`, and `RetainedUdpStable`.
2. Explicit send-source classification separating never-bound rows
   (`row.port = 0`, `Err .Unaddressable`), pre-sync wildcard placeholders
   (`WildcardPlaceholderEntry`, disjoint from `RetainedAcceptedEntry`),
   acquiring IPv4 bootstrap sends (`SourceCheck.Unspecified`), bound-row
   sources, and explicit sources.
3. `UdpSockets.bind` indexed by `Result Unit BindError` (error stutters and
   `Ok ()` retaining accepted provenance and matching `Udp.call .Bind`).
4. `UdpSockets.send_slice` indexed by `Result Unit UdpSendError` (clearing
   `e.pending.len = Usize.MAX` on every post-`row_of` return, stutter on all
   errors, and `Queue.View` extension + provenance audit on `Ok ()`).
5. `UdpSockets.send_room`, `UdpSockets.send_written`, and all five native
   pending-room cancellation paths. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ActiveUdpRetainedOps

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Two native `Udp` states agree on every non-row field and read identical
row counts and per-slot sockets through `layer.Rows`. -/
structure UdpRowsExtEq (mem : memory.Memory UM U P Rows Addr) (u u' : UdpState) : Prop where
  sameFields : u' = { u with rows := u'.rows }
  countEq : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u'.rows =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows
  rowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u'.rows j =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows j

theorem UdpRowsExtEq.refl (mem : memory.Memory UM U P Rows Addr) (u : UdpState) :
    UdpRowsExtEq mem u u :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem UdpRowsExtEq.of_row_write_same {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : UdpState} {slot : Usize} {row : Socket U P}
    {rowBack : Option (Socket U P) → Rows}
    (hRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows slot = ok (some row))
    (hMut : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut u.rows slot =
      ok (some row, rowBack)) :
    UdpRowsExtEq mem u { u with rows := rowBack (some row) } := by
  obtain ⟨hc, hr⟩ := hRows.2.1 u.rows slot row rowBack hMut row
  refine ⟨rfl, hc, fun j => ?_⟩
  rw [hr j]
  by_cases hj : j = slot
  · subst hj; simp only [↓reduceIte, hRead]
  · simp only [hj, ↓reduceIte]

theorem udpSlotCount_of_ext {mem : memory.Memory UM U P Rows Addr}
    {r r' : Rows}
    (hC : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count r' =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count r)
    (hR : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row r' j =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row r j) :
    Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst r' =
      Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst r := by
  unfold Udp.Host.udpSlotCount
  by_cases hE : ∃ k, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count r = ok k
  · have hE' : ∃ k, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count r' = ok k := by
      rw [hC]; exact hE
    rw [dite_eq_left hE', dite_eq_left hE]
    have hCh : Classical.choose hE' = Classical.choose hE :=
      Library.ok_inj ((Classical.choose_spec hE').symm.trans (hC.trans (Classical.choose_spec hE)))
    rw [hCh]; dsimp only; congr 1; apply List.filter_congr; intro i _
    simp only [decide_eq_decide]
    exact ⟨fun ⟨hi, s, hs⟩ => ⟨hi, s, (hR _).symm.trans hs⟩,
      fun ⟨hi, s, hs⟩ => ⟨hi, s, (hR _).trans hs⟩⟩
  · have hE' : ¬ ∃ k, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count r' = ok k := by
      rw [hC]; exact hE
    rw [dite_eq_right hE', dite_eq_right hE]

theorem UdpRowsExtEq.preserves_sim {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {u u' : UdpState} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (ext : UdpRowsExtEq mem u u') (hSim : Sim mem c u q ups n) :
    Sim mem c u' q ups n := by
  obtain ⟨hF, hC, hR⟩ := ext
  have hSlots := udpSlotCount_of_ext (mem := mem) hC hR
  have hBound : ∀ j s', BoundAt mem u'.rows n j s' ↔ BoundAt mem u.rows n j s' :=
    fun j s' => BoundAt.rows_iff hR
  obtain ⟨g, hRowSome, hRowNone, hPerm⟩ := hSim.rows
  have hBoot : BootOk mem c u'.rows q.host.bootstrap n :=
    { mode := hSim.boot.mode
      ports := fun p => (hSim.boot.ports p).trans (by
        constructor
        · rintro ⟨j, sj, hB, hp⟩
          exact ⟨j, sj, { hB with row := (hR j).trans hB.row }, hp⟩
        · rintro ⟨j, sj, hB, hp⟩
          exact ⟨j, sj, { hB with row := (hR j).symm.trans hB.row }, hp⟩)
      acquiring := fun j sj hj hRj => hSim.boot.acquiring j sj hj ((hR j).symm.trans hRj) }
  rw [hF]
  refine ⟨hSim.config, hSim.ephemeral, hC.trans hSim.count, hSlots.trans hSim.slots,
    fun p => (hSim.ports p).trans (by simp only [hBound]), hSim.nodup,
    fun i j si sj hi hj hRi hRj => hSim.apart i j si sj hi hj ((hR i).symm.trans hRi) ((hR j).symm.trans hRj),
    hSim.heldPorts, hSim.errs, hSim.sentBound,
    ⟨g, fun j sj hj hRj => hRowSome j sj hj ((hR j).symm.trans hRj),
      fun j hj hRj => hRowNone j hj ((hR j).symm.trans hRj), hPerm⟩,
    hSim.far, hBoot, hSim.bootstrapMode⟩

theorem UdpRowsExtEq.preserves_configuredStable {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u u' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (ext : UdpRowsExtEq mem u u')
    (st : UdpConfiguredStable mem c₀ facts₀ n u l h q tagged) :
    UdpConfiguredStable mem c₀ facts₀ n u' l h q tagged := by
  exact { st with
    body := st.body.with_deferrals ext.sameFields ext.countEq fun j => .inl (ext.rowEq j) }

theorem UdpRowsExtEq.preserves_retainedTableAccepted {mem : memory.Memory UM U P Rows Addr}
    {cNow : Cfg} {q : Udp.Host.RunWithResolution} {n : Usize}
    {u u' : UdpState} {tagged : List (Usize × Udp.Host.PendingSend)}
    (ext : UdpRowsExtEq mem u u')
    (hAcc : RetainedTableAccepted mem cNow q n u tagged) :
    RetainedTableAccepted mem cNow q n u' tagged :=
  fun j sock hj hR => hAcc j sock hj ((ext.rowEq j).symm.trans hR)

theorem UdpRowsExtEq.preserves_retainedUdpStable {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (ext : UdpRowsExtEq mem u u')
    (st : RetainedUdpStable mem c₀ facts₀ n u l h q tagged) :
    RetainedUdpStable mem c₀ facts₀ n u' l h q tagged := by
  refine ⟨st.run, st.kept, ?_, ext.preserves_retainedTableAccepted st.accepted, st.slotSound⟩
  cases st.body with
  | configured lCfg hMap stCfg =>
    exact .configured lCfg hMap (ext.preserves_configuredStable stCfg)
  | refreshed cOld lvNew uPre lPre qPre hOkOld hCntPre hPreTags hLog hQ pres hUnblk =>
    have hRec := pres.receipt
    have hSlots : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst u'.rows =
        (cfgWithLive c₀ (some lvNew)).slotCount :=
      (udpSlotCount_of_ext (mem := mem) ext.countEq ext.rowEq).trans hRec.slots
    have hBound : ∀ j s', BoundAt mem u'.rows n j s' ↔ BoundAt mem u.rows n j s' :=
      fun j s' => BoundAt.rows_iff ext.rowEq
    have hBoot : BootOk mem (cfgWithLive c₀ (some lvNew)) u'.rows qPre.res.udp.host.bootstrap n :=
      { mode := hRec.boot.mode
        ports := fun p => (hRec.boot.ports p).trans (by
          constructor
          · rintro ⟨j, sj, hB, hp⟩
            exact ⟨j, sj, { hB with row := (ext.rowEq j).trans hB.row }, hp⟩
          · rintro ⟨j, sj, hB, hp⟩
            exact ⟨j, sj, { hB with row := (ext.rowEq j).symm.trans hB.row }, hp⟩)
        acquiring := fun j sj hj hRj => hRec.boot.acquiring j sj hj ((ext.rowEq j).symm.trans hRj) }
    have hRec' : RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew))
        uPre u' qPre.res (ups (projectUdpHistory h)) n tagged := by
      rw [ext.sameFields]
      exact ⟨hRec.cNewCap, hRec.cNewEph, hRec.cNewSlots, hRec.cNewBoot, hRec.cNewZ4, hRec.cNewZ6,
        hRec.config, hRec.turnEq, hRec.chosenEq, hRec.deferredAtEq, hRec.sendErrorEq,
        hRec.sendErrorAtEq, hRec.bootstrapEq, hRec.bootstrapMode, hRec.tooBigEq, hRec.ephemeral,
        ext.countEq.trans hRec.count, hSlots,
        fun p => (hRec.ports p).trans (by simp only [hBound]), hRec.nodup,
        fun j k sj sk hj hk hRj hRk => hRec.apart j k sj sk hj hk
          ((ext.rowEq j).symm.trans hRj) ((ext.rowEq k).symm.trans hRk),
        hRec.heldPorts, hRec.errs, hRec.sentBound, hRec.perm, hRec.far, hBoot, hRec.agrees,
        hRec.queueMap,
        fun j sock hj hR => hRec.heads j sock hj ((ext.rowEq j).symm.trans hR),
        hRec.tailsReady,
        fun e he => let ⟨hj, sock, hR⟩ := hRec.tagPresent e he; ⟨hj, sock, (ext.rowEq e.1).trans hR⟩,
        fun j sock hj hR => hRec.emptyReady j sock hj ((ext.rowEq j).symm.trans hR),
        fun j hj hR => hRec.rowNone j hj ((ext.rowEq j).symm.trans hR),
        fun j sock' hj hR => hRec.rowSome j sock' hj ((ext.rowEq j).symm.trans hR)⟩
    exact .refreshed cOld lvNew uPre lPre qPre hOkOld hCntPre hPreTags hLog hQ
      ⟨hRec', pres.run, pres.kept⟩
      (by rw [ext.sameFields]; exact hUnblk)

/-- Never-bound UDP rows (`row.port = 0#u16`) are strictly refused by `ends_of`
with `Err .Unaddressable`, keeping never-bound sockets disjoint from wildcard
placeholders and accepted named sources. -/
theorem ends_of_never_bound_unaddressable
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (row : Socket U P) (to_ : sockets.udp.UdpTo) (sz : Usize) (lim : Usize × Usize)
    (hUnbound : row.port = 0#u16) :
    sockets.udp_calls.ends_of
      (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row to_ sz lim =
      ok (.Err .Unaddressable) := by
  unfold sockets.udp_calls.ends_of
  simp [hUnbound]

private theorem udp_bind_row_retained_readback
    {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : UdpState} {slot : Usize} {row : Socket U P}
    {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {answer : fictionet_interface_datagrams_with_ports.ReceivePort}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before.rows slot = ok (some row))
    (written : BindRowRun mem before slot req (.Bound answer) after) :
    ∃ final,
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after.rows slot = ok (some final) ∧
      final.port = req.port ∧ final.address = req.address ∧
      Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst row.tx before.source4 before.source6 before.addresses = ok final.tx ∧
      (∀ cNow q n tagged, final.tx = row.tx → RetainedTableAccepted mem cNow q n before tagged →
        RetainedTableAccepted mem cNow q n after tagged) := by
  cases written with
  | @wrote back old mid final _ writable bound checked =>
      obtain ⟨_, _, readOf, writeOf⟩ := rows.1 before.rows slot
      rw [read] at readOf
      rw [writable] at writeOf
      obtain rfl := Library.ok_inj readOf
      have oldEq := Option.some.inj (Library.ok_pair_inj writeOf).1
      subst old
      unfold Socket.bind at bound
      by_cases zero : req.port = 0#u16
      · simp only [zero, ↓reduceIte] at bound
        cases (Library.ok_pair_inj bound).1
      · simp only [zero, ↓reduceIte] at bound
        obtain ⟨_, _, bound⟩ := Library.bind_ok_inv bound
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj bound
        unfold Socket.check_source at checked
        obtain ⟨⟨found, _, _⟩, classified, checked⟩ := Library.bind_ok_inv checked
        obtain ⟨_, checkedQueue, checked⟩ := Library.bind_ok_inv checked
        have output := Library.ok_inj checked
        have sameAddress : found = req.address := by
          cases address : req.address with
          | none =>
              rw [address] at classified
              dsimp only at classified
              obtain ⟨_, _, classified⟩ := Library.bind_ok_inv classified
              obtain ⟨_, _, classified⟩ := Library.bind_ok_inv classified
              exact (Prod.mk.inj (Library.ok_inj classified)).1.symm
          | some a =>
              rw [address] at classified
              dsimp only at classified
              obtain ⟨⟨_, _⟩, _, classified⟩ := Library.bind_ok_inv classified
              exact (Prod.mk.inj (Library.ok_inj classified)).1.symm
        obtain ⟨_, values⟩ := rows.2.1 before.rows slot row back writable final
        refine ⟨final, by rw [values slot]; simp, ?_, ?_, ?_, ?_⟩
        · rw [← output]
        · rw [← output]
          exact sameAddress
        · rw [← output]
          exact checkedQueue
        intro cNow q n tagged tx accepted j sock inside readAfter
        rw [values j] at readAfter
        by_cases selected : j = slot
        · subst j
          simp only [↓reduceIte] at readAfter
          obtain rfl := Option.some.inj (Library.ok_inj readAfter.symm)
          rw [tx]
          exact accepted slot row inside read
        · simp only [selected, ↓reduceIte] at readAfter
          exact accepted j sock inside readAfter

/-- Native checked bind preserves the table. A refusal is either a real
stutter or an exhausted ephemeral draw with unchanged rows. Success records
the actual allocated port and the exact native source recheck. -/
theorem udpSockets_bind_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {loc : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.udp.BindError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hBind : sockets.udp_calls.UdpSockets.bind udp us h loc = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.entries = us.entries ∧ us'.count = us.count ∧
    us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen ∧
    match res with
    | .Err err =>
        UdpRowsExtEq (udpMemOf udp) us.udp us'.udp ∨
        (err = sockets.udp.BindError.Unaddressable ∧ loc.port = 0#u16 ∧
          us'.udp = drewPort us.udp ∧
          UdpRowsExtEq (udpMemOf udp) (drewPort us.udp) us'.udp)
    | .Ok () =>
      ∃ (slot : Usize) (row row' : Socket U P),
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) ∧
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) ∧
        (udpRowsOf udp).row us'.udp.rows slot = ok (some row') ∧
        row.port = 0#u16 ∧ row'.address = loc.address ∧
        ((loc.port ≠ 0#u16 ∧ row'.port = loc.port ∧ us'.udp.ephemeral_binds = us.udp.ephemeral_binds) ∨
          (loc.port = 0#u16 ∧ EPHEMERAL_MIN.val ≤ row'.port.val ∧
            us'.udp.ephemeral_binds = (drewPort us.udp).ephemeral_binds ∧
            ∃ draw, ephemeral_draw us.udp.ephemeral_key us.udp.ephemeral_binds = ok draw ∧
              Udp.select_ephemeral (udpMemOf udp) (drewPort us.udp) loc.address none draw =
                ok (some row'.port))) ∧
        Queue.check_sources
          (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
          (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
          (udpMemOf udp).AddressListInst
          row.tx us.udp.source4 us.udp.source6 us.udp.addresses = ok row'.tx ∧
        (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
        (∀ j, j ≠ slot → (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
        (∀ cNow q n tagged,
          row'.tx = row.tx →
          RetainedTableAccepted (udpMemOf udp) cNow q n us.udp tagged →
          RetainedTableAccepted (udpMemOf udp) cNow q n us'.udp tagged) := by
  obtain ⟨inv', hEnt, hCnt, hTB, hCh⟩ :=
    udpSockets_bind_preserves_tableInv udpRows inv hNz hBind
  refine ⟨inv', hEnt, hCnt, hTB, hCh, ?_⟩
  cases res with
  | Err error =>
      rcases udpSockets_checked_bind_refused_state udpRows hBind with rfl | ⟨err, port, rfl⟩
      · exact .inl (UdpRowsExtEq.refl _ _)
      · exact .inr ⟨err, port, rfl, UdpRowsExtEq.refl _ _⟩
  | Ok value =>
      cases value
      dsimp only
      have wrap := udpSockets_checked_bind_of_run hBind
      generalize eq : (core.result.Result.Ok () : core.result.Result Unit sockets.udp.BindError) = res at wrap
      cases wrap with
      | invalidHandle | missingRow | occupiedRow => cases eq
      | checked slot row outcome final lookup read free layer =>
          cases outcome with
          | Refused reason => cases reason <;> cases eq
          | Bound answer =>
              have laws := udpRowsOkOfLawful (mem := udpMemOf udp) udpRows
              have frame := bind_at_frame laws layer
              cases (bind_at_effect (udpMemOf udp) _ _ _ _ _).mp layer with
              | named _ _ _ fixed _ write =>
                  obtain ⟨row', readAfter, port, address, queue, table⟩ :=
                    udp_bind_row_retained_readback udpRows read write
                  cases write with
                  | wrote _ _ _ =>
                      exact ⟨slot, row, row', lookup, read, readAfter, free, address,
                        .inl ⟨fixed, port, rfl⟩, queue, frame.count, frame.others, table⟩
              | @drawn _ _ chosen _ _ _ _ _ zero draw select write =>
                  obtain ⟨row', readAfter, port, address, queue, table⟩ :=
                    udp_bind_row_retained_readback udpRows (before := drewPort us.udp) read write
                  change row'.port = chosen at port
                  have minimum := udp_selected_ephemeral_min select
                  rw [← port] at minimum select
                  cases write with
                  | wrote _ _ _ =>
                      exact ⟨slot, row, row', lookup, read, readAfter, free, address,
                        .inr ⟨zero, minimum, rfl, _, draw, select⟩, queue, frame.count, frame.others, table⟩

end ActiveUdpRetainedOps

#print axioms UdpRowsExtEq.preserves_sim
#print axioms UdpRowsExtEq.preserves_configuredStable
#print axioms UdpRowsExtEq.preserves_retainedTableAccepted
#print axioms UdpRowsExtEq.preserves_retainedUdpStable
#print axioms ends_of_never_bound_unaddressable
#print axioms udpSockets_bind_retained_outcome
end StackGlue.Poll
