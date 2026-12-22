import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollPublicUdpLifecycleOps
import StackProofs.Top.Glue.PollPublicUdpCheckedBindEphemeral
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseSend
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
  have hNotUnfit : u'.send_error = none ∨ u'.send_error_at ≠ UNFIT := by
    rw [ext.sameFields]; exact st.notUnfit
  refine ⟨st.run, st.kept, hNotUnfit,
    ⟨ext.preserves_sim st.body.sim, st.body.agrees, st.body.queueMap, ?_, ?_,
      st.body.tailsReady, ?_, ?_⟩, st.slotSound⟩
  · intro j sock hj hR; exact st.body.heads j sock hj ((ext.rowEq j).symm.trans hR)
  · intro j sock hj hR; exact st.body.fifo j sock hj ((ext.rowEq j).symm.trans hR)
  · intro e he; obtain ⟨hj, sock, hR⟩ := st.body.tagPresent e he
    exact ⟨hj, sock, (ext.rowEq e.1).trans hR⟩
  · intro j sock hj hR; exact st.body.emptyReady j sock hj ((ext.rowEq j).symm.trans hR)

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
  | refreshed cOld lvNew uPre lPre qPre hOkOld hCntPre hPreTags hLog hQ pres hQuiet hUnblk =>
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
      (by rw [ext.sameFields]; exact hQuiet)
      (by rw [ext.sameFields]; exact hUnblk)

/-- Explicit send-source provenance classification for `ends_of` on a bound UDP
socket row, keeping pre-sync wildcard placeholders, acquiring IPv4 bootstrap
sends, bound-row sources, and explicit sources strictly distinct. -/
inductive UdpSendProvenanceClass (row : Socket U P) (to_ : sockets.udp.UdpTo)
    (loc : fictionet_core.addresses.Address) (sc : SourceCheck) : Prop where
  | wildcardPlaceholder
      (hBound : row.port ≠ 0#u16)
      (hNoLocal : to_.local = none) (hNoRowAddr : row.address = none)
      (hZero : (toAddress loc).zero = true)
      (hCheck : ((toAddress loc).isV4 = true ∧ sc = row.checked4) ∨
        ((toAddress loc).isV4 = false ∧ sc = row.checked6)) :
      UdpSendProvenanceClass row to_ loc sc
  | bootstrapAcquiring
      (hBound : row.port ≠ 0#u16)
      (hBoot : row.bootstrap = .Acquiring)
      (hLoc : to_.local = some (.V4 (Array.repeat 4#usize 0#u8)))
      (hLocEq : loc = .V4 (Array.repeat 4#usize 0#u8))
      (hZero : (toAddress loc).zero = true)
      (hSc : sc = .Unspecified) :
      UdpSendProvenanceClass row to_ loc sc
  | boundRowSource
      (hBound : row.port ≠ 0#u16)
      (hNoLocal : to_.local = none) (hRowAddr : row.address = some loc)
      (hCheck : ((toAddress loc).isV4 = true ∧ sc = row.checked4) ∨
        ((toAddress loc).isV4 = false ∧ sc = row.checked6)) :
      UdpSendProvenanceClass row to_ loc sc
  | explicitSource
      (hBound : row.port ≠ 0#u16)
      (hLoc : to_.local = some loc)
      (hNotBootV4Zero : ¬ (row.bootstrap = .Acquiring ∧ (toAddress loc).isV4 = true ∧ (toAddress loc).zero = true))
      (hSc : sc = .Unchecked ∨
        ((toAddress loc).isV4 = true ∧ sc = row.checked4) ∨
        ((toAddress loc).isV4 = false ∧ sc = row.checked6)) :
      UdpSendProvenanceClass row to_ loc sc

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

private theorem source_of_tail_classify {row : Socket U P}
    {loc : fictionet_core.addresses.Address} {sc : SourceCheck} (bd : Bool)
    (hb : (if bd = true then
        match loc with
        | .V4 _ => ok row.checked4
        | .V6 _ => ok row.checked6
      else ok SourceCheck.Unchecked) = ok sc) :
    sc = .Unchecked ∨
      ((toAddress loc).isV4 = true ∧ sc = row.checked4) ∨
      ((toAddress loc).isV4 = false ∧ sc = row.checked6) := by
  cases bd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    exact Or.inl (Library.ok_inj hb).symm
  | true =>
    simp only [↓reduceIte] at hb
    cases loc with
    | V4 _ => exact Or.inr (Or.inl ⟨rfl, (Library.ok_inj hb).symm⟩)
    | V6 _ => exact Or.inr (Or.inr ⟨rfl, (Library.ok_inj hb).symm⟩)

private theorem socket_source_of_classify
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {row : Socket U P} {loc : fictionet_core.addresses.Address} {sc : SourceCheck}
    (hSrc : Socket.source_of
      (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row loc = ok sc) :
    (row.bootstrap = .Acquiring ∧ loc = .V4 (Array.repeat 4#usize 0#u8) ∧ sc = .Unspecified) ∨
    (¬ (row.bootstrap = .Acquiring ∧ (toAddress loc).isV4 = true ∧ (toAddress loc).zero = true) ∧
      (sc = .Unchecked ∨
        ((toAddress loc).isV4 = true ∧ sc = row.checked4) ∨
        ((toAddress loc).isV4 = false ∧ sc = row.checked6))) := by
  unfold Socket.source_of at hSrc
  cases hBoot : row.bootstrap with
  | Off =>
    simp only [hBoot, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hSrc
    obtain ⟨bd, _, hSrc⟩ := Library.bind_ok_inv hSrc
    exact Or.inr ⟨(fun h => by cases h.1), source_of_tail_classify bd hSrc⟩
  | Acquiring =>
    simp only [hBoot, Std.bind_ok, ↓reduceIte] at hSrc
    cases loc with
    | V6 a =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hSrc
      obtain ⟨bd, _, hSrc⟩ := Library.bind_ok_inv hSrc
      exact Or.inr ⟨(fun h => by simp [toAddress, Udp.Host.Address.isV4] at h), source_of_tail_classify bd hSrc⟩
    | V4 a =>
      simp only [lift, Std.bind_ok] at hSrc
      by_cases hz : core.num.U32.from_be_bytes a = 0#u32
      · simp only [hz, ↓reduceIte, Std.bind_ok] at hSrc
        have hEq : SourceCheck.Unspecified = sc := Library.ok_inj hSrc
        have ha : a = Array.repeat 4#usize 0#u8 := by
          have h1 := UdpLayerSim.to_from_u32 a
          rw [hz] at h1
          have h0 : core.num.U32.to_be_bytes 0#u32 = Array.repeat 4#usize 0#u8 := by
            have hv : (core.num.U32.to_be_bytes 0#u32).val = (Array.repeat 4#usize 0#u8).val := by
              show (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8]
              rw [CodecMeaning.u32_to_be_bytes]; decide
            exact Aeneas.Std.Array.ext _ _ hv
          exact h1.symm.trans h0
        exact Or.inl ⟨rfl, congrArg fictionet_core.addresses.Address.V4 ha, hEq.symm⟩
      · simp only [hz, ↓reduceIte, Std.bind_ok, Bool.false_eq_true] at hSrc
        obtain ⟨bd, _, hSrc⟩ := Library.bind_ok_inv hSrc
        refine Or.inr ⟨fun h => ?_, source_of_tail_classify bd hSrc⟩
        have hnz := toAddress_v4_not_zero a hz
        rw [hnz] at h; cases h.2.2

/-- Every successful `ends_of` return comes from a bound row (`row.port ≠ 0`),
nonzero remote port, and classifies cleanly into `UdpSendProvenanceClass`. -/
theorem ends_of_classify
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {sz : Usize} {lim : Usize × Usize}
    {loc rem : fictionet_core.addresses.Address} {sc : SourceCheck}
    (hEnds : sockets.udp_calls.ends_of
      (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row to_ sz lim =
      ok (.Ok (loc, rem, sc))) :
    row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 ∧ rem = to_.remote.address ∧
    UdpSendProvenanceClass row to_ loc sc := by
  rcases lim with ⟨lim4, lim6⟩
  unfold sockets.udp_calls.ends_of at hEnds
  by_cases hP : (row.port = 0#u16) || (to_.remote.port = 0#u16)
  · simp only [hP, ↓reduceIte] at hEnds; cases Library.ok_inj hEnds
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hEnds
    have hBound : row.port ≠ 0#u16 := by intro h; simp [h] at hP
    have hRemP : to_.remote.port ≠ 0#u16 := by intro h; simp [h] at hP
    have hZeroV4 : (toAddress (.V4 (Array.repeat 4#usize 0#u8))).zero = true := by decide
    have hZeroV6 : (toAddress (.V6 (Array.repeat 16#usize 0#u8))).zero = true := by decide
    cases hRem : to_.remote.address with
    | V4 r =>
      simp only [hRem, lift, Std.bind_ok] at hEnds
      split at hEnds; · cases Library.ok_inj hEnds
      change (if sz > lim4 then _ else _) = _ at hEnds
      split at hEnds; · cases Library.ok_inj hEnds
      cases hLoc : to_.local with
      | none =>
        rw [hLoc] at hEnds; dsimp only at hEnds
        cases hRa : row.address with
        | none =>
          rw [hRa] at hEnds; dsimp only at hEnds
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
          exact ⟨hBound, hRemP, rfl,
            .wildcardPlaceholder hBound hLoc hRa hZeroV4 (Or.inl ⟨rfl, rfl⟩)⟩
        | some a =>
          rw [hRa] at hEnds; dsimp only at hEnds
          cases a with
          | V6 _ => cases Library.ok_inj hEnds
          | V4 b =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
            exact ⟨hBound, hRemP, rfl,
              .boundRowSource hBound hLoc hRa (Or.inl ⟨rfl, rfl⟩)⟩
      | some a =>
        rw [hLoc] at hEnds; dsimp only at hEnds
        cases a with
        | V6 _ => cases Library.ok_inj hEnds
        | V4 b =>
          obtain ⟨sc0, hSrc, hRet⟩ := Library.bind_ok_inv hEnds
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hRet))
          rcases socket_source_of_classify hSrc with ⟨hB, hEq, rfl⟩ | ⟨hNot, hSc⟩
          · exact ⟨hBound, hRemP, rfl,
              .bootstrapAcquiring hBound hB (by rw [hLoc, hEq]) hEq (by rw [hEq]; exact hZeroV4) rfl⟩
          · exact ⟨hBound, hRemP, rfl, .explicitSource hBound hLoc hNot hSc⟩
    | V6 r =>
      simp only [hRem, lift, Std.bind_ok, uncurry_apply_pair] at hEnds
      split at hEnds; · cases Library.ok_inj hEnds
      change (if sz > lim6 then _ else _) = _ at hEnds
      split at hEnds; · cases Library.ok_inj hEnds
      cases hLoc : to_.local with
      | none =>
        rw [hLoc] at hEnds; dsimp only at hEnds
        cases hRa : row.address with
        | none =>
          rw [hRa] at hEnds; dsimp only at hEnds
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
          exact ⟨hBound, hRemP, rfl,
            .wildcardPlaceholder hBound hLoc hRa hZeroV6 (Or.inr ⟨rfl, rfl⟩)⟩
        | some a =>
          rw [hRa] at hEnds; dsimp only at hEnds
          cases a with
          | V4 _ => cases Library.ok_inj hEnds
          | V6 b =>
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
            exact ⟨hBound, hRemP, rfl,
              .boundRowSource hBound hLoc hRa (Or.inr ⟨rfl, rfl⟩)⟩
      | some a =>
        rw [hLoc] at hEnds; dsimp only at hEnds
        cases a with
        | V4 _ => cases Library.ok_inj hEnds
        | V6 b =>
          obtain ⟨sc0, hSrc, hRet⟩ := Library.bind_ok_inv hEnds
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hRet))
          rcases socket_source_of_classify hSrc with ⟨_, hEq, _⟩ | ⟨hNot, hSc⟩
          · cases hEq
          · exact ⟨hBound, hRemP, rfl, .explicitSource hBound hLoc hNot hSc⟩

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

private theorem queue_push_false_unchanged
    {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {q q' : Queue M P} {loc rem : fictionet_core.addresses.Address}
    {port : U16} {entry : Entry} {data : Slice U8}
    (hPush : Queue.push refM mutM refP mutP q loc rem port entry data = ok (false, q')) :
    q' = q := by
  unfold Queue.push at hPush
  obtain ⟨⟨o, q1⟩, hRes, hPush⟩ := Library.bind_ok_inv hPush
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hPush)
    unfold Queue.reserve at hRes
    obtain ⟨o2, _, hRes⟩ := Library.bind_ok_inv hRes
    cases o2 with
    | none => exact (Prod.mk.inj (Library.ok_inj hRes)).2.symm
    | some _ =>
      obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
      obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
      obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
      obtain ⟨⟨_, _⟩, _, hRes⟩ := Library.bind_ok_inv hRes
      obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
      obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
      obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
      cases (Prod.mk.inj (Library.ok_inj hRes)).1
  | some _ =>
    obtain ⟨⟨_, _⟩, _, hPush⟩ := Library.bind_ok_inv hPush
    obtain ⟨_, _, hPush⟩ := Library.bind_ok_inv hPush
    obtain ⟨⟨_, _⟩, _, hPush⟩ := Library.bind_ok_inv hPush
    obtain ⟨_, _, hPush⟩ := Library.bind_ok_inv hPush
    cases (Prod.mk.inj (Library.ok_inj hPush)).1

/-- Native `UdpSockets.send_slice` indexed by its exact return value `res`:
- Clears `e'.pending.len = core.num.Usize.MAX` on every post-`row_of` return
  (both success and error).
- On every error (`InvalidHandle`, `Unaddressable`, `TooLarge`, `WouldBlock`),
  proves `UdpRowsExtEq` (preserving `RetainedTableAccepted`, `UdpConfiguredStable`,
  and `RetainedUdpStable`).
- On `Ok ()`, proves `ends_of_classify` provenance, preserves all rows `j ≠ slot`
  verbatim, and extends row `slot`'s TX `Queue.View` with the exact payload
  bytes while keeping every previously queued datagram untouched. -/
theorem udpSockets_send_slice_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpLaws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {res : core.result.Result Unit sockets.udp.UdpSendError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st h data to_ = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen ∧
    (∀ slot, sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot) →
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
        es'[slot]? = some e' ∧ e'.pending.len = core.num.Usize.MAX) ∧
    match res with
    | .Err _ => UdpRowsExtEq (udpMemOf udp) us.udp us'.udp
    | .Ok () =>
      ∃ (slot : Usize) (row : Socket U P) (loc rem : fictionet_core.addresses.Address)
        (sc : SourceCheck) (q : Queue U P) (eSlot : sockets.UdpEntry),
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) ∧
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) ∧
        (udpRowsOf udp).row us'.udp.rows slot = ok (some { row with tx := q }) ∧
        (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
        (∀ j, j ≠ slot → (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
        row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 ∧ rem = to_.remote.address ∧
        UdpSendProvenanceClass row to_ loc sc ∧
        Queue.push
          (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
          (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
          row.tx loc rem to_.remote.port
          (.Outbound row.port sc 0#u8 eSlot.hop_limit eSlot.df_mode) data = ok (true, q) ∧
        (∀ es met pay,
          View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
            (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay →
          ∃ at' met' pay',
            PushTxQueued (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
              (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
              es q loc rem to_.remote.port
              (.Outbound row.port sc 0#u8 eSlot.hop_limit eSlot.df_mode) data pay at' met' pay') := by
  obtain ⟨inv', hCnt, hTB, hCh⟩ :=
    udpSockets_send_slice_preserves_tableInv udpLaws.rows entriesLaw inv hNz hSend
  refine ⟨inv', hCnt, hTB, hCh, ?_⟩
  unfold sockets.udp_calls.UdpSockets.send_slice at hSend
  obtain ⟨r, hRowOf, hSend⟩ := Library.bind_ok_inv hSend
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
    exact ⟨(fun slot hRo => by rw [hRowOf] at hRo; cases Library.ok_inj hRo),
      UdpRowsExtEq.refl (udpMemOf udp) us.udp⟩
  | Ok slot =>
    dsimp only at hSend
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, _, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hSend
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hSend
    obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpLaws.rows.1 us.udp.rows slot
    obtain ⟨limits, limitsAt, hSend⟩ := Library.bind_ok_inv hSend
    rw [hRowMut, Std.bind_ok] at hSend
    let eUpd : sockets.UdpEntry := { eSlot with pending := { eSlot.pending with len := core.num.Usize.MAX } }
    have hSlotLt : slot.val < es.val.length := by
      rw [slice_getElem?_eq_val] at hGetSlot; exact (List.getElem?_eq_some_iff.mp hGetSlot).1
    have hRefNew := hView0 (es.set_opt slot (some eUpd)) (by simp [Slice.length, Slice.set_opt_val_eq])
    have hGetNew : (es.set_opt slot (some eUpd))[slot]? = some eUpd :=
      slice_set_opt_some_getElem?_self es slot eUpd hSlotLt
    have hPendClr : ∀ s0, sockets.udp.UdpSockets.row_of udp us h = ok (.Ok s0) →
        ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (eBack (es.set_opt slot (some eUpd))) =
          ok es' ∧ es'[s0]? = some e' ∧ e'.pending.len = core.num.Usize.MAX := by
      intro s0 hRo; rw [hRowOf] at hRo
      have hS0 : s0 = slot := (core.result.Result.Ok.inj (Library.ok_inj hRo)).symm
      rw [hS0]
      exact ⟨es.set_opt slot (some eUpd), eUpd, hRefNew, hGetNew, rfl⟩
    cases oRow with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
      dsimp only
      rw [udpLaws.rows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact ⟨hPendClr, UdpRowsExtEq.refl (udpMemOf udp) us.udp⟩
    | some row =>
      obtain ⟨r1, hEnds, hSend⟩ := Library.bind_ok_inv hSend
      cases r1 with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
        obtain ⟨r2, hFr, hSend⟩ := Library.bind_ok_inv hSend
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
        obtain ⟨e2, hFrom, hFr⟩ := Library.bind_ok_inv hFr
        unfold core.convert.FromSame at hFrom; obtain rfl := Library.ok_inj hFrom
        obtain rfl := Library.ok_inj hFr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
        exact ⟨hPendClr, UdpRowsExtEq.of_row_write_same udpLaws.rows hRead hRowMut⟩
      | Ok ends =>
        have hEnds := udpSendEnds_taken (udpSendEnds_of (table := us) limitsAt hEnds)
        rcases ends with ⟨loc, rem, sc⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
        obtain ⟨c, _, hSend⟩ := Library.bind_ok_inv hSend
        split at hSend
        rotate_left
        obtain ⟨u, _, hSend⟩ := Library.bind_ok_inv hSend
        split at hSend
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
          exact ⟨hPendClr, UdpRowsExtEq.of_row_write_same udpLaws.rows hRead hRowMut⟩
        all_goals
          obtain ⟨⟨b, q⟩, hPush, hSend⟩ := Library.bind_ok_inv hSend
          simp only [uncurry_apply_pair] at hSend
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hSend
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
            have hQEq := queue_push_false_unchanged hPush
            subst hQEq
            exact ⟨hPendClr, UdpRowsExtEq.of_row_write_same udpLaws.rows hRead hRowMut⟩
          | true =>
            simp only [↓reduceIte] at hSend
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
            obtain ⟨hc, hr⟩ := udpLaws.rows.2.1 us.udp.rows slot row rowBack hRowMut { row with tx := q }
            obtain ⟨hBound, hRemP, hRemEq, hProv⟩ := ends_of_classify hEnds
            refine ⟨hPendClr, slot, row, loc, rem, sc, q, eSlot, hRowOf, hRead,
              by rw [hr slot]; simp, hc, fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte],
              hBound, hRemP, hRemEq, hProv, hPush, fun esQ met pay hV => ?_⟩
            have hLawM := Lawful.of_chain udpLaws.metas
            have hLawP := Lawful.of_chain udpLaws.payload
            obtain ⟨b2, q2, hOut⟩ := push_tx_view _ _ _ _ hLawM hLawP hV loc rem to_.remote.port
              (.Outbound row.port sc 0#u8 eSlot.hop_limit eSlot.df_mode) data
            have hEq := Library.ok_inj (hOut.call.symm.trans hPush)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact hOut.queued rfl

end ActiveUdpRetainedOps

#print axioms UdpRowsExtEq.preserves_sim
#print axioms UdpRowsExtEq.preserves_configuredStable
#print axioms UdpRowsExtEq.preserves_retainedTableAccepted
#print axioms UdpRowsExtEq.preserves_retainedUdpStable
#print axioms ends_of_never_bound_unaddressable
#print axioms ends_of_classify
#print axioms udpSockets_bind_retained_outcome
#print axioms udpSockets_send_slice_retained_outcome

end StackGlue.Poll
