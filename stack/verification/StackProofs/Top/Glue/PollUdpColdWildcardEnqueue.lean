import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseSend

/-! # Cold UDP wildcard public enqueue constructor and refusal staging

Constructs `ColdWildcardAdmissionRel` directly from an actual native public
`sockets.udp_calls.UdpSockets.send_slice` call (`= ok (.Ok (), us')`) on an
unbound-address row (`row.address = none`, `to.local = none`,
`checked4/checked6 = .Unchecked`) starting from `RetainedUdpBundleRel`
(including cold `BuilderColdStart` via `retainedUdpBundleRel_of_new`):
- tracks the newly queued family-zero entry at its exact tail FIFO position
  `(slot, pos)` in phase `.unchecked` (`wcLog = [.enqueueUnchecked occ pos]`);
- preserves every other row `j ≠ slot` (`RetainedRow`), existing bootstrap
  rows/entries, and all returned native fields, and clears `e.pending.len`;
- keeps public facade `send_slice` distinct from lower-layer `Udp.call .Send`
  (which returns `DoesNotFit` on a cold host with zero sizes);
- separates all four public `UdpSockets.send_slice` refusal returns
  (`InvalidHandle`, `Unaddressable`, `TooLarge`, `WouldBlock`) by staging
  boundary while preserving `us'.udp = us.udp` and both `RetainedUdpBundleRel`
  and `ColdWildcardAdmissionRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardEnqueue

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
private abbrev uRowsEnq (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem push_true_data_le_pay
    {M P' : Type}
    {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P' (Slice U8)} {mutP : core.convert.AsMut P' (Slice U8)}
    {q q' : Queue M P'} {es : List Meta} {met : Slice Meta} {pay data : Slice U8}
    {loc rem : addresses.Address} {port : U16} {entry : Entry}
    (v : View refM refP q es met pay)
    (hPush : Queue.push refM mutM refP mutP q loc rem port entry data = ok (true, q')) :
    data.length ≤ pay.length := by
  unfold Queue.push at hPush
  obtain ⟨⟨o, self1⟩, hRes, hRest⟩ := Library.bind_ok_inv hPush
  cases o with
  | none =>
    cases (Prod.mk.inj (Library.ok_inj hRest)).1
  | some at' =>
    unfold Queue.reserve at hRes
    obtain ⟨o', hPlace, hResTail⟩ := Library.bind_ok_inv hRes
    cases o' with
    | none =>
      cases (Prod.mk.inj (Library.ok_inj hResTail)).1
    | some at'' =>
      have hRun := (UdpEffect.queue_place_effect refM mutM refP mutP q (Slice.len data) (some at'')).mp hPlace
      cases hRun with
      | @mk actualMeta actualPayload _ hv hb =>
        obtain ⟨hPay, hMeta⟩ := hv
        have payloadEq := Library.ok_inj (hPay.symm.trans v.hpay)
        have metaEq := Library.ok_inj (hMeta.symm.trans v.hmeta)
        subst actualPayload
        subst actualMeta
        cases hb with
        | empty_fits _ _ hFits =>
          have hL : (Slice.len data).val ≤ (Slice.len pay).val := hFits
          simpa [Slice.len_val] using hL
        | @nonempty m _ _ hNe hIdx hDec =>
          have hAt0 : met.val[q.start.val]? = some m := by
            obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec met q.start v.start)
            have hEq := Library.ok_inj (hIdx.symm.trans hx)
            rw [List.getElem?_eq_getElem v.start]
            exact congrArg some (hEq.trans hxv).symm
          have hPos : 0 < es.length := by
            have := v.len
            have hNz : q.len.val ≠ 0 := fun hz => hNe (UScalar.eq_of_val_eq hz)
            omega
          have hSlot0 := v.slots 0 hPos
          rw [Nat.add_zero, Nat.mod_eq_of_lt v.start, hAt0, Option.some.injEq] at hSlot0
          have hBound : m.offset.val + m.len.val ≤ pay.length := by
            have hMem : run m ∈ es.map run := List.mem_map.mpr ⟨m, hSlot0 ▸ List.getElem_mem hPos, rfl⟩
            exact UdpRing.layout_bounds v.layout (run m) hMem
          cases hDec with
          | tail_ge_fits _ hFits =>
            rw [Slice.len_val, Slice.len_val] at hFits
            omega
          | tail_ge_wrap _ _ _ hWrap =>
            have hW : (Slice.len data).val < m.offset.val := hWrap
            rw [Slice.len_val] at hW; omega
          | tail_lt_fits _ hFits =>
            rw [Slice.len_val] at hFits
            omega

private theorem ends_of_wildcard_extract
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {sz : Usize} {lim : Usize × Usize}
    {loc rem : addresses.Address} {sc : SourceCheck}
    (hEnds : sockets.udp_calls.ends_of refM mutM refP mutP row to_ sz lim = ok (.Ok (loc, rem, sc)))
    (hAddrNone : row.address = none) (hLocNone : to_.local = none) :
    row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 ∧ rem = to_.remote.address ∧
    ((∃ o, rem = .V4 o ∧ core.num.U32.from_be_bytes o ≠ 0#u32 ∧
        loc = coldWildcardZeroAddr .v4 ∧ sc = row.checked4) ∨
     (∃ o, rem = .V6 o ∧ core.num.U128.from_be_bytes o ≠ 0#u128 ∧
        loc = coldWildcardZeroAddr .v6 ∧ sc = row.checked6)) := by
  rcases lim with ⟨lim4, lim6⟩
  unfold sockets.udp_calls.ends_of at hEnds
  by_cases hZero : (decide (row.port = 0#u16) || decide (to_.remote.port = 0#u16)) = true
  · simp only [hZero, ↓reduceIte] at hEnds; cases Library.ok_inj hEnds
  · rw [Bool.not_eq_true] at hZero
    have hPortNz : row.port ≠ 0#u16 := by
      intro h; simp [h] at hZero
    have hDstNz : to_.remote.port ≠ 0#u16 := by
      intro h; simp [h] at hZero
    simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hEnds
    cases hRem : to_.remote.address with
    | V4 r =>
      rw [hRem] at hEnds
      simp only [lift, Std.bind_ok] at hEnds
      by_cases hR0 : core.num.U32.from_be_bytes r = 0#u32
      · simp only [hR0, ↓reduceIte] at hEnds; cases Library.ok_inj hEnds
      · simp only [hR0, ↓reduceIte] at hEnds
        simp only [hLocNone, hAddrNone] at hEnds
        change (if sz > lim4 then ok (core.result.Result.Err sockets.udp.UdpSendError.TooLarge) else
          ok (core.result.Result.Ok (addresses.Address.V4 (Array.repeat 4#usize 0#u8),
            addresses.Address.V4 r, row.checked4))) = ok (core.result.Result.Ok (loc, rem, sc)) at hEnds
        by_cases hBig : sz > lim4
        · rw [ite_eq_left hBig] at hEnds
          cases Library.ok_inj hEnds
        · rw [ite_eq_right hBig] at hEnds
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
          exact ⟨hPortNz, hDstNz, rfl, Or.inl ⟨r, rfl, hR0, rfl, rfl⟩⟩
    | V6 r =>
      rw [hRem] at hEnds
      simp only [lift, Std.bind_ok, uncurry_apply_pair] at hEnds
      by_cases hR0 : (decide (core.num.U128.from_be_bytes r = 0#u128) || decide (lim6 = 0#usize)) = true
      · rw [ite_eq_left hR0] at hEnds; cases Library.ok_inj hEnds
      · rw [ite_eq_right hR0] at hEnds
        have hAddrNz : core.num.U128.from_be_bytes r ≠ 0#u128 := (by simpa using hR0 : _ ∧ _).1
        simp only [hLocNone, hAddrNone] at hEnds
        change (if sz > lim6 then ok (core.result.Result.Err sockets.udp.UdpSendError.TooLarge) else
          ok (core.result.Result.Ok (addresses.Address.V6 (Array.repeat 16#usize 0#u8),
            addresses.Address.V6 r, row.checked6))) = ok (core.result.Result.Ok (loc, rem, sc)) at hEnds
        by_cases hBig : sz > lim6
        · rw [ite_eq_left hBig] at hEnds
          cases Library.ok_inj hEnds
        · rw [ite_eq_right hBig] at hEnds
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
          exact ⟨hPortNz, hDstNz, rfl, Or.inr ⟨r, rfl, hAddrNz, rfl, rfl⟩⟩

/-- Exact constructor for `ColdWildcardAdmissionRel` from an actual native
public `UdpSockets.send_slice` call (`= ok (.Ok (), us')`) on an unbound-address
row (`row.address = none`, `to.local = none`) whose family source check is
`.Unchecked`, starting from a live `RetainedUdpBundleRel` (including cold
`BuilderColdStart` via `retainedUdpBundleRel_of_new`). Preserves every other
row `j ≠ slot`, bootstrap rows/entries, and all returned native fields, clears
`e.pending.len`, and pairs with the separate cold lower-layer `Udp.call .Send`
refusal (`DoesNotFit`) whenever `size4_max = 0 ∧ size6_max = 0`. -/
theorem coldWildcardAdmission_of_send_slice
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (rel : RetainedUdpBundleRel (udpMemOf udp) c₀ facts₀ n us.udp l h)
    (hRowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
    (hSlotLt : slot.val < n.val)
    (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
    (hAddrNone : row.address = none)
    (hLocNone : to_.local = none)
    (hUnchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ (occ : ColdWildcardOccurrence) (pos : Nat),
      occ.slot = slot ∧ occ.srcPort = row.port ∧ occ.dstPort = to_.remote.port ∧
      occ.remote = to_.remote.address ∧ occ.payload = data.val ∧
      ColdWildcardAdmissionRel (udpMemOf udp) c₀ facts₀ n us'.udp l h occ pos .unchecked
        [.enqueueUnchecked occ pos] ∧
      (∀ j, j ≠ slot → (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
      (∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) ∧
      us'.set = us.set ∧ us'.count = us.count ∧
      us'.queue_entries = us.queue_entries ∧ us'.queue_bytes = us.queue_bytes ∧
      us'.payload4_max = us.payload4_max ∧ us'.payload6_max = us.payload6_max ∧
      us'.udp.turn = us.udp.turn ∧ us'.udp.chosen = us.udp.chosen ∧
      us'.udp.source4 = us.udp.source4 ∧ us'.udp.source6 = us.udp.source6 ∧
      us'.udp.addresses = us.udp.addresses ∧
      us'.udp.size4_max = us.udp.size4_max ∧ us'.udp.size6_max = us.udp.size6_max ∧
      us'.udp.send_error = us.udp.send_error ∧ us'.udp.send_error_at = us.udp.send_error_at ∧
      us'.udp.ephemeral_key = us.udp.ephemeral_key ∧ us'.udp.ephemeral_binds = us.udp.ephemeral_binds ∧
      us'.udp.deferred_at = us.udp.deferred_at ∧ us'.udp.bootstrap = us.udp.bootstrap ∧
      us'.udp.too_big = us.udp.too_big ∧
      (us.udp.size4_max = 0#usize → us.udp.size6_max = 0#usize →
        ∀ (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
          (sendOut : Slice U8), req.options.val = [] →
        Udp.call (udpMemOf udp) us.udp now (.Send req) sendOut =
          ok (some (.Sent (.Refused .DoesNotFit)), us.udp, sendOut)) := by
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  have hRow0 := b0.fifo slot row hSlotLt hRow
  obtain ⟨es0, met0, pay0, hTx0⟩ := hRow0.tx
  -- Unfold `UdpSockets.send_slice` to exact `ends_of`, `Queue.push`, and writebacks.
  unfold sockets.udp_calls.UdpSockets.send_slice at hSend
  rw [hRowOf, Std.bind_ok] at hSend
  dsimp only at hSend
  obtain ⟨esE, eBack, hRefE, hMutE, hEBack⟩ := entriesLaw us.entries
  rw [hMutE, Std.bind_ok] at hSend
  simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair] at hSend
  cases hGetE : esE[slot]? with
  | none => rw [hGetE] at hSend; cases (Prod.mk.inj (Library.ok_inj hSend)).1
  | some eSlot =>
    rw [hGetE] at hSend; dsimp only at hSend
    obtain ⟨oRow, rowBack, hReadR, hRowMut⟩ := storage.rows.1 us.udp.rows slot
    obtain rfl := Library.ok_inj (hReadR.symm.trans hRow)
    obtain ⟨limits, limitsAt, hSend⟩ := Library.bind_ok_inv hSend
    simp only [hRowMut, Std.bind_ok, uncurry_apply_pair] at hSend
    obtain ⟨r1, hEnds, hSend⟩ := Library.bind_ok_inv hSend
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
      obtain ⟨rErr, hFr, hSend⟩ := Library.bind_ok_inv hSend
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
      obtain ⟨_, _, hFr⟩ := Library.bind_ok_inv hFr
      obtain rfl := Library.ok_inj hFr
      cases (Prod.mk.inj (Library.ok_inj hSend)).1
    | Ok ends =>
      have hEnds := udpSendEnds_taken (udpSendEnds_of (table := us) limitsAt hEnds)
      rcases ends with ⟨loc, rem, sc⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
      obtain ⟨c, _, hSend⟩ := Library.bind_ok_inv hSend
      split at hSend
      rotate_left
      obtain ⟨u, _, hSend⟩ := Library.bind_ok_inv hSend
      split at hSend
      · cases (Prod.mk.inj (Library.ok_inj hSend)).1
      all_goals
        obtain ⟨⟨bPush, qTx'⟩, hPushCall, hSend⟩ := Library.bind_ok_inv hSend
        simp only [uncurry_apply_pair] at hSend
        cases bPush with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hSend
          cases (Prod.mk.inj (Library.ok_inj hSend)).1
        | true =>
          simp only [↓reduceIte] at hSend
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
          obtain ⟨hPortNz, hDstNz, hRemEq, hFamCase⟩ :=
            ends_of_wildcard_extract hEnds hAddrNone hLocNone
          have hFamInfo : ∃ (fam : ColdWildcardFamily),
              coldWildcardFamilyMatches fam rem ∧ loc = coldWildcardZeroAddr fam ∧ sc = .Unchecked := by
            rcases hFamCase with ⟨o, hR, hNz, hL, hSc⟩ | ⟨o, hR, hNz, hL, hSc⟩
            · exact ⟨.v4, ⟨o, hR, hNz⟩, hL, hSc.trans (hUnchecked.1 o (hRemEq ▸ hR))⟩
            · exact ⟨.v6, ⟨o, hR, hNz⟩, hL, hSc.trans (hUnchecked.2 o (hRemEq ▸ hR))⟩
          obtain ⟨fam, hFamMatch, rfl, rfl⟩ := hFamInfo
          have hDataLe : data.length ≤ pay0.length := push_true_data_le_pay hTx0.view hPushCall
          obtain ⟨b2, q2, hPushOut⟩ := UdpQueue.push_tx_view
            (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
            (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
            (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
            (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
            (UdpLayerRfc.Lawful.of_chain storage.metas)
            (UdpLayerRfc.Lawful.of_chain storage.payload)
            hTx0.view (coldWildcardZeroAddr fam) rem to_.remote.port
            (.Outbound row.port .Unchecked 0#u8 eSlot.hop_limit eSlot.df_mode) data
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hPushOut.call.symm.trans hPushCall))
          obtain ⟨at', met', pay', hQueued⟩ := hPushOut.queued rfl
          let mNew : Meta := UdpBuild.queueMeta (coldWildcardZeroAddr fam) rem to_.remote.port
            at' (Slice.len data) (.Outbound row.port .Unchecked 0#u8 eSlot.hop_limit eSlot.df_mode)
          let occ : ColdWildcardOccurrence :=
            { slot := slot, family := fam, srcPort := row.port, dstPort := to_.remote.port,
              remote := rem, hop := eSlot.hop_limit, df := eSlot.df_mode, payload := data.val,
              remoteOk := hFamMatch, srcPortNz := hPortNz, dstPortNz := hDstNz }
          let row' : Socket U P := { row with tx := q2 }
          let rows' := rowBack (some row')
          have hRowsW := storage.rows.2.1 us.udp.rows slot row rowBack hRowMut row'
          have hRowAt : (udpRowsOf udp).row rows' slot = ok (some row') := by
            simpa using hRowsW.2 slot
          have hRowOther : ∀ j, j ≠ slot → (udpRowsOf udp).row rows' j = (udpRowsOf udp).row us.udp.rows j :=
            fun j hj => by simpa [hj] using hRowsW.2 j
          have hSlotCount : Udp.Host.udpSlotCount (uRowsEnq (udpMemOf udp)) rows' =
              Udp.Host.udpSlotCount (uRowsEnq (udpMemOf udp)) us.udp.rows :=
            udpSlotCount_replace (uRowsEnq (udpMemOf udp)) b0.count (hRowsW.1.trans b0.count) (fun j _ => by
              by_cases hj : j = slot
              · subst hj; exact ⟨fun _ => ⟨row, hRow⟩, fun _ => ⟨row', hRowAt⟩⟩
              · simp only [hRowOther j hj])
          have hRowLookup : ∀ i sk, (uRowsEnq (udpMemOf udp)).row rows' i = ok (some sk) →
              (i = slot ∧ sk = row') ∨ (i ≠ slot ∧ (uRowsEnq (udpMemOf udp)).row us.udp.rows i = ok (some sk)) := by
            intro i sk hRi
            by_cases hi : i = slot
            · subst hi; exact Or.inl ⟨rfl, (Option.some.inj (Library.ok_inj (hRi.symm.trans hRowAt)))⟩
            · rw [hRowOther i hi] at hRi; exact Or.inr ⟨hi, hRi⟩
          have hRowNone : ∀ i, (uRowsEnq (udpMemOf udp)).row rows' i = ok none →
              i ≠ slot ∧ (uRowsEnq (udpMemOf udp)).row us.udp.rows i = ok none := by
            intro i hRi
            by_cases hi : i = slot
            · subst hi; rw [hRowAt] at hRi; cases Library.ok_inj hRi
            · rw [hRowOther i hi] at hRi; exact ⟨hi, hRi⟩
          have hPortsSame : ∀ p, p ∈ q0.res.udp.host.ports ↔
              ∃ i s', BoundAt (udpMemOf udp) rows' n i s' ∧ p = portOfSock s' := by
            intro p; rw [b0.ports p]; constructor
            · rintro ⟨i, s', hb, rfl⟩
              by_cases hi : i = slot
              · subst i
                have hSocket := Option.some.inj (Library.ok_inj (hb.row.symm.trans hRow))
                subst s'
                exact ⟨slot, row', ⟨hb.lt, hRowAt, hb.bound⟩, rfl⟩
              · exact ⟨i, s', ⟨hb.lt, by rw [hRowOther i hi]; exact hb.row, hb.bound⟩, rfl⟩
            · rintro ⟨i, s', hb, rfl⟩
              rcases hRowLookup i s' hb.row with ⟨hI, hS⟩ | ⟨_, hOrig⟩
              · subst i; subst s'; exact ⟨slot, row, ⟨hb.lt, hRow, hb.bound⟩, rfl⟩
              · exact ⟨i, s', ⟨hb.lt, hOrig, hb.bound⟩, rfl⟩
          have hBoot' : BootOk (udpMemOf udp) (cfgWithLive c₀ q0.live) rows' q0.res.udp.host.bootstrap n := by
            refine ⟨b0.boot.mode, fun p => ?_, fun i sk hi hRi hAcq => ?_⟩
            · rw [b0.boot.ports p]; constructor
              · rintro ⟨i, s', hb, rfl⟩
                by_cases hi : i = slot
                · subst i
                  have hSocket := Option.some.inj (Library.ok_inj (hb.row.symm.trans hRow))
                  subst s'
                  exact ⟨slot, row', ⟨hb.lt, hRowAt, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
                · exact ⟨i, s', ⟨hb.lt, by rw [hRowOther i hi]; exact hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
              · rintro ⟨i, s', hb, rfl⟩
                rcases hRowLookup i s' hb.row with ⟨hI, hS⟩ | ⟨_, hOrig⟩
                · subst i; subst s'; exact ⟨slot, row, ⟨hb.lt, hRow, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
                · exact ⟨i, s', ⟨hb.lt, hOrig, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
            · rcases hRowLookup i sk hRi with ⟨hI, hS⟩ | ⟨_, hOrig⟩
              · subst i; subst sk
                have native := b0.boot.acquiring slot row hi hRow hAcq
                exact ⟨native.port_ne, native.address, native.remote⟩
              · exact b0.boot.acquiring i sk hi hOrig hAcq
          have hSends' : List.Forall₂ (RetainedSendOf (cfgWithLive c₀ q0.live)
              q0.res.udp.host.ports q0.res.udp.host.bootstrap pay'.val) (es0 ++ []) (pendingAtRow slot tagged0) := by
            rw [List.append_nil, List.forall₂_iff_get]
            refine ⟨List.Forall₂.length_eq hTx0.sends, fun k hk1 hk2 => ?_⟩
            have hk := (List.forall₂_iff_get.mp hTx0.sends).2 k hk1 hk2
            have hKeep := hQueued.keeps es0[k] (List.getElem_mem hk1)
            have sameData : octs (octetsOf pay'.val es0[k]) = ((pendingAtRow slot tagged0).get ⟨k, hk2⟩).request.data := by
              rw [hKeep]
              exact hk.data
            exact { hk with data := sameData }
          have hEntryMatch : ColdWildcardEntryMatch occ .Unchecked pay'.val mNew :=
            ⟨rfl, rfl, rfl, rfl, hQueued.reads, by simp [mNew, occ]⟩
          have hTxWc : ColdWildcardTxQueue (udpMemOf udp) (cfgWithLive c₀ q0.live)
              q0.res.udp.host.ports q0.res.udp.host.bootstrap occ es0.length .Unchecked
              row'.tx (pendingAtRow slot tagged0) es0 mNew [] met' pay' :=
            ⟨by simpa [List.append_nil] using hQueued.view, by rw [hQueued.pay_len]; exact hTx0.cap,
              rfl, hSends', hEntryMatch⟩
          have hHeadAt : ∀ sk, (uRowsEnq (udpMemOf udp)).row rows' slot = ok (some sk) →
              if es0.length = 0 then sk.wait_v6 = .None
              else ∃ packet, (pendingAtRow slot tagged0).head? = some packet ∧
                HeadResolution sk.wait_v6 packet.resolution := by
            intro sk hRsk
            obtain rfl := Option.some.inj (Library.ok_inj (hRsk.symm.trans hRowAt))
            by_cases hLen0 : es0.length = 0
            · rw [ite_eq_left hLen0]
              have hTxLen0 : row.tx.len = 0#usize := UScalar.eq_of_val_eq (by rw [hTx0.view.len, hLen0]; rfl)
              exact b0.emptyReady slot row hSlotLt hRow hTxLen0
            · rw [ite_eq_right hLen0]
              have hTxNe0 : row.tx.len ≠ 0#usize := fun hz => hLen0 (by have := hTx0.view.len; rw [hz] at this; exact this.symm)
              exact b0.heads slot row hSlotLt hRow hTxNe0
          have hEmptyReady' : ∀ i sk, i.val < n.val → (uRowsEnq (udpMemOf udp)).row rows' i = ok (some sk) →
              sk.tx.len = 0#usize → sk.wait_v6 = .None := by
            intro i sk hi hRi hLen0
            rcases hRowLookup i sk hRi with ⟨rfl, rfl⟩ | ⟨_, hOrig⟩
            · have hL : row'.tx.len.val = (es0 ++ [mNew]).length := hQueued.view.len
              rw [hLen0] at hL; simp at hL
            · exact b0.emptyReady i sk hi hOrig hLen0
          have hBody' : ColdWildcardBody (udpMemOf udp) (cfgWithLive c₀ q0.live)
              { us.udp with rows := rows' } q0.res (ups (projectUdpHistory h)) n tagged0
              occ es0.length .unchecked :=
            { slotLt := hSlotLt, config := b0.config, bootstrapMode := b0.bootstrapMode,
              ephemeral := b0.ephemeral, count := hRowsW.1.trans b0.count,
              slots := hSlotCount.trans b0.slots, ports := hPortsSame, nodup := b0.nodup,
              apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
                rcases hRowLookup i si hRi with ⟨hI, hSi⟩ | ⟨_, hOi⟩ <;>
                rcases hRowLookup j sj hRj with ⟨hJ, hSj⟩ | ⟨_, hOj⟩
                · exact (hNe (hI.trans hJ.symm)).elim
                · subst i; subst si; exact b0.apart slot j row sj hi hj hRow hOj hPi hPj hNe
                · subst j; subst sj; exact b0.apart i slot si row hi hj hOi hRow hPi hPj hNe
                · exact b0.apart i j si sj hi hj hOi hOj hPi hPj hNe,
              heldPorts := b0.heldPorts, errs := b0.errs, sentBound := b0.sentBound,
              perm := b0.perm, far := b0.far, boot := hBoot', agrees := b0.agrees,
              queueMap := b0.queueMap,
              headsOther := fun i sk hi hNe hRi hTxNe => by
                rw [hRowOther i hNe] at hRi; exact b0.heads i sk hi hRi hTxNe,
              headAtSlot := hHeadAt,
              emptyRow := fun i hi hRi => by
                obtain ⟨hNe, hOrig⟩ := hRowNone i hRi
                exact ⟨hNe, b0.emptyRow i hi hOrig⟩,
              fifoOther := fun i sk hi hNe hRi => by
                rw [hRowOther i hNe] at hRi; exact b0.fifo i sk hi hRi,
              fifoAtSlot := ⟨row', hRowAt, ⟨hRow0.handle, RxQueue.socket hRow0.rx rfl rfl rfl rfl, ⟨es0, mNew, [], met', pay', hTxWc⟩⟩⟩,
              tailsReady := fun i packet hMem => by
                by_cases hc : i = slot ∧ es0.length = 0 ∧ ColdWildcardPhase.unchecked.queuedCheck.isSome
                · rw [ite_eq_left hc] at hMem
                  obtain ⟨rfl, hE0, _⟩ := hc
                  have hP0 : pendingAtRow i tagged0 = [] := by
                    have hLen := List.Forall₂.length_eq hTx0.sends
                    rw [hE0] at hLen
                    exact List.eq_nil_of_length_eq_zero hLen.symm
                  rw [hP0] at hMem; cases hMem
                · rw [ite_eq_right hc] at hMem
                  exact b0.tailsReady i packet hMem,
              tagPresent := fun e he => by
                obtain ⟨hi, sk, hSk⟩ := b0.tagPresent e he
                by_cases hEq : e.1 = slot
                · subst hEq; exact ⟨hi, row', hRowAt⟩
                · exact ⟨hi, sk, by rw [hRowOther e.1 hEq]; exact hSk⟩,
              emptyReady := hEmptyReady' }
          have hPendClr : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref
              (eBack (esE.set_opt slot (some { eSlot with pending := { eSlot.pending with len := core.num.Usize.MAX } }))) =
              ok es' →
              ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX := by
            intro es' hRef' e' hAt'
            have hEs'Eq := Library.ok_inj (hRef'.symm.trans (hEBack _ (by
              simp [Slice.length, Slice.set_opt_val_eq, list_set_opt_some])))
            rw [hEs'Eq, Slice.set_opt_val_eq, list_set_opt_some] at hAt'
            have hLtE : slot.val < esE.val.length := by
              rw [slice_getElem?_eq_val] at hGetE
              exact List.getElem?_eq_some_iff.mp hGetE |>.1
            rw [List.getElem?_set_self hLtE, Option.some.injEq] at hAt'
            rw [← hAt']
          refine ⟨occ, es0.length, rfl, rfl, rfl, hRemEq, rfl,
            ⟨q0, tagged0, ⟨st0.run, st0.kept, st0.notUnfit, hBody', st0.slotSound⟩⟩,
            hRowOther, hPendClr,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          intro hS4 hS6 now req sendOut hOpts
          exact builder_pre_poll_udp_call_send_always_does_not_fit now req sendOut hOpts hS4 hS6


end ColdWildcardEnqueue

#print axioms coldWildcardAdmission_of_send_slice

end StackGlue.Poll
