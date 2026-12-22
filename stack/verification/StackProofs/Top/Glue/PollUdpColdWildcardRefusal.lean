import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseSend
import StackProofs.Top.Glue.UdpStackHolds

/-! # Cold UDP wildcard public `send_slice` refusal staging and invariance

Separates all four public `sockets.udp_calls.UdpSockets.send_slice` refusal
returns (`InvalidHandle`, `Unaddressable`, `TooLarge`, `WouldBlock`) by staging
boundary (`PublicSendSliceRefusalStage`), proving that every refused call
preserves every row and non-row field of `us.udp`, preserves all socket
metadata fields, and preserves both `RetainedUdpBundleRel` and
`ColdWildcardAdmissionRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardRefusal

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
private abbrev uRowsRef (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Staging-boundary classification of a refused public `UdpSockets.send_slice`
call (`Err err`): separates `InvalidHandle` (before/after `row_of`),
`Unaddressable` (address/port check in `ends_of`; `Unaddressable` also when the
source is named and the stack does not hold it now), `TooLarge` (public
`payload{4,6}_max` check in `ends_of`, distinct from lower `Udp.pull`'s
`DoesNotFit`), and `WouldBlock` (full TX queue in `Queue.push`). -/
inductive PublicSendSliceRefusalStage (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us us' : UdpSocks) {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (h : sockets.UdpHandle)
    (data : Slice U8) (to_ : sockets.udp.UdpTo) : sockets.udp.UdpSendError → Prop where
  | invalidHandleBeforeSlot
      (hRowErr : ∃ e, sockets.udp.UdpSockets.row_of udp us h = ok (.Err e))
      (hUnchanged : us' = us) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .InvalidHandle
  | invalidHandleMissingEntry {slot : Usize}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hNoEntry : ∀ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es →
        es.val[slot.val]? = none)
      (hEntriesSame : ∀ es es',
        udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es →
        udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        es' = es) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .InvalidHandle
  | invalidHandleMissingRow {slot : Usize}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hNoRow : (udpRowsOf udp).row us.udp.rows slot = ok none)
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .InvalidHandle
  | unaddressable {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (hEntry : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        es.val[slot.val]? = some entry)
      (hEndsErr : udpSendEnds udp us st entry.df_mode row to_ data.len = ok (.Err .Unaddressable))
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .Unaddressable
  | unheld {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {loc rem : addresses.Address} {sc : SourceCheck}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (hEntry : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        es.val[slot.val]? = some entry)
      (hEndsOk : udpSendEnds udp us st entry.df_mode row to_ data.len = ok (.Ok (loc, rem, sc)))
      (hNamed : sc ≠ .Unspecified) (hNonzero : (toAddress loc).zero = false)
      (hNotHeld : Stack.holds_source st loc = ok false)
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .Unaddressable
  | tooLarge {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (hEntry : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        es.val[slot.val]? = some entry)
      (hEndsErr : udpSendEnds udp us st entry.df_mode row to_ data.len = ok (.Err .TooLarge))
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .TooLarge
  | wouldBlock {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {loc rem : addresses.Address} {sc : SourceCheck}
      (hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
      (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (hEntry : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        es.val[slot.val]? = some entry)
      (hEndsOk : udpSendEnds udp us st entry.df_mode row to_ data.len = ok (.Ok (loc, rem, sc)))
      (hPendingCleared : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' →
        ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX) :
      PublicSendSliceRefusalStage udp us us' st h data to_ .WouldBlock


/-- Every refused public `UdpSockets.send_slice` (`Err err`) leaves every row
and non-row field of `us.udp` identically preserved, preserves all socket
metadata fields, classifies the exact staging boundary (`InvalidHandle`,
`Unaddressable`, `TooLarge`, `WouldBlock`), and preserves both
`RetainedUdpBundleRel` and `ColdWildcardAdmissionRel`. -/
theorem coldWildcardAdmission_send_slice_refused
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {err : sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Err err, us')) :
    (∀ j, (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
    (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
    us'.udp = { us.udp with rows := us'.udp.rows } ∧
    us'.set = us.set ∧ us'.count = us.count ∧
    us'.queue_entries = us.queue_entries ∧ us'.queue_bytes = us.queue_bytes ∧
    us'.payload4_max = us.payload4_max ∧ us'.payload6_max = us.payload6_max ∧
    PublicSendSliceRefusalStage udp us us' st handle data to_ err := by
  unfold sockets.udp_calls.UdpSockets.send_slice at hSend
  obtain ⟨r, hRowOf, hSend⟩ := Library.bind_ok_inv hSend
  cases r with
  | Err e =>
    obtain ⟨hErr, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
    obtain rfl := core.result.Result.Err.inj hErr
    exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      .invalidHandleBeforeSlot ⟨e, hRowOf⟩ rfl⟩
  | Ok slot =>
    dsimp only at hSend
    obtain ⟨esE, eBack, hRefE, hMutE, hEBack⟩ := entriesLaw us.entries
    rw [hMutE, Std.bind_ok] at hSend
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair] at hSend
    cases hGetE : esE[slot]? with
    | none =>
      rw [hGetE] at hSend
      obtain ⟨hErr, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
      obtain rfl := core.result.Result.Err.inj hErr
      have hSetNone : esE.set_opt slot none = esE := by
        apply Slice.ext
        rw [Slice.set_opt_val_eq]
        generalize esE.val = entries
        generalize slot.val = index
        induction entries generalizing index with
        | nil => simp
        | cons first rest ih => cases index <;> simp_all
      refine ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        .invalidHandleMissingEntry hRowOf ?_ ?_⟩
      · intro es hEs
        obtain rfl := Library.ok_inj (hEs.symm.trans hRefE)
        simpa [slice_getElem?_eq_val] using hGetE
      · intro es es' hEs hEs'
        obtain rfl := Library.ok_inj (hEs.symm.trans hRefE)
        rw [hSetNone] at hEs'
        exact Library.ok_inj (hEs'.symm.trans (hEBack es rfl))
    | some eSlot =>
      have hEntryAt : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
          es.val[slot.val]? = some eSlot := ⟨esE, hRefE, by simpa [slice_getElem?_eq_val] using hGetE⟩
      rw [hGetE] at hSend; dsimp only at hSend
      have hLtE : slot.val < esE.val.length := by
        rw [slice_getElem?_eq_val] at hGetE
        exact (List.getElem?_eq_some_iff.mp hGetE).1
      have hPendClr : ∀ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref
          (eBack (esE.set_opt slot (some { eSlot with pending := { eSlot.pending with len := core.num.Usize.MAX } }))) =
          ok es' →
          ∀ e', es'.val[slot.val]? = some e' → e'.pending.len = core.num.Usize.MAX := by
        intro es' hRef' e' hAt'
        have hEs'Eq := Library.ok_inj (hRef'.symm.trans (hEBack _ (by
          simp [Slice.length, Slice.set_opt_val_eq, list_set_opt_some])))
        rw [hEs'Eq, Slice.set_opt_val_eq, list_set_opt_some,
          List.getElem?_set_self hLtE, Option.some.injEq] at hAt'
        rw [← hAt']
      obtain ⟨oRow, rowBack, hReadR, hRowMut⟩ := storage.rows.1 us.udp.rows slot
      obtain ⟨limits, limitsAt, hSend⟩ := Library.bind_ok_inv hSend
      simp only [hRowMut, Std.bind_ok, uncurry_apply_pair] at hSend
      cases oRow with
      | none =>
        obtain ⟨hErr, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
        obtain rfl := core.result.Result.Err.inj hErr
        have hRowsEq : rowBack none = us.udp.rows := storage.rows.2.2.2 us.udp.rows slot rowBack hRowMut
        refine ⟨fun _ => by rw [hRowsEq], by rw [hRowsEq], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          .invalidHandleMissingRow hRowOf hReadR hPendClr⟩
      | some row =>
        obtain ⟨r1, hEnds, hSend⟩ := Library.bind_ok_inv hSend
        cases r1 with
        | Err eEnds =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
          obtain ⟨rErr, hFr, hSend⟩ := Library.bind_ok_inv hSend
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
          obtain ⟨converted, hFrom, hFr⟩ := Library.bind_ok_inv hFr
          unfold core.convert.FromSame at hFrom
          have errorPreserved := Library.ok_inj hFrom
          subst converted
          obtain rfl := Library.ok_inj hFr
          obtain ⟨hErr, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
          have actualError := core.result.Result.Err.inj hErr
          subst err
          have hW := storage.rows.2.1 us.udp.rows slot row rowBack hRowMut row
          have hAllRows : ∀ j, (udpRowsOf udp).row (rowBack (some row)) j = (udpRowsOf udp).row us.udp.rows j := by
            intro j
            have hj := hW.2 j
            split_ifs at hj with heq
            · subst heq; exact hj.trans hReadR.symm
            · exact hj
          have hNotInv : eEnds = .Unaddressable ∨ eEnds = .TooLarge := by
            unfold sockets.udp_calls.ends_of at hEnds
            by_cases h0 : ((row.port = 0#u16) || (to_.remote.port = 0#u16)) = true
            · simp only [h0, ↓reduceIte] at hEnds
              exact Or.inl (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hEnds
              cases hR : to_.remote.address with
              | V4 r =>
                rw [hR] at hEnds; simp only [lift, Std.bind_ok] at hEnds
                by_cases hR0 : core.num.U32.from_be_bytes r = 0#u32
                · simp only [hR0, ↓reduceIte] at hEnds
                  exact Or.inl (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
                · simp only [hR0, ↓reduceIte] at hEnds
                  change (if data.len > limits.1 then
                    ok (core.result.Result.Err sockets.udp.UdpSendError.TooLarge)
                    else _) = _ at hEnds
                  by_cases hBig : data.len > limits.1
                  · rw [ite_eq_left hBig] at hEnds
                    exact Or.inr (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
                  · rw [ite_eq_right hBig] at hEnds
                    cases hLoc : to_.local with
                    | none =>
                      rw [hLoc] at hEnds
                      cases hA : row.address with
                      | none => rw [hA] at hEnds; cases Library.ok_inj hEnds
                      | some a =>
                        rw [hA] at hEnds
                        cases a with
                        | V4 _ => cases Library.ok_inj hEnds
                        | V6 _ => exact Or.inl (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
                    | some a =>
                      rw [hLoc] at hEnds
                      cases a with
                      | V4 _ =>
                        obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                        cases Library.ok_inj hEnds
                      | V6 _ => exact Or.inl (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
              | V6 r =>
                rw [hR] at hEnds; simp only [lift, Std.bind_ok] at hEnds
                by_cases hR0 : core.num.U128.from_be_bytes r = 0#u128
                · simp only [hR0, ↓reduceIte] at hEnds
                  exact Or.inl (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
                · simp only [hR0, ↓reduceIte] at hEnds
                  change (if data.len > limits.2 then
                    ok (core.result.Result.Err sockets.udp.UdpSendError.TooLarge)
                    else _) = _ at hEnds
                  by_cases hBig : data.len > limits.2
                  · rw [ite_eq_left hBig] at hEnds
                    exact Or.inr (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
                  · rw [ite_eq_right hBig] at hEnds
                    cases hLoc : to_.local with
                    | none =>
                      rw [hLoc] at hEnds
                      cases hA : row.address with
                      | none => rw [hA] at hEnds; cases Library.ok_inj hEnds
                      | some a =>
                        rw [hA] at hEnds
                        cases a with
                        | V4 _ => exact Or.inl (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
                        | V6 _ => cases Library.ok_inj hEnds
                    | some a =>
                      rw [hLoc] at hEnds
                      cases a with
                      | V4 _ => exact Or.inl (core.result.Result.Err.inj (Library.ok_inj hEnds)).symm
                      | V6 _ =>
                        obtain ⟨_, _, hEnds⟩ := Library.bind_ok_inv hEnds
                        cases Library.ok_inj hEnds
          rcases hNotInv with rfl | rfl
          · exact ⟨hAllRows, hW.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              .unaddressable hRowOf hReadR hEntryAt (udpSendEnds_of (table := us) limitsAt hEnds) hPendClr⟩
          · exact ⟨hAllRows, hW.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              .tooLarge hRowOf hReadR hEntryAt (udpSendEnds_of (table := us) limitsAt hEnds) hPendClr⟩
        | Ok ends =>
          have hEnds := udpSendEnds_of (table := us) limitsAt hEnds
          rcases ends with ⟨loc, rem, sc⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
          obtain ⟨c, sourceTest, hSend⟩ := Library.bind_ok_inv hSend
          split at hSend
          rotate_left
          rename_i notPass
          obtain ⟨u, unheldRun, hSend⟩ := Library.bind_ok_inv hSend
          split at hSend
          · rename_i refused
            subst refused
            obtain ⟨nonzero, notHeld⟩ := holds_source_of_unheld unheldRun
            have named : sc ≠ .Unspecified := by
              rintro rfl
              exact notPass (Library.ok_inj sourceTest).symm
            obtain ⟨hErr, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
            obtain rfl := core.result.Result.Err.inj hErr
            have hW := storage.rows.2.1 us.udp.rows slot row rowBack hRowMut row
            have hAllRows : ∀ j, (udpRowsOf udp).row (rowBack (some row)) j = (udpRowsOf udp).row us.udp.rows j := by
              intro j
              have hj := hW.2 j
              split_ifs at hj with heq
              · subst heq; exact hj.trans hReadR.symm
              · exact hj
            exact ⟨hAllRows, hW.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              .unheld hRowOf hReadR hEntryAt hEnds named nonzero notHeld hPendClr⟩
          all_goals
            obtain ⟨⟨bPush, qTx'⟩, hPushCall, hSend⟩ := Library.bind_ok_inv hSend
            simp only [uncurry_apply_pair] at hSend
            cases bPush with
            | true =>
              simp only [↓reduceIte] at hSend
              cases (Prod.mk.inj (Library.ok_inj hSend)).1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hSend
              obtain ⟨hErr, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
              obtain rfl := core.result.Result.Err.inj hErr
              have hQEq : qTx' = row.tx := by
                unfold Queue.push at hPushCall
                obtain ⟨⟨o, self1⟩, hRes, hTail⟩ := Library.bind_ok_inv hPushCall
                cases o with
                | none =>
                  obtain ⟨_, hEqQ⟩ := Prod.mk.inj (Library.ok_inj hTail)
                  unfold Queue.reserve at hRes
                  obtain ⟨o', _, hResTail⟩ := Library.bind_ok_inv hRes
                  cases o' with
                  | none =>
                    obtain ⟨_, hSelfEq⟩ := Prod.mk.inj (Library.ok_inj hResTail)
                    exact hEqQ.symm.trans hSelfEq.symm
                  | some _ =>
                    obtain ⟨_, _, hResTail⟩ := Library.bind_ok_inv hResTail
                    obtain ⟨_, _, hResTail⟩ := Library.bind_ok_inv hResTail
                    obtain ⟨_, _, hResTail⟩ := Library.bind_ok_inv hResTail
                    obtain ⟨_, _, hResTail⟩ := Library.bind_ok_inv hResTail
                    obtain ⟨_, _, hResTail⟩ := Library.bind_ok_inv hResTail
                    obtain ⟨_, _, hResTail⟩ := Library.bind_ok_inv hResTail
                    obtain ⟨_, _, hResTail⟩ := Library.bind_ok_inv hResTail
                    cases (Prod.mk.inj (Library.ok_inj hResTail)).1
                | some _ =>
                  obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
                  obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
                  obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
                  obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
                  cases (Prod.mk.inj (Library.ok_inj hTail)).1
              have hRowSame : ({ row with tx := qTx' } : Socket U P) = row := by rw [hQEq]
              rw [hRowSame]
              have hW := storage.rows.2.1 us.udp.rows slot row rowBack hRowMut row
              have hAllRows : ∀ j, (udpRowsOf udp).row (rowBack (some row)) j = (udpRowsOf udp).row us.udp.rows j := by
                intro j
                have hj := hW.2 j
                split_ifs at hj with heq
                · subst heq; exact hj.trans hReadR.symm
                · exact hj
              exact ⟨hAllRows, hW.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                .wouldBlock hRowOf hReadR hEntryAt hEnds hPendClr⟩

/-- Transfer `RetainedUdpBundleRel` across any refused `UdpSockets.send_slice`. -/
theorem retainedUdpBundleRel_of_send_slice_refused
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {err : sockets.udp.UdpSendError}
    (rel : RetainedUdpBundleRel (udpMemOf udp) c₀ facts₀ n us.udp l h)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Err err, us')) :
    RetainedUdpBundleRel (udpMemOf udp) c₀ facts₀ n us'.udp l h ∧
    PublicSendSliceRefusalStage udp us us' st handle data to_ err := by
  obtain ⟨hRows, hCnt, hUdpEq, _, _, _, _, _, _, hStage⟩ :=
    coldWildcardAdmission_send_slice_refused storage entriesLaw hSend
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  have hSlots : Udp.Host.udpSlotCount (uRowsRef (udpMemOf udp)) us'.udp.rows =
      Udp.Host.udpSlotCount (uRowsRef (udpMemOf udp)) us.udp.rows :=
    udpSlotCount_replace (uRowsRef (udpMemOf udp)) b0.count (hCnt.trans b0.count)
      (fun j _ => by simp only [hRows j])
  have b' : RetainedUdpNormalBody (udpMemOf udp) (cfgWithLive c₀ q0.live) us'.udp q0.res
      (ups (projectUdpHistory h)) n tagged0 :=
    { config := by rw [hUdpEq]; exact b0.config,
      bootstrapMode := by rw [hUdpEq]; exact b0.bootstrapMode,
      ephemeral := by rw [hUdpEq]; exact b0.ephemeral,
      count := hCnt.trans b0.count,
      slots := hSlots.trans b0.slots,
      ports := fun p => by
        rw [b0.ports p]; constructor
        · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, (hRows i).symm ▸ hb.row, hb.bound⟩, rfl⟩
        · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, hRows i ▸ hb.row, hb.bound⟩, rfl⟩,
      nodup := b0.nodup,
      apart := fun i j si sj hi hj hRi hRj => b0.apart i j si sj hi hj (hRows i ▸ hRi) (hRows j ▸ hRj),
      heldPorts := b0.heldPorts,
      errs := by rw [hUdpEq]; exact b0.errs,
      sentBound := b0.sentBound, perm := b0.perm, far := b0.far,
      boot := ⟨b0.boot.mode, fun p => by
          rw [b0.boot.ports p]; constructor
          · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, (hRows i).symm ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
          · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, hRows i ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
        fun i sk hi hRi => b0.boot.acquiring i sk hi (hRows i ▸ hRi)⟩,
      agrees := b0.agrees, queueMap := b0.queueMap,
      heads := fun i sk hi hRi => b0.heads i sk hi (hRows i ▸ hRi),
      emptyRow := fun i hi hRi => b0.emptyRow i hi (hRows i ▸ hRi),
      fifo := fun i sk hi hRi => b0.fifo i sk hi (hRows i ▸ hRi),
      tailsReady := b0.tailsReady,
      tagPresent := fun e he => by
        obtain ⟨hi, sk, hSk⟩ := b0.tagPresent e he; exact ⟨hi, sk, (hRows e.1).trans hSk⟩,
      emptyReady := fun i sk hi hRi => b0.emptyReady i sk hi (hRows i ▸ hRi) }
  exact ⟨⟨q0, tagged0, ⟨st0.run, st0.kept, by rw [hUdpEq]; exact st0.notUnfit, b', st0.slotSound⟩⟩, hStage⟩

/-- Transfer `ColdWildcardAdmissionRel` across any refused `UdpSockets.send_slice`. -/
theorem coldWildcardAdmission_of_send_slice_refused
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {err : sockets.udp.UdpSendError}
    (rel : ColdWildcardAdmissionRel (udpMemOf udp) c₀ facts₀ n us.udp l h occ pos phase wcLog)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Err err, us')) :
    ColdWildcardAdmissionRel (udpMemOf udp) c₀ facts₀ n us'.udp l h occ pos phase wcLog ∧
    PublicSendSliceRefusalStage udp us us' st handle data to_ err := by
  obtain ⟨hRows, hCnt, hUdpEq, _, _, _, _, _, _, hStage⟩ :=
    coldWildcardAdmission_send_slice_refused storage entriesLaw hSend
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  have hSlots : Udp.Host.udpSlotCount (uRowsRef (udpMemOf udp)) us'.udp.rows =
      Udp.Host.udpSlotCount (uRowsRef (udpMemOf udp)) us.udp.rows :=
    udpSlotCount_replace (uRowsRef (udpMemOf udp)) b0.count (hCnt.trans b0.count)
      (fun j _ => by simp only [hRows j])
  have b' : ColdWildcardBody (udpMemOf udp) (cfgWithLive c₀ q0.live) us'.udp q0.res
      (ups (projectUdpHistory h)) n tagged0 occ pos phase :=
    { slotLt := b0.slotLt,
      config := by rw [hUdpEq]; exact b0.config,
      bootstrapMode := by rw [hUdpEq]; exact b0.bootstrapMode,
      ephemeral := by rw [hUdpEq]; exact b0.ephemeral,
      count := hCnt.trans b0.count,
      slots := hSlots.trans b0.slots,
      ports := fun p => by
        rw [b0.ports p]; constructor
        · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, (hRows i).symm ▸ hb.row, hb.bound⟩, rfl⟩
        · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, hRows i ▸ hb.row, hb.bound⟩, rfl⟩,
      nodup := b0.nodup,
      apart := fun i j si sj hi hj hRi hRj => b0.apart i j si sj hi hj (hRows i ▸ hRi) (hRows j ▸ hRj),
      heldPorts := b0.heldPorts,
      errs := by rw [hUdpEq]; exact b0.errs,
      sentBound := b0.sentBound, perm := b0.perm, far := b0.far,
      boot := ⟨b0.boot.mode, fun p => by
          rw [b0.boot.ports p]; constructor
          · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, (hRows i).symm ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
          · rintro ⟨i, s', hb, rfl⟩; exact ⟨i, s', ⟨hb.lt, hRows i ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
        fun i sk hi hRi => b0.boot.acquiring i sk hi (hRows i ▸ hRi)⟩,
      agrees := b0.agrees, queueMap := b0.queueMap,
      headsOther := fun i sk hi hNe hRi => b0.headsOther i sk hi hNe (hRows i ▸ hRi),
      headAtSlot := fun sk hRi => by
        have orig : (uRowsRef (udpMemOf udp)).row us.udp.rows occ.slot = ok (some sk) :=
          (hRows occ.slot).symm.trans hRi
        cases phase <;> exact b0.headAtSlot sk orig,
      emptyRow := fun i hi hRi => b0.emptyRow i hi (hRows i ▸ hRi),
      fifoOther := fun i sk hi hNe hRi => b0.fifoOther i sk hi hNe (hRows i ▸ hRi),
      fifoAtSlot := by
        obtain ⟨sk, hR, hAt⟩ := b0.fifoAtSlot
        refine ⟨sk, (hRows occ.slot).trans hR, ?_⟩
        cases phase with
        | unchecked | syncedHeld | pendingUnsentRefusal => exact hAt
        | prepared =>
          obtain ⟨position, chosen, empty, fallback, resolved, queue⟩ := hAt
          exact ⟨position, (congrArg Udp.chosen hUdpEq).trans chosen,
            (congrArg Udp.send_error hUdpEq).trans empty, fallback, resolved, queue⟩,
      tailsReady := b0.tailsReady,
      tagPresent := fun e he => by
        obtain ⟨hi, sk, hSk⟩ := b0.tagPresent e he; exact ⟨hi, sk, (hRows e.1).trans hSk⟩,
      emptyReady := fun i sk hi hRi => b0.emptyReady i sk hi (hRows i ▸ hRi) }
  exact ⟨⟨q0, tagged0, ⟨st0.run, st0.kept, by rw [hUdpEq]; exact st0.notUnfit, b', st0.slotSound⟩⟩, hStage⟩

end ColdWildcardRefusal

#print axioms coldWildcardAdmission_send_slice_refused
#print axioms retainedUdpBundleRel_of_send_slice_refused
#print axioms coldWildcardAdmission_of_send_slice_refused

end StackGlue.Poll
