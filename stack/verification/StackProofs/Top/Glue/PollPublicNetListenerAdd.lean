import StackProofs.Top.Glue.PollPublicNetListenerHandles

/-! # Translated `SocketSet.add_tcp`, distinct rearm allocation, rollback, and same-slot reuse

Proves exact slot-table behavior of `SocketSet.add_tcp` on translated
`FictionetStack` state:
1. **`Err Full` preservation (`socketSet_add_tcp_full_spec` / `socketSet_add_tcp_full_eq`):**
   under `rows.val ≤ U32.max`, proves `udp`, `host`, `set`, `count`, and `as_ref`
   entry slice are completely unchanged, AND proves exact `SocketSet` equality
   `ss' = ss` whenever the entries container satisfies `SliceMutId` (holds for both
   borrowed `&mut [TcpEntry]` and owned `Vec<TcpEntry>`).
2. **`Ok h` allocation (`socketSet_add_tcp_ok_spec`):**
   under `rows.val ≤ U32.max`, proves `h.tag ≠ 0#u64`, `count` incremented by 1,
   allocated slot transitioned `Free → Named` with incremented generation and
   matching `sockets.tag_of`, `row_of ss'.tcp h = ok (.Ok slot)`, and every other
   slot untouched.
3. **Distinct rearm handle (`socketSet_add_tcp_fresh_distinct_from_live`):**
   proves a fresh row allocated by `add_tcp` has `hFresh.row ≠ hLive.row`,
   `hFresh ≠ hLive`, and preserves `row_of ss'.tcp hLive = ok (.Ok liveSlot)`
   for every live non-`Free` handle `hLive`.
4. **Same-slot reuse freshness (`socketSet_add_tcp_same_slot_reuse_fresh`):**
   when `add_tcp` reuses a previously freed slot (`hNew.row = hOld.row`), proves
   `hNew.tag ≠ hOld.tag`, `hNew ≠ hOld`, `row_of ss'.tcp hNew = ok (.Ok slot)`,
   `row_of ss'.tcp hOld = ok (.Err ())`, and `status ss'.tcp hOld = ok (.Err ())`.
5. **Rollback bookkeeping (`socketSet_rollback_fresh_add_spec`):**
   for `add_tcp = ok (.Ok hTmp, ss1)` followed by a metadata-preserving failed
   `set_options`/`listen` and `remove_tcp ss1 hTmp = ok (rmRes, ss2)`, proves
   `rmRes = .Ok ()`, `ss2.tcp.count = ss.tcp.count`, `ss2.udp = ss.udp`,
   `row_of ss2.tcp hTmp = ok (.Err ())`, and preservation of every other live
   handle. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section NetListenerAdd

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

private theorem uscalar_add_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a + b = ok c) : c.val = a.val + b.val ∧ a.val + b.val ≤ UScalar.max ty := by
  change UScalar.add a b = ok c at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h with hBound
  · simp [Result.ofOption] at h
    rw [← h]
    have hLt : a.val + b.val < 2 ^ ty.numBits := by simpa [UScalar.check_bounds] using hBound
    exact ⟨by simp, by simp [UScalar.max]; omega⟩
  · simp [Result.ofOption] at h

private theorem row_u32_of_le_max {slot : Usize} (hLe : slot.val ≤ U32.max) :
    sockets.row_u32 slot = ok (some (UScalar.cast .U32 slot)) := by
  unfold sockets.row_u32
  simp only [lift, Std.bind_ok]
  have hNotGt : ¬ (slot > UScalar.cast .Usize core.num.U32.MAX) := by
    intro hGt
    have hVal : (UScalar.cast .Usize core.num.U32.MAX).val < slot.val := hGt
    have hMax : (UScalar.cast .Usize core.num.U32.MAX).val = U32.max := by
      rw [u32_cast_usize_val]
      have h1 : core.num.U32.MAX.val = 4294967295 := rfl
      have h2 : U32.max = 4294967295 := U32.max_eq
      omega
    omega
  simp [hNotGt]

private theorem add_loop_le_u32_spec {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {set : U32} {rows : Usize} (hRowsLe : rows.val ≤ U32.max) :
    ∀ (k : Nat) (t t' : TE) (cnt cnt' at_ : Usize)
      (res : core.result.Result sockets.TcpHandle sockets.Full) (es : Slice sockets.TcpEntry),
      rows.val - at_.val = k →
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref t = ok es →
      sockets.tcp.TcpSockets.add_loop tcp t cnt set rows at_ = ok (res, t', cnt') →
      match res with
      | .Err _ =>
          tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref t' = ok es ∧
          cnt' = cnt ∧
          (SliceMutId tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst → t' = t) ∧
          ∀ (j : Usize) (e : sockets.TcpEntry), at_.val ≤ j.val → j.val < rows.val → es[j]? = some e →
            e.state ≠ .Free ∨ ¬ e.generation < core.num.U32.MAX
      | .Ok h =>
          ∃ (slot : Usize) (es' : Slice sockets.TcpEntry) (eOld eNew : sockets.TcpEntry),
            at_.val ≤ slot.val ∧ slot.val < rows.val ∧
            h.row = UScalar.cast .U32 slot ∧
            slot = UScalar.cast .Usize h.row ∧
            es[slot]? = some eOld ∧
            es'[slot]? = some eNew ∧
            eOld.state = .Free ∧ eOld.generation < core.num.U32.MAX ∧
            eNew = { sockets.TcpEntry.EMPTY with
              tag := h.tag, generation := eNew.generation, state := .Named } ∧
            eNew.generation.val = eOld.generation.val + 1 ∧
            sockets.tag_of set eNew.generation = ok h.tag ∧
            h.tag ≠ 0#u64 ∧
            tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref t' = ok es' ∧
            es'.length = es.length ∧
            cnt'.val = cnt.val + 1 ∧
            cnt.val + 1 ≤ Usize.max ∧
            ∀ j, j ≠ slot → es'[j]? = es[j]? := by
  intro k
  induction k with
  | zero =>
    intro t t' cnt cnt' at_ res es hk hRef hRun
    unfold sockets.tcp.TcpSockets.add_loop at hRun
    have hNotLt : ¬ (at_ < rows) := by scalar_tac
    simp only [hNotLt, ↓reduceIte] at hRun
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRun)
    exact ⟨hRef, rfl, fun _ => rfl, fun j _ ge lt _ => absurd lt (by scalar_tac)⟩
  | succ k ih =>
    intro t t' cnt cnt' at_ res es hk hRef hRun
    unfold sockets.tcp.TcpSockets.add_loop at hRun
    have hLt : at_ < rows := by scalar_tac
    simp only [hLt, ↓reduceIte] at hRun
    obtain ⟨es0, back, hRef0, hMut0, hView0⟩ := entriesLaw t
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    obtain ⟨⟨es1, back1⟩, hMut1, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hMut0.symm.trans hMut1))
    obtain ⟨⟨o, gb⟩, hGet, hRun⟩ := Library.bind_ok_inv hRun
    have hGetMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es at_ =
        ok (es[at_]?, fun y => es.set_opt at_ y) := by
      unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
    have ⟨hO, hGb⟩ := Prod.mk.inj (Library.ok_inj (hGet.symm.trans hGetMut))
    subst hO; subst hGb
    have hStepSelf : ∀ (x : Option sockets.TcpEntry), x = es[at_]? →
        tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref (back (es.set_opt at_ x)) = ok es ∧
        (SliceMutId tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst → back (es.set_opt at_ x) = t) := by
      intro x hx; subst hx
      have hEqS : es.set_opt at_ es[at_]? = es := by
        apply Slice.ext; rw [Slice.set_opt_val_eq]
        cases hAt' : es[at_]? with
        | none =>
          have hN : ∀ (l : List sockets.TcpEntry) (m : Nat), l.set_opt m none = l := by
            intro l; induction l with
            | nil => intro m; cases m <;> rfl
            | cons hd tl iht => intro m; cases m <;> simp [List.set_opt, iht]
          exact hN es.val at_.val
        | some e' =>
          rw [list_set_opt_some]
          have ⟨hL', hE'⟩ := List.getElem?_eq_some_iff.mp hAt'
          subst hE'; exact List.set_getElem_self hL'
      rw [hEqS]
      exact ⟨hView0 es rfl, fun hId => hId t es back hMut0⟩
    cases hAt : es[at_]? with
    | none =>
      rw [hAt] at hRun
      obtain ⟨at1, hAdd1, hRun⟩ := Library.bind_ok_inv hRun
      have hV : at1.val = at_.val + 1 := (uscalar_add_ok_val hAdd1).1
      have hK : rows.val - at1.val = k := by omega
      have ⟨hRefN, hIdN⟩ := hStepSelf none hAt.symm
      have hRec := ih _ t' cnt cnt' at1 res es hK hRefN hRun
      cases res with
      | Err _ =>
        refine ⟨hRec.1, hRec.2.1, fun hId => (hRec.2.2.1 hId).trans (hIdN hId), fun j e' ge lt found => ?_⟩
        rcases Nat.eq_or_lt_of_le ge with eq | gt
        · obtain rfl : at_ = j := UScalar.eq_of_val_eq eq
          rw [hAt] at found
          cases found
        · exact hRec.2.2.2 j e' (by omega) lt found
      | Ok h =>
        obtain ⟨slot, es', eOld, eNew, hGe, hSl, rest⟩ := hRec
        exact ⟨slot, es', eOld, eNew, by omega, hSl, rest⟩
    | some e =>
      rw [hAt] at hRun
      obtain ⟨b, hb, hRun⟩ := Library.bind_ok_inv hRun
      split at hRun
      · rename_i hbTrue
        subst hbTrue
        have hFree : e.state = .Free := by
          cases hs : e.state <;> simp [hs] at hb; rfl
        split at hRun
        · rename_i hGenLt
          obtain ⟨gen', hGenAdd, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨tag, hTag, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨i1, hCntAdd, hRun⟩ := Library.bind_ok_inv hRun
          have hAtLe : at_.val ≤ U32.max := by
            have : at_.val < rows.val := hLt
            omega
          rw [row_u32_of_le_max hAtLe, Std.bind_ok] at hRun
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRun)
          have hGenVal : gen'.val = e.generation.val + 1 := (uscalar_add_ok_val hGenAdd).1
          have hGenNz : gen' ≠ 0#u32 := by intro hz; rw [hz] at hGenVal; simp at hGenVal
          have hTagNz : tag ≠ 0#u64 := tag_of_ne_zero hTag hGenNz
          have hAtSlice : at_.val < es.val.length := (List.getElem?_eq_some_iff.mp hAt).1
          let eNew : sockets.TcpEntry :=
            { sockets.TcpEntry.EMPTY with tag := tag, generation := gen', state := .Named }
          let es' := es.set_opt at_ (some eNew)
          have hLen' : es'.length = es.length := by simp [es', Slice.length]
          have hCastBack : at_ = UScalar.cast .Usize (UScalar.cast .U32 at_) := by
            apply UScalar.eq_of_val_eq
            rw [u32_cast_usize_val, UScalar.cast_val_eq]
            exact (Nat.mod_eq_of_lt (by
              have : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl
              have := U32.max_eq; omega)).symm
          have ⟨hCntEq, hCntBound⟩ := uscalar_add_ok_val hCntAdd
          refine ⟨at_, es', e, eNew, Nat.le_refl _, hLt, rfl, hCastBack, hAt,
            slice_set_opt_some_getElem?_self es at_ eNew hAtSlice,
            hFree, hGenLt, rfl, hGenVal, hTag, hTagNz, hView0 es' hLen', hLen',
            hCntEq, by simpa [Usize.max, UScalar.max, Usize.numBits] using hCntBound, fun j hNe => slice_set_opt_some_getElem?_ne es at_ j eNew (Ne.symm hNe)⟩
        · rename_i hGenNot
          obtain ⟨at1, hAdd1, hRun⟩ := Library.bind_ok_inv hRun
          have hV : at1.val = at_.val + 1 := (uscalar_add_ok_val hAdd1).1
          have hK : rows.val - at1.val = k := by omega
          have ⟨hRefN, hIdN⟩ := hStepSelf (some e) hAt.symm
          have hRec := ih _ t' cnt cnt' at1 res es hK hRefN hRun
          cases res with
          | Err _ =>
            refine ⟨hRec.1, hRec.2.1, fun hId => (hRec.2.2.1 hId).trans (hIdN hId), fun j e' ge lt found => ?_⟩
            rcases Nat.eq_or_lt_of_le ge with eq | gt
            · obtain rfl : at_ = j := UScalar.eq_of_val_eq eq
              rw [hAt] at found
              cases found
              exact .inr hGenNot
            · exact hRec.2.2.2 j e' (by omega) lt found
          | Ok h =>
            obtain ⟨slot, es', eOld, eNew, hGe, hSl, rest⟩ := hRec
            exact ⟨slot, es', eOld, eNew, by omega, hSl, rest⟩
      · rename_i hbNot
        obtain ⟨at1, hAdd1, hRun⟩ := Library.bind_ok_inv hRun
        have hV : at1.val = at_.val + 1 := (uscalar_add_ok_val hAdd1).1
        have hK : rows.val - at1.val = k := by omega
        have ⟨hRefN, hIdN⟩ := hStepSelf (some e) hAt.symm
        have hRec := ih _ t' cnt cnt' at1 res es hK hRefN hRun
        cases res with
        | Err _ =>
          refine ⟨hRec.1, hRec.2.1, fun hId => (hRec.2.2.1 hId).trans (hIdN hId), fun j e' ge lt found => ?_⟩
          rcases Nat.eq_or_lt_of_le ge with eq | gt
          · obtain rfl : at_ = j := UScalar.eq_of_val_eq eq
            rw [hAt] at found
            cases found
            refine .inl fun free => hbNot ?_
            simpa [free] using hb.symm
          · exact hRec.2.2.2 j e' (by omega) lt found
        | Ok h =>
          obtain ⟨slot, es', eOld, eNew, hGe, hSl, rest⟩ := hRec
          exact ⟨slot, es', eOld, eNew, by omega, hSl, rest⟩

/-- `SocketSet.add_tcp` returning `Err Full` (with `rows ≤ U32.max`): preserves
`udp`, `host`, `set`, `count`, and the exact `as_ref` entry slice; proves exact
`SocketSet` equality `ss' = ss` whenever `SliceMutId` holds (both standard
borrowed `&mut [T]` and owned `Vec<T>` storage). -/
theorem socketSet_add_tcp_full_spec
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {es : Slice sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (hAdd : sockets.SocketSet.add_tcp tcp udp ss = ok (.Err (), ss')) :
    ss'.udp = ss.udp ∧ ss'.config_gen = ss.config_gen ∧
    ss'.arrived_changed = ss.arrived_changed ∧ ss'.udp_quiet = ss.udp_quiet ∧
    ss'.tcp.host = ss.tcp.host ∧ ss'.tcp.set = ss.tcp.set ∧ ss'.tcp.count = ss.tcp.count ∧
    tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es ∧
    (SliceMutId tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst → ss' = ss) := by
  unfold sockets.SocketSet.add_tcp at hAdd
  obtain ⟨⟨r, ts'⟩, hTcpAdd, hAdd⟩ := Library.bind_ok_inv hAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hAdd)
  unfold sockets.tcp.TcpSockets.add at hTcpAdd
  obtain ⟨rows, hRows, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨⟨r2, t', cnt'⟩, hLoop, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hTcpAdd)
  have ⟨hRef', hCnt', hEqT, _⟩ :=
    add_loop_le_u32_spec entriesLaw (hRowsLe rows hRows) rows.val ss.tcp.entries t'
      ss.tcp.count cnt' 0#usize (.Err ()) es (by simp) hRef hLoop
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hCnt', hRef', fun hId => ?_⟩
  have ht : t' = ss.tcp.entries := hEqT hId
  subst ht; subst hCnt'; rfl

/-- `SocketSet.add_tcp` returning `Err Full`: no place below TCP's row count holds a free entry that
can still be given out. -/
theorem socketSet_add_tcp_full_places
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {es : Slice sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (hAdd : sockets.SocketSet.add_tcp tcp udp ss = ok (.Err (), ss')) :
    ∃ rows, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok rows ∧
      ∀ (j : Usize) (e : sockets.TcpEntry), j.val < rows.val → es[j]? = some e →
        e.state ≠ .Free ∨ ¬ e.generation < core.num.U32.MAX := by
  unfold sockets.SocketSet.add_tcp at hAdd
  obtain ⟨⟨r, ts'⟩, hTcpAdd, hAdd⟩ := Library.bind_ok_inv hAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hAdd)
  unfold sockets.tcp.TcpSockets.add at hTcpAdd
  obtain ⟨rows, hRows, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨⟨r2, t', cnt'⟩, hLoop, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hTcpAdd)
  have ⟨_, _, _, none_⟩ :=
    add_loop_le_u32_spec entriesLaw (hRowsLe rows hRows) rows.val ss.tcp.entries t'
      ss.tcp.count cnt' 0#usize (.Err ()) es (by simp) hRef hLoop
  exact ⟨rows, hRows, fun j e lt found => none_ j e (by simp) lt found⟩

/-- `SocketSet.add_tcp` returning `Ok h` (with `rows ≤ U32.max`): exact slot
allocation, nonzero tag, generation increment, `row_of` success, and preservation
of all other slots. -/
theorem socketSet_add_tcp_ok_spec
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {es : Slice sockets.TcpEntry} {h : sockets.TcpHandle}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (hAdd : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss')) :
    ss'.udp = ss.udp ∧ ss'.config_gen = ss.config_gen ∧
    ss'.tcp.host = ss.tcp.host ∧ ss'.tcp.set = ss.tcp.set ∧
    ss'.tcp.count.val = ss.tcp.count.val + 1 ∧ ss.tcp.count.val + 1 ≤ Usize.max ∧
    h.tag ≠ 0#u64 ∧
    ∃ (slot : Usize) (es' : Slice sockets.TcpEntry) (eOld eNew : sockets.TcpEntry),
      h.row = UScalar.cast .U32 slot ∧
      slot = UScalar.cast .Usize h.row ∧
      es[slot]? = some eOld ∧
      es'[slot]? = some eNew ∧
      eOld.state = .Free ∧ eOld.generation < core.num.U32.MAX ∧
      eNew.state = .Named ∧
      eNew.tag = h.tag ∧
      eNew.generation.val = eOld.generation.val + 1 ∧
      sockets.tag_of ss.tcp.set eNew.generation = ok h.tag ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es' ∧
      es'.length = es.length ∧
      sockets.tcp.TcpSockets.row_of tcp ss'.tcp h = ok (.Ok slot) ∧
      ∀ j, j ≠ slot → es'[j]? = es[j]? := by
  unfold sockets.SocketSet.add_tcp at hAdd
  obtain ⟨⟨r, ts'⟩, hTcpAdd, hAdd⟩ := Library.bind_ok_inv hAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hAdd)
  unfold sockets.tcp.TcpSockets.add at hTcpAdd
  obtain ⟨rows, hRows, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨⟨r2, t', cnt'⟩, hLoop, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hTcpAdd)
  obtain ⟨slot, es', eOld, eNew, _, _, hRowCast, hSlotCast, hAtOld, hAtNew,
    hFree, hGenLt, hNewEq, hGenVal, hTag, hTagNz, hRef', hLen', hCnt', hCntBound, hOther⟩ :=
    add_loop_le_u32_spec entriesLaw (hRowsLe rows hRows) rows.val ss.tcp.entries t'
      ss.tcp.count cnt' 0#usize (.Ok h) es (by simp) hRef hLoop
  have hNewState : eNew.state = .Named := by rw [hNewEq]
  have hNewTag : eNew.tag = h.tag := by rw [hNewEq]
  have hRowOk : sockets.tcp.TcpSockets.row_of tcp { ss.tcp with entries := t', count := cnt' } h = ok (.Ok slot) :=
    tcpSockets_row_of_ok_iff.mpr ⟨es', eNew, hRef', hSlotCast, hAtNew, hNewTag⟩
  exact ⟨rfl, rfl, rfl, rfl, hCnt', hCntBound, hTagNz,
    slot, es', eOld, eNew, hRowCast, hSlotCast, hAtOld, hAtNew, hFree, hGenLt,
    hNewState, hNewTag, hGenVal, hTag, hRef', hLen', hRowOk, hOther⟩

/-- `SocketSet.add_tcp` returning `Ok h`: the entry it wrote is the empty entry with the handle's tag,
a generation and the state `Named`, and of the set only the TCP table's entries and count changed. -/
theorem socketSet_add_tcp_ok_entry
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {es : Slice sockets.TcpEntry} {h : sockets.TcpHandle}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (hAdd : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss')) :
    ss' = { ss with tcp := { ss.tcp with entries := ss'.tcp.entries, count := ss'.tcp.count } } ∧
    ∃ (slot : Usize) (es' : Slice sockets.TcpEntry) (eNew : sockets.TcpEntry),
      slot = UScalar.cast .Usize h.row ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es' ∧
      es'[slot]? = some eNew ∧
      eNew = { sockets.TcpEntry.EMPTY with tag := h.tag, generation := eNew.generation, state := .Named } := by
  unfold sockets.SocketSet.add_tcp at hAdd
  obtain ⟨⟨r, ts'⟩, hTcpAdd, hAdd⟩ := Library.bind_ok_inv hAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hAdd)
  unfold sockets.tcp.TcpSockets.add at hTcpAdd
  obtain ⟨rows, hRows, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨⟨r2, t', cnt'⟩, hLoop, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hTcpAdd)
  obtain ⟨slot, es', eOld, eNew, _, _, _, hSlotCast, _, hAtNew, _, _, hNewEq, _, _, _, hRef', _⟩ :=
    add_loop_le_u32_spec entriesLaw (hRowsLe rows hRows) rows.val ss.tcp.entries t'
      ss.tcp.count cnt' 0#usize (.Ok h) es (by simp) hRef hLoop
  exact ⟨rfl, slot, es', eNew, hSlotCast, hRef', hAtNew, hNewEq⟩

/-- `SocketSet.add_tcp`, whatever it answers, changes of the set only the TCP table's entries and
count. -/
theorem socketSet_add_tcp_shape
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss ss' : Socks} {answer : core.result.Result sockets.TcpHandle sockets.Full}
    (hAdd : sockets.SocketSet.add_tcp tcp udp ss = ok (answer, ss')) :
    ss' = { ss with tcp := { ss.tcp with entries := ss'.tcp.entries, count := ss'.tcp.count } } := by
  unfold sockets.SocketSet.add_tcp at hAdd
  obtain ⟨⟨r, ts'⟩, hTcpAdd, hAdd⟩ := Library.bind_ok_inv hAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hAdd)
  unfold sockets.tcp.TcpSockets.add at hTcpAdd
  obtain ⟨rows, hRows, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨⟨r2, t', cnt'⟩, hLoop, hTcpAdd⟩ := Library.bind_ok_inv hTcpAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hTcpAdd)
  rfl

/-- What the empty entry holds: no connection, no listening address, no report, no room, and the
settings of a new socket. -/
theorem tcpEntry_empty_fields :
    sockets.TcpEntry.EMPTY.opened = none ∧
    sockets.TcpEntry.EMPTY.listen = { address := none, port := 0#u16 } ∧
    sockets.TcpEntry.EMPTY.icmp = none ∧ sockets.TcpEntry.EMPTY.abandoned = 0#u64 ∧
    sockets.TcpEntry.EMPTY.room = 0#usize ∧
    sockets.TcpEntry.EMPTY.settings.ack_delay_ms = 10#u64 ∧
    sockets.TcpEntry.EMPTY.settings.timestamps = false ∧ sockets.TcpEntry.EMPTY.settings.nagle = true ∧
    sockets.TcpEntry.EMPTY.settings.hop_limit = none ∧ sockets.TcpEntry.EMPTY.settings.tos = 0#u8 ∧
    sockets.TcpEntry.EMPTY.settings.algorithm = .Reno ∧
    sockets.TcpEntry.EMPTY.settings.user_timeout_ms.val = U64.max ∧
    sockets.TcpEntry.EMPTY.settings.keep_alive_ms.val = U64.max := by
  unfold sockets.TcpEntry.EMPTY sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    (simp only [sockets.tcp.FAR]; simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl)

/-- Distinctness of a fresh rearm handle from any live non-`Free` handle (such
as an accepted connection handed off by `Net::accept`): proves `hFresh.row ≠ hLive.row`,
`hFresh ≠ hLive`, and preservation of `row_of ss'.tcp hLive = ok (.Ok liveSlot)`. -/
theorem socketSet_add_tcp_fresh_distinct_from_live
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {es : Slice sockets.TcpEntry} {hLive hFresh : sockets.TcpHandle}
    {liveSlot : Usize} {eLive : sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (hLiveRow : sockets.tcp.TcpSockets.row_of tcp ss.tcp hLive = ok (.Ok liveSlot))
    (hLiveAt : es[liveSlot]? = some eLive) (hNotFree : eLive.state ≠ .Free)
    (hAdd : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok hFresh, ss')) :
    hFresh.row ≠ hLive.row ∧ hFresh ≠ hLive ∧
    sockets.tcp.TcpSockets.row_of tcp ss'.tcp hLive = ok (.Ok liveSlot) := by
  obtain ⟨_, _, _, _, _, _, _, slot, es', eOld, _, _, hSlotCast, hAtOld, _, hFree, _, _, _, _, _,
    hRef', _, _, hOther⟩ := socketSet_add_tcp_ok_spec entriesLaw hRef hRowsLe hAdd
  obtain ⟨es0, e0, hRef0, hLiveCast, hAt0, hTag0⟩ := tcpSockets_row_of_ok_iff.mp hLiveRow
  obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
  have hNeSlot : liveSlot ≠ slot := by
    intro hEq; subst hEq
    cases Option.some.inj (hLiveAt.symm.trans hAtOld)
    exact hNotFree hFree
  have hNeRow : hFresh.row ≠ hLive.row := by
    intro hEq; apply hNeSlot
    rw [hLiveCast, ← hEq, ← hSlotCast]
  have hNeHandle : hFresh ≠ hLive := fun hEq => hNeRow (congrArg sockets.TcpHandle.row hEq)
  have hLiveStill : sockets.tcp.TcpSockets.row_of tcp ss'.tcp hLive = ok (.Ok liveSlot) :=
    tcpSockets_row_of_ok_iff.mpr ⟨es', e0, hRef', hLiveCast, (hOther liveSlot hNeSlot).trans hAt0, hTag0⟩
  exact ⟨hNeRow, hNeHandle, hLiveStill⟩

/-- Same-slot reuse freshness: if slot `slot` held `hOld` at generation `g`
(`tag_of set g = ok hOld.tag`), was freed with `eOld.generation = g`, and
`add_tcp` allocates `hNew` on the exact same slot (`hNew.row = hOld.row`), then
`hNew.tag ≠ hOld.tag`, `hNew ≠ hOld`, `row_of ss'.tcp hNew = ok (.Ok slot)`,
`row_of ss'.tcp hOld = ok (.Err ())`, and `status ss'.tcp hOld = ok (.Err ())`. -/
theorem socketSet_add_tcp_same_slot_reuse_fresh
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {es : Slice sockets.TcpEntry} {hOld hNew : sockets.TcpHandle}
    {gOld : U32}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (hOldTag : sockets.tag_of ss.tcp.set gOld = ok hOld.tag)
    (hGenPreserved : ∀ e, es[UScalar.cast .Usize hOld.row]? = some e → e.generation = gOld)
    (hAdd : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok hNew, ss'))
    (hSameRow : hNew.row = hOld.row) :
    hNew.tag ≠ hOld.tag ∧ hNew ≠ hOld ∧
    sockets.tcp.TcpSockets.row_of tcp ss'.tcp hNew = ok (.Ok (UScalar.cast .Usize hNew.row)) ∧
    sockets.tcp.TcpSockets.row_of tcp ss'.tcp hOld = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp ss'.tcp hOld = ok (.Err ()) := by
  obtain ⟨_, _, _, _, _, _, _, slot, es', eOld, eNew, _, hSlotCast, hAtOld, hAtNew,
    _, _, _, hNewTag, hGenVal, hNewTagOf, hRef', _, hRowNew, _⟩ :=
    socketSet_add_tcp_ok_spec entriesLaw hRef hRowsLe hAdd
  have hOldSlot : slot = UScalar.cast .Usize hOld.row := hSlotCast.trans (by rw [hSameRow])
  have hGenEq : eOld.generation = gOld := hGenPreserved eOld (hOldSlot ▸ hAtOld)
  have hGenNe : eNew.generation ≠ gOld := by
    intro hEq; rw [hEq, hGenEq] at hGenVal; omega
  have hTagNe : hNew.tag ≠ hOld.tag := tag_of_inj hNewTagOf hOldTag hGenNe
  have hHandleNe : hNew ≠ hOld := fun hEq => hTagNe (congrArg sockets.TcpHandle.tag hEq)
  have hOldErr : sockets.tcp.TcpSockets.row_of tcp ss'.tcp hOld = ok (.Err ()) := by
    apply tcpSockets_row_of_err_of_ne hRef'
    intro e' hAt'
    rw [← hOldSlot] at hAt'
    cases Option.some.inj (hAtNew.symm.trans hAt')
    rw [hNewTag]; exact hTagNe
  exact ⟨hTagNe, hHandleNe, hSlotCast ▸ hRowNew, hOldErr, tcpSockets_status_err_of_row_of_err hOldErr⟩

/-- Rollback bookkeeping for a failed `listen_fresh` (`add_tcp` → failed
`set_options` or `listen` preserving entry metadata → `remove_tcp`): proves the
rollback `remove_tcp` succeeds (`rmRes = .Ok ()`), restores `tcp.count`,
preserves `udp`, invalidates the temporary handle, and preserves every other
live handle. -/
theorem socketSet_rollback_fresh_add_spec
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss1 ssMid ss2 : Socks} {es : Slice sockets.TcpEntry} {hTmp : sockets.TcpHandle}
    {rmRes : core.result.Result Unit sockets.InvalidHandle}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp ss.tcp = ok r → r.val ≤ U32.max)
    (hAdd : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok hTmp, ss1))
    (hMidUdp : ssMid.udp = ss1.udp)
    (hMidSet : ssMid.tcp.set = ss1.tcp.set)
    (hMidCnt : ssMid.tcp.count = ss1.tcp.count)
    (hMidMeta : TcpEntriesMetaEq tcp ss1.tcp ssMid.tcp)
    (hRm : sockets.SocketSet.remove_tcp tcp udp ssMid hTmp = ok (rmRes, ss2)) :
    rmRes = .Ok () ∧
    ss2.udp = ss.udp ∧
    ss2.tcp.set = ss.tcp.set ∧
    ss2.tcp.count = ss.tcp.count ∧
    sockets.tcp.TcpSockets.row_of tcp ss2.tcp hTmp = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp ss2.tcp hTmp = ok (.Err ()) ∧
    ∀ hOther res, hOther.row ≠ hTmp.row →
      sockets.tcp.TcpSockets.row_of tcp ss.tcp hOther = ok res →
      sockets.tcp.TcpSockets.row_of tcp ss2.tcp hOther = ok res := by
  obtain ⟨hU1, _, _, hS1, hC1, hBound, hNz, slot, es1, _, _, _, hSlotCast, _, _,
    _, _, _, _, _, _, hRef1, hLen1, hRow1, hOther1⟩ :=
    socketSet_add_tcp_ok_spec entriesLaw hRef hRowsLe hAdd
  have hRowMid : sockets.tcp.TcpSockets.row_of tcp ssMid.tcp hTmp = ok (.Ok slot) :=
    tcpSockets_row_of_of_entriesMetaEq hMidMeta hRow1
  have hRmOk : rmRes = .Ok () := by
    unfold sockets.SocketSet.remove_tcp at hRm
    rw [hRowMid, Std.bind_ok] at hRm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRm
    obtain ⟨_, _, hRm⟩ := Library.bind_ok_inv hRm
    exact (Library.ok_pair_inj hRm).1.symm
  subst hRmOk
  obtain ⟨hU2, hS2, hC2, hTmpErr, hTmpStErr, hOther2⟩ :=
    socketSet_remove_tcp_invalidates_handle entriesLaw hNz hRm
  have hCntBack : ss2.tcp.count = ss.tcp.count := by
    apply UScalar.eq_of_val_eq
    rw [hC2, CodecMeaning.usize_sat_sub_val, hMidCnt, hC1]
    simp
  refine ⟨rfl, hU2.trans (hMidUdp.trans hU1), hS2.trans (hMidSet.trans hS1), hCntBack,
    hTmpErr, hTmpStErr, fun hOther res hNeRow hRow0 => ?_⟩
  have hRow1O : sockets.tcp.TcpSockets.row_of tcp ss1.tcp hOther = ok res := by
    unfold sockets.tcp.TcpSockets.row_of at hRow0 ⊢
    simp only [lift, Std.bind_ok] at hRow0 ⊢
    rw [hRef, Std.bind_ok] at hRow0
    rw [hRef1, Std.bind_ok]
    obtain ⟨o, hGet, hRow0⟩ := Library.bind_ok_inv hRow0
    have hGet' : es[UScalar.cast .Usize hOther.row]? = o := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at hGet
      exact Library.ok_inj hGet
    have hGet1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es1
        (UScalar.cast .Usize hOther.row) = ok es1[UScalar.cast .Usize hOther.row]? := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice; rfl
    rw [hGet1, Std.bind_ok]
    have hNeSlot : UScalar.cast .Usize hOther.row ≠ slot := by
      rw [hSlotCast]; intro hEq; apply hNeRow
      apply UScalar.eq_of_val_eq
      have hv := congrArg UScalar.val hEq
      rw [u32_cast_usize_val, u32_cast_usize_val] at hv
      exact hv
    rw [hOther1 _ hNeSlot, hGet']; exact hRow0
  exact hOther2 hOther res hNeRow (tcpSockets_row_of_of_entriesMetaEq hMidMeta hRow1O)

end NetListenerAdd

#print axioms socketSet_add_tcp_full_spec
#print axioms socketSet_add_tcp_ok_spec
#print axioms socketSet_add_tcp_fresh_distinct_from_live
#print axioms socketSet_add_tcp_same_slot_reuse_fresh
#print axioms socketSet_rollback_fresh_add_spec

end StackGlue.Poll
