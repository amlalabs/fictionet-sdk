import StackProofs.Top.Glue.PollPublicUdpLifecycleAddLegacy
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore

/-! # Public UDP handle allocation (`add_udp`), removal (`remove_udp`), and generation reuse

Proves exact `UdpSocketTableInv` preservation and handle/generation tracking for
`SocketSet.add_udp` and `SocketSet.remove_udp`, including TX clearing on
removal, generation counter retention across removal, generation increment on
reuse, and rejection of stale handles from prior generations. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section AddAndRemoveOperations

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `SocketSet.remove_udp` preserves `UdpSocketTableInv` (clearing the removed
row's TX queue so `UdpNoNamedEmpty` holds even if `count` returns to `0`),
preserves the slot's generation counter, and immediately invalidates the
removed handle. -/
theorem socketSet_remove_udp_spec
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss ss' : Socks} {h : sockets.UdpHandle} {res : core.result.Result Unit sockets.InvalidHandle}
    (inv : UdpSocketTableInv udp ss.udp) (hNz : h.tag ≠ 0#u64)
    (hRem : sockets.SocketSet.remove_udp tcp udp ss h = ok (res, ss')) :
    ss'.tcp = ss.tcp ∧
    ss'.config_gen = ss.config_gen ∧
    ss'.udp.set = ss.udp.set ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧
    ss'.udp.udp.chosen = ss.udp.udp.chosen ∧
    UdpSocketTableInv udp ss'.udp ∧
    match res with
    | .Err _ => ss' = ss
    | .Ok _ =>
        ∃ (slot : Usize) (es es' : Slice sockets.UdpEntry) (eOld eNew : sockets.UdpEntry),
          udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss.udp.entries = ok es ∧
          udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss'.udp.entries = ok es' ∧
          slot = UScalar.cast .Usize h.row ∧
          es[slot]? = some eOld ∧ es'[slot]? = some eNew ∧
          eOld.state = sockets.Use.Named ∧ eOld.tag = h.tag ∧
          eNew.state = sockets.Use.Free ∧ eNew.tag = 0#u64 ∧ eNew.generation = eOld.generation ∧
          (∀ j, j ≠ slot → es'[j]? = es[j]?) ∧
          (∀ sock', (udpRowsOf udp).row ss'.udp.udp.rows slot = ok (some sock') → sock'.tx.len = 0#usize) ∧
          sockets.udp.UdpSockets.row_of udp ss'.udp h = ok (core.result.Result.Err ()) ∧
          sockets.SocketSet.udp_at tcp udp ss' slot = ok none := by
  unfold sockets.SocketSet.remove_udp at hRem
  obtain ⟨r, hRowOf, hRem⟩ := Library.bind_ok_inv hRem
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRem
    obtain ⟨r1, hFr, hRem⟩ := Library.bind_ok_inv hRem
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
    obtain ⟨v, _, hFr⟩ := Library.bind_ok_inv hFr
    obtain rfl := Library.ok_inj hFr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRem)
    exact ⟨rfl, rfl, rfl, rfl, rfl, inv, rfl⟩
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRem
    obtain ⟨us', hUsRem, hTail⟩ := Library.bind_ok_inv hRem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
    obtain ⟨n, es, eOld, hn, hRef, hSlotCast, hSlotLt, hGetOld, hNamedOld, hTagOld⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨n0, hn0, es0, hRef0, hLen, hCnt, hEntry⟩ := inv.count
    obtain rfl := Library.ok_inj (hn.symm.trans hn0)
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    unfold sockets.udp.UdpSockets.remove at hUsRem
    obtain ⟨usMid, hClear, hUsRem⟩ := Library.bind_ok_inv hUsRem
    unfold sockets.udp.UdpSockets.clear_row at hClear
    obtain ⟨oRow, rowBack, hRowRead, hRowMut⟩ := udpRows.1 ss.udp.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hClear
    obtain ⟨tRows, hTRows, hClear⟩ := Library.bind_ok_inv hClear
    have hTRowsProps : (udpRowsOf udp).count tRows = ok n ∧
        (∀ sock', (udpRowsOf udp).row tRows slot = ok (some sock') → sock'.tx.len = 0#usize) ∧
        (∀ j, j ≠ slot → (udpRowsOf udp).row tRows j = (udpRowsOf udp).row ss.udp.udp.rows j) := by
      cases oRow with
      | none =>
        obtain rfl := Library.ok_inj hTRows
        rw [udpRows.2.2.2 ss.udp.udp.rows slot rowBack hRowMut]
        exact ⟨hn, (fun sock' hr => by rw [hRowRead] at hr; cases Library.ok_inj hr), (fun _ _ => rfl)⟩
      | some row =>
        obtain ⟨row1, _, hClr⟩ := Library.bind_ok_inv hTRows
        obtain ⟨q, hQ, hRet⟩ := Library.bind_ok_inv hClr
        obtain rfl := Library.ok_inj hRet
        unfold Queue.clear at hQ
        obtain rfl := Library.ok_inj hQ
        obtain ⟨hCntR, hRowR⟩ := udpRows.2.1 ss.udp.udp.rows slot row rowBack hRowMut _
        refine ⟨hCntR.trans hn, fun sock' hr => ?_, fun j hj => by rw [hRowR j]; simp only [hj, ↓reduceIte]⟩
        rw [hRowR slot] at hr
        simp only [↓reduceIte] at hr
        obtain rfl := Option.some.inj (Library.ok_inj hr)
        rfl
    obtain ⟨esM1, back1, hRefM1, hMut1, hView1⟩ := entriesLaw ss.udp.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRefM1)
    rw [hMut1, Std.bind_ok] at hClear
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetOld] at hClear
    obtain rfl := Library.ok_inj hClear
    let eMid : sockets.UdpEntry := { eOld with icmp := none, pending := sockets.udp.Pending.NONE }
    let esMid : Slice sockets.UdpEntry := es.set_opt slot (some eMid)
    have hEsMidLen : esMid.length = es.length := by simp [esMid, Slice.length, Slice.set_opt_val_eq]
    have hRefMid : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (back1 esMid) = ok esMid :=
      hView1 esMid hEsMidLen
    have hSlotLtEs : slot.val < es.val.length := by rw [← Slice.length, hLen]; exact hSlotLt
    have hGetMid : esMid[slot]? = some eMid := slice_set_opt_some_getElem?_self es slot eMid hSlotLtEs
    obtain ⟨esM2, back2, hRefM2, hMut2, hView2⟩ := entriesLaw (back1 esMid)
    obtain rfl := Library.ok_inj (hRefMid.symm.trans hRefM2)
    rw [hMut2, Std.bind_ok] at hUsRem
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetMid, lift] at hUsRem
    obtain rfl := Library.ok_inj hUsRem
    let eNew : sockets.UdpEntry := { eMid with tag := 0#u64, state := sockets.Use.Free }
    let esNew : Slice sockets.UdpEntry := esMid.set_opt slot (some eNew)
    have hEsNewLen : esNew.length = es.length := by
      simp [esNew, Slice.length, Slice.set_opt_val_eq, hEsMidLen]
    have hRefNew : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (back2 esNew) = ok esNew :=
      hView2 esNew (hEsNewLen.trans hEsMidLen.symm)
    have hSlotLtMid : slot.val < esMid.val.length := by rw [← Slice.length, hEsMidLen, hLen]; exact hSlotLt
    have hGetNew : esNew[slot]? = some eNew := slice_set_opt_some_getElem?_self esMid slot eNew hSlotLtMid
    have hOtherEs : ∀ j : Usize, j ≠ slot → esNew[j]? = es[j]? := by
      intro j hj
      rw [slice_set_opt_some_getElem?_ne esMid slot j eNew (Ne.symm hj),
        slice_set_opt_some_getElem?_ne es slot j eMid (Ne.symm hj)]
    have hCntNew : (core.num.Usize.saturating_sub ss.udp.count 1#usize).val = udpNamedCount esNew.val := by
      have hMidCnt : udpNamedCount esMid.val = udpNamedCount es.val := by
        have h := udpNamedCount_set es.val slot.val eMid hSlotLtEs
        have hAtVal : es.val[slot.val]'hSlotLtEs = eOld := by
          rw [slice_getElem?_eq_val, List.getElem?_eq_getElem hSlotLtEs] at hGetOld
          exact Option.some.inj hGetOld
        have hMidVal : esMid.val = es.val.set slot.val eMid := by
          rw [Slice.set_opt_val_eq, list_set_opt_some]
        have hStMid : eMid.state = sockets.Use.Named := hNamedOld
        rw [hMidVal]
        simp only [hAtVal, hStMid, hNamedOld] at h
        omega
      have hNewCnt : udpNamedCount esNew.val + 1 = udpNamedCount esMid.val := by
        have h := udpNamedCount_set esMid.val slot.val eNew hSlotLtMid
        have hAtMid : esMid.val[slot.val]'hSlotLtMid = eMid := by
          rw [slice_getElem?_eq_val, List.getElem?_eq_getElem hSlotLtMid] at hGetMid
          exact Option.some.inj hGetMid
        have hNewVal : esNew.val = esMid.val.set slot.val eNew := by
          rw [Slice.set_opt_val_eq, list_set_opt_some]
        have hStNew : eNew.state = sockets.Use.Free := rfl
        have hStMid : eMid.state = sockets.Use.Named := hNamedOld
        rw [hNewVal]
        simp only [hAtMid, hStNew, hStMid] at h
        omega
      have hSat : (core.num.Usize.saturating_sub ss.udp.count 1#usize).val = ss.udp.count.val - 1 := by
        change (max 0 (ss.udp.count.val - 1)) % 2 ^ UScalarTy.Usize.numBits = _
        rw [Nat.zero_max, Nat.mod_eq_of_lt]
        have := ss.udp.count.hmax; have := Nat.two_pow_pos UScalarTy.Usize.numBits; scalar_tac
      rw [hSat, hCnt, ← hMidCnt]
      omega
    let usFinal : sockets.udp.UdpSockets UM UE U P Rows Addr :=
      { ss.udp with
        udp := { ss.udp.udp with rows := tRows }
        entries := back2 esNew
        count := core.num.Usize.saturating_sub ss.udp.count 1#usize }
    have hInv' : UdpSocketTableInv udp usFinal := by
      refine ⟨⟨n, hTRowsProps.1, esNew, hRefNew, hEsNewLen.trans hLen, hCntNew, fun i ei hi hGetI => ?_⟩⟩
      by_cases hEq : i = slot
      · subst hEq
        obtain rfl := Option.some.inj (hGetI.symm.trans hGetNew)
        exact ⟨(by simp [eNew]), (fun h => by cases h), (fun _ => ⟨rfl, hTRowsProps.2.1⟩)⟩
      · rw [hOtherEs i hEq] at hGetI
        obtain ⟨hNL, hNm, hFr⟩ := hEntry i ei hi hGetI
        refine ⟨hNL, hNm, fun hF => ⟨(hFr hF).1, fun sock' hR' => ?_⟩⟩
        rw [hTRowsProps.2.2 i hEq] at hR'
        exact (hFr hF).2 sock' hR'
    have hRowOfErr : sockets.udp.UdpSockets.row_of udp usFinal h = ok (.Err ()) := by
      unfold sockets.udp.UdpSockets.row_of
      simp only [usFinal, lift, hRefNew, Std.bind_ok, core.slice.Slice.get, ← hSlotCast, hGetNew, eNew]
      simp [hNz.symm]
    have hUdpAtNone : sockets.SocketSet.udp_at tcp udp { ss with udp := usFinal } slot = ok none := by
      unfold sockets.SocketSet.udp_at sockets.udp.UdpSockets.handle_at
      simp only [usFinal, hRefNew, Std.bind_ok, core.slice.Slice.get, hGetNew, eNew]
      unfold sockets.row_u32
      simp only [lift, Std.bind_ok]
      split <;> simp [Std.bind_ok]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hInv', slot, es, esNew, eOld, eNew, hRef, hRefNew, hSlotCast,
      hGetOld, hGetNew, hNamedOld, hTagOld, rfl, rfl, rfl, hOtherEs, hTRowsProps.2.1, hRowOfErr,
      hUdpAtNone⟩

/-- Generation bump and stale-handle rejection on slot reuse: removing `h₁` and
subsequently re-allocating the same slot via `add_udp` produces a strictly newer
generation, a distinct nonzero tag `h₂.tag ≠ h₁.tag`, rejects stale `h₁`, and
resolves fresh `h₂` to the reused slot. -/
theorem socketSet_reuse_generation_rejects_stale
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss₀ ss₁ ss₂ : Socks} {h₁ h₂ : sockets.UdpHandle}
    (inv₀ : UdpSocketTableInv udp ss₀.udp) (hNz₁ : h₁.tag ≠ 0#u64)
    (hRem : sockets.SocketSet.remove_udp tcp udp ss₀ h₁ = ok (.Ok (), ss₁))
    (hAdd : sockets.SocketSet.add_udp tcp udp ss₁ = ok (.Ok h₂, ss₂))
    (hSameRow : h₂.row = h₁.row) :
    h₂.tag ≠ 0#u64 ∧
    h₂.tag ≠ h₁.tag ∧
    sockets.udp.UdpSockets.row_of udp ss₁.udp h₁ = ok (.Err ()) ∧
    sockets.udp.UdpSockets.row_of udp ss₂.udp h₁ = ok (.Err ()) ∧
    sockets.udp.UdpSockets.row_of udp ss₂.udp h₂ = ok (.Ok (UScalar.cast .Usize h₂.row)) := by
  obtain ⟨_, _, hSetEq, _, _, inv₁, slot₁, es₀, es₁, e₀, e₁, hRef₀, hRef₁, hCast₁, hGet₀, hGet₁,
    hNamed₀, hTag₁Eq, _, _, hGenEq₁, _, _, hStale₁, _⟩ :=
    socketSet_remove_udp_spec udpRows entriesLaw inv₀ hNz₁ hRem
  obtain ⟨_, _, _, inv₂, hNz₂, slot₂, es₁', es₂, e₁', e₂, hRef₁', hRef₂, hCast₂, hGet₁', hGet₂,
    _, _, hGenInc, hTag₂, hFresh₂, _⟩ :=
    socketSet_add_udp_spec entriesLaw inv₁ hAdd
  obtain rfl := Library.ok_inj (hRef₁.symm.trans hRef₁')
  have hSlotEq : slot₂ = slot₁ := by rw [hCast₂, hSameRow, ← hCast₁]
  subst hSlotEq
  obtain rfl := Option.some.inj (hGet₁.symm.trans hGet₁')
  obtain ⟨n₀, hn₀, es₀', hRef₀', hLen₀, _, hEntry₀⟩ := inv₀.count
  obtain rfl := Library.ok_inj (hRef₀.symm.trans hRef₀')
  have hSlotLt : slot₂.val < n₀.val := by
    rw [slice_getElem?_eq_val] at hGet₀
    rw [← hLen₀, Slice.length]
    exact (List.getElem?_eq_some_iff.mp hGet₀).1
  obtain ⟨_, hNamedSpec, _⟩ := hEntry₀ slot₂ e₀ hSlotLt hGet₀
  obtain ⟨_, hTag₀, _⟩ := hNamedSpec hNamed₀
  rw [hTag₁Eq] at hTag₀
  rw [hSetEq] at hTag₂
  have hGenNe : e₂.generation ≠ e₀.generation := by
    intro heq
    have hv := congrArg UScalar.val heq
    rw [hGenInc, hGenEq₁] at hv
    omega
  have hTagNe : h₂.tag ≠ h₁.tag := tag_of_inj hTag₂ hTag₀ hGenNe
  have hStale₂ : sockets.udp.UdpSockets.row_of udp ss₂.udp h₁ = ok (.Err ()) := by
    unfold sockets.udp.UdpSockets.row_of
    simp only [lift, hRef₂, Std.bind_ok, core.slice.Slice.get, ← hCast₁, hGet₂]
    obtain ⟨_, es2', e2', _, hR2', _, _, hG2', _, hT2'⟩ := (inv₂.row_of_nonzero_tag_iff hNz₂ slot₂).mp hFresh₂
    obtain rfl := Library.ok_inj (hRef₂.symm.trans hR2')
    obtain rfl := Option.some.inj (hGet₂.symm.trans hG2')
    rw [hT2']
    simp [hTagNe]
  exact ⟨hNz₂, hTagNe, hStale₁, hStale₂, hCast₂ ▸ hFresh₂⟩

end AddAndRemoveOperations

#print axioms socketSet_add_udp_spec
#print axioms socketSet_remove_udp_spec
#print axioms socketSet_reuse_generation_rejects_stale

end StackGlue.Poll
