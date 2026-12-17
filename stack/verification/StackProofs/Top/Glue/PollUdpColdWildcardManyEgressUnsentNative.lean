import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop
import StackProofs.Top.Glue.PollUdpRetainedSourceHead

/-! # Native `Udp.unsent` and `Udp.deferred` on a cold wildcard at the head of its row

Read back from the native runs and the chosen row; no table relation is used.
`unsent` takes the entry off its queue and keeps IP's answer in the one
`send_error` slot. `deferred` leaves every queue as it was and marks the row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardEgressUnsentNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsUn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What native `unsent` did with `occ`, the first entry of its row: `s'` is `s`
without that entry, and the report slot holds `why` for its row. -/
structure ColdWildcardUnsent (mem : memory.Memory UM U P Rows Addr) (s s' : UdpState)
    (occ : ColdWildcardOccurrence) (why : fictionet_interface_datagrams.SendRefusal) : Prop where
  frame : s' = { s with
    rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX,
    send_error := some why, send_error_at := occ.slot }
  turn : s'.turn.val = occ.slot.val + 1
  count : (uRowsUn mem).count s'.rows = (uRowsUn mem).count s.rows
  /-- The entry left; those behind it keep their order, fields and octets. -/
  row : ∃ sock tx' m rest met check, ∃ pay : Slice U8,
    (uRowsUn mem).row s.rows occ.slot = ok (some sock) ∧
    (uRowsUn mem).row s'.rows occ.slot = ok (some { sock with tx := tx' }) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    ColdWildcardEntryMatch occ check pay.val m ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' rest met pay
  other : ∀ j, j ≠ occ.slot → (uRowsUn mem).row s'.rows j = (uRowsUn mem).row s.rows j

/-- What native `deferred` at `now` did with the chosen row `i`, one of `n`. At
the largest time native code only forgets the choice. -/
structure UdpDeferredRow (mem : memory.Memory UM U P Rows Addr) (n : Usize) (s s' : UdpState)
    (now : U64) (i : Usize) : Prop where
  count : (uRowsUn mem).count s'.rows = ok n
  other : ∀ j, j ≠ i → (uRowsUn mem).row s'.rows j = (uRowsUn mem).row s.rows j
  marked : now < core.num.U64.MAX →
    s' = { s with rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX, deferred_at := now } ∧
    s'.turn.val = (if i.val + 1 < n.val then i.val + 1 else 0) ∧
    ∀ sock, (uRowsUn mem).row s.rows i = ok (some sock) →
      (uRowsUn mem).row s'.rows i = ok (some { sock with deferred := true })
  idle : ¬ now < core.num.U64.MAX → s' = { s with chosen := core.num.Usize.MAX }

theorem coldWildcard_unsent_head_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsUn mem)) {s s' : UdpState} {now : U64}
    {occ : ColdWildcardOccurrence} {check : SourceCheck} {sock : Socket U P} {m : Meta}
    {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    {why : fictionet_interface_datagrams.SendRefusal}
    (hRow : (uRowsUn mem).row s.rows occ.slot = ok (some sock)) (wait : sock.wait_v6 = .None)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (entry : ColdWildcardEntryMatch occ check pay.val m) (chosen : s.chosen = occ.slot)
    (run : udpUnsent mem s now why = ok s') : ColdWildcardUnsent mem s s' occ why := by
  unfold udpUnsent Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run
  rw [chosen] at run
  obtain ⟨left, refused, run⟩ := Library.bind_ok_inv run
  obtain ⟨next, hNext, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨tx', taken⟩ := refuse_takes_head laws (s := { s with chosen := core.num.Usize.MAX }) hRow view refused
  have frame := taken.frame
  exact
    { frame := by conv_lhs => rw [frame]
      turn := by
        have h := UScalar.add_equiv occ.slot 1#usize
        rw [hNext] at h
        simpa using h.2.1
      count := taken.count
      row := ⟨sock, tx', m, rest, met, check, pay, hRow, by have r := taken.rowAt; rw [← wait] at r; exact r, view, entry, taken.view⟩
      other := taken.rowOther }

theorem udp_deferred_row_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsUn mem)) {n : Usize} {s s' : UdpState} {now : U64}
    (count : (uRowsUn mem).count s.rows = ok n) (inside : s.chosen.val < n.val)
    (run : udpDeferred mem s now = ok s') : UdpDeferredRow mem n s s' now s.chosen := by
  unfold udpDeferred Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    Udp.deferred_chosen at run
  rw [count, Std.bind_ok] at run
  have inside' : s.chosen < n := inside
  by_cases early : now < core.num.U64.MAX
  · simp only [inside', early, decide_true, Bool.and_self, ↓reduceIte] at run
    obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, hRead, hMut'⟩ := laws.law.agree s.rows s.chosen
    cases (Library.ok_pair_inj (hMut'.symm.trans hMut)).1
    obtain ⟨rows', hRows, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, hNext, run⟩ := Library.bind_ok_inv run
    have nextVal : next.val = s.chosen.val + 1 := by
      have h := UScalar.add_equiv s.chosen 1#usize
      rw [hNext] at h
      simpa using h.2.1
    have written : (uRowsUn mem).count rows' = ok n ∧
        (∀ j, j ≠ s.chosen → (uRowsUn mem).row rows' j = (uRowsUn mem).row s.rows j) ∧
        ∀ sock, (uRowsUn mem).row s.rows s.chosen = ok (some sock) →
          (uRowsUn mem).row rows' s.chosen = ok (some { sock with deferred := true }) := by
      cases o with
      | none =>
        cases Library.ok_inj hRows
        rw [laws.none_back _ _ _ hMut]
        exact ⟨count, fun _ _ => rfl, fun _ h => by rw [hRead] at h; cases Library.ok_inj h⟩
      | some sock =>
        cases Library.ok_inj hRows
        have w := laws.law.write s.rows s.chosen sock back hMut { sock with deferred := true }
        refine ⟨w.count.trans count, fun j hj => by simpa [hj] using w.rows j, fun old h => ?_⟩
        obtain rfl := Option.some.inj (Library.ok_inj (hRead.symm.trans h))
        simpa using w.rows s.chosen
    by_cases more : next < n
    · rw [ite_eq_left more] at run
      cases Library.ok_inj run
      have : next.val < n.val := more
      exact ⟨written.1, written.2.1, fun _ => ⟨rfl, by rw [ite_eq_left (by omega)]; exact nextVal, written.2.2⟩,
        fun h => (h early).elim⟩
    · rw [ite_eq_right more] at run
      cases Library.ok_inj run
      have : ¬ next.val < n.val := more
      exact ⟨written.1, written.2.1, fun _ => ⟨rfl, by rw [ite_eq_right (by omega)]; rfl, written.2.2⟩,
        fun h => (h early).elim⟩
  · simp only [early, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨count, fun _ _ => rfl, fun h => (early h).elim, fun _ => rfl⟩

end ColdWildcardEgressUnsentNative

#print axioms coldWildcard_unsent_head_of_run
#print axioms udp_deferred_row_of_run

end StackGlue.Poll
