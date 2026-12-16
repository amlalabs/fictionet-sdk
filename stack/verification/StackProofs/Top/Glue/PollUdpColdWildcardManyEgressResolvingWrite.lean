import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingTable
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendWait

/-! # Native `deferred`, `unsent` and `emit` on a table with lookups

Each call is followed on the table and on the same table with its lookups taken
off. `deferred` keeps every lookup. `unsent`, and `emit` of an IPv6 entry, leave
the chosen row waiting for nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem ColdWildcardLookup.clear_tx {U P : Type} (l : ColdWildcardLookup) (sock : Socket U P) :
    (l.clear sock).tx = sock.tx := by cases l <;> rfl

section ResolvingWrite

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

variable {mem : memory.Memory UM U P Rows Addr} {lookups : ColdWildcardLookups}

/-- The cleared table after one place was written on both. -/
private theorem UdpLookupsCleared.written {s p : UdpState} {i : Usize} {l : ColdWildcardLookup}
    {a b : Rows} {sock : Socket U P} (cleared : UdpLookupsCleared mem lookups s p)
    (countA : (uRowsWr mem).count a = (uRowsWr mem).count s.rows)
    (countB : (uRowsWr mem).count b = (uRowsWr mem).count p.rows)
    (rowA : (uRowsWr mem).row a i = ok (some sock)) (rowB : (uRowsWr mem).row b i = ok (some (l.clear sock)))
    (otherA : ∀ j, j ≠ i → (uRowsWr mem).row a j = (uRowsWr mem).row s.rows j)
    (otherB : ∀ j, j ≠ i → (uRowsWr mem).row b j = (uRowsWr mem).row p.rows j)
    (wait : l ≠ .none → sock.wait_v6 = l.native) :
    (uRowsWr mem).count b = (uRowsWr mem).count a ∧
    (∀ j, (uRowsWr mem).row b j = (do
      let place ← (uRowsWr mem).row a j
      ok (place.map (lookups.set i l j).clear))) ∧
    ∀ j sk, lookups.set i l j ≠ .none → (uRowsWr mem).row a j = ok (some sk) →
      sk.wait_v6 = (lookups.set i l j).native := by
  refine ⟨countB.trans (cleared.count.trans countA.symm), fun j => ?_, fun j sk some_ read => ?_⟩
  swap
  · by_cases eq : j = i
    · subst eq
      obtain rfl := Option.some.inj (Library.ok_inj (rowA.symm.trans read))
      rw [ColdWildcardLookups.set_same] at some_ ⊢
      exact wait some_
    · rw [ColdWildcardLookups.set_other l eq] at some_ ⊢
      exact cleared.waits j sk some_ ((otherA j eq).symm.trans read)
  by_cases eq : j = i
  · subst eq; rw [rowA, rowB]; simp
  · rw [otherA j eq, otherB j eq, cleared.row, ColdWildcardLookups.set_other l eq]

theorem udp_deferred_cleared (laws : RowsOk (uRowsWr mem)) {n : Usize} {s s' p : UdpState} {now : U64}
    (count : (uRowsWr mem).count s.rows = ok n) (inside : s.chosen.val < n.val)
    (live : ∃ sock, (uRowsWr mem).row s.rows s.chosen = ok (some sock))
    (cleared : UdpLookupsCleared mem lookups s p) (run : udpDeferred mem s now = ok s') :
    ∃ p', udpDeferred mem p now = ok p' ∧ UdpLookupsCleared mem lookups s' p' := by
  obtain ⟨rows, rfl⟩ : ∃ rows, p = { s with rows := rows } := ⟨_, cleared.frame⟩
  have countP := cleared.count.trans count
  obtain ⟨p', run'⟩ := udp_deferred_returns laws (s := { s with rows := rows }) (now := now) countP inside
  refine ⟨p', run', ?_⟩
  have a := udp_deferred_row_of_run laws count inside run
  have b := udp_deferred_row_of_run laws (s := { s with rows := rows }) countP inside run'
  obtain ⟨sock, here⟩ := live
  by_cases early : now < core.num.U64.MAX
  · obtain ⟨fa, ta, ra⟩ := a.marked early
    obtain ⟨fb, tb, rb⟩ := b.marked early
    have turn : p'.turn = s'.turn := UScalar.eq_of_val_eq (tb.trans ta.symm)
    obtain ⟨c, r, w0⟩ := cleared.written (i := s.chosen) (l := lookups s.chosen) (a := s'.rows) (b := p'.rows)
      (a.count.trans count.symm) (b.count.trans countP.symm) (ra sock here)
      (by rw [rb _ (cleared.fwd here)]; cases lookups s.chosen <;> rfl) a.other b.other
      fun some_ => cleared.waits _ sock some_ here
    have same_ : lookups.set s.chosen (lookups s.chosen) = lookups := Function.update_eq_self ..
    rw [same_] at w0
    refine ⟨?_, c, fun j => ?_, w0⟩
    · rw [turn] at fb
      rw [fa]
      exact fb
    · have := r j
      rwa [same_] at this
  · have fa := a.idle early
    have fb := b.idle early
    rw [fa, fb]
    exact ⟨rfl, cleared.count, cleared.row, cleared.waits⟩

/-- Native `refuse` of row `i`: it waits for nothing afterwards. -/
theorem udp_refuse_cleared (laws : RowsOk (uRowsWr mem)) {s s' : UdpState} {rows : Rows} {i : Usize}
    (cleared : UdpLookupsCleared mem lookups s { s with rows := rows }) (run : Udp.refuse mem s i = ok s') :
    s' = { s with rows := s'.rows } ∧
    ∃ rows', Udp.refuse mem { s with rows := rows } i = ok { s with rows := rows' } ∧
      UdpLookupsCleared mem (lookups.set i .none) s' { s with rows := rows' } := by
  unfold Udp.refuse at run ⊢
  obtain ⟨o, back, acc⟩ := laws.law.agree s.rows i
  obtain ⟨o', back', acc'⟩ := laws.law.agree rows i
  rw [acc.row_mut, Std.bind_ok, Std.uncurry_apply_pair] at run
  simp only [acc'.row_mut, Std.bind_ok, Std.uncurry_apply_pair]
  cases o with
  | none =>
    obtain rfl := Library.ok_inj ((cleared.none_fwd acc.row).symm.trans acc'.row)
    obtain rfl := Library.ok_inj run
    refine ⟨rfl, _, rfl, ?_⟩
    rw [laws.none_back _ _ _ acc.row_mut, laws.none_back _ _ _ acc'.row_mut]
    refine ⟨rfl, cleared.count, fun j => ?_, fun j sk some_ read => ?_⟩
    swap
    · by_cases eq : j = i
      · subst eq; exact (some_ (ColdWildcardLookups.set_same ..)).elim
      · rw [ColdWildcardLookups.set_other _ eq] at some_ ⊢; exact cleared.waits j sk some_ read
    by_cases eq : j = i
    · subst eq
      change (uRowsWr mem).row rows j = do let place ← (uRowsWr mem).row s.rows j; _
      rw [acc.row, acc'.row]; simp
    · rw [ColdWildcardLookups.set_other _ eq]; exact cleared.row j
  | some sock =>
    obtain rfl := Library.ok_inj ((cleared.fwd acc.row).symm.trans acc'.row)
    obtain ⟨tx, popped, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    simp only [ColdWildcardLookup.clear_tx, popped, Std.bind_ok]
    refine ⟨trivial, _, rfl, ?_⟩
    have w := laws.law.write _ _ _ _ acc.row_mut { sock with tx := tx, wait_v6 := .None }
    have w' := laws.law.write _ _ _ _ acc'.row_mut
      { (lookups i).clear sock with tx := tx, wait_v6 := .None }
    obtain ⟨c, r, w0⟩ := cleared.written (i := i) (l := .none) w.count w'.count
      (by simpa using w.rows i)
      (by
        have := w'.rows i
        rw [ite_eq_left rfl] at this
        rw [this]; cases lookups i <;> rfl)
      (fun j hj => by simpa [hj] using w.rows j) (fun j hj => by simpa [hj] using w'.rows j)
      fun h => (h rfl).elim
    exact ⟨rfl, c, r, w0⟩

theorem udp_unsent_cleared (laws : RowsOk (uRowsWr mem)) {s s' p : UdpState} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (cleared : UdpLookupsCleared mem lookups s p) (run : udpUnsent mem s now why = ok s') :
    ∃ p', udpUnsent mem p now why = ok p' ∧
      UdpLookupsCleared mem (lookups.set s.chosen .none) s' p' := by
  obtain ⟨rows, rfl⟩ : ∃ rows, p = { s with rows := rows } := ⟨_, cleared.frame⟩
  unfold udpUnsent Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run ⊢
  obtain ⟨left, refused, run⟩ := Library.bind_ok_inv run
  obtain ⟨next, added, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  have start : UdpLookupsCleared mem lookups { s with chosen := core.num.Usize.MAX }
      { s with rows := rows, chosen := core.num.Usize.MAX } := ⟨rfl, cleared.count, cleared.row, cleared.waits⟩
  obtain ⟨frame, rows', refused', after⟩ := udp_refuse_cleared laws start refused
  dsimp only at refused' ⊢
  rw [refused', Std.bind_ok, added, Std.bind_ok]
  refine ⟨_, rfl, ?_, after.count, after.row, after.waits⟩
  conv_rhs => rw [frame]

/-- Native `emit` of the chosen row when its first entry is a wildcard, which has
a lookup only if it is IPv6. -/
theorem udp_emit_cleared (laws : RowsOk (uRowsWr mem)) {s s' p : UdpState} {now : U64}
    {sock : Socket U P} {occ : ColdWildcardOccurrence} {check : SourceCheck} {m : Meta}
    {rest : List Meta} {met : Slice Meta} {pay out wire : Slice U8}
    (here : (uRowsWr mem).row s.rows s.chosen = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (queued : check = .Unchecked ∨ check = .Held) (entry : ColdWildcardEntryMatch occ check pay.val m)
    (size : out.length = 8 + occ.payload.length)
    (family : lookups s.chosen ≠ .none → occ.family = .v6)
    (cleared : UdpLookupsCleared mem lookups s p) (run : udpEmit mem s now out = ok (s', wire)) :
    ∃ p', udpEmit mem p now out = ok (p', wire) ∧
      UdpLookupsCleared mem (lookups.set s.chosen .none) s' p' := by
  obtain ⟨rows, rfl⟩ : ∃ rows, p = { s with rows := rows } := ⟨_, cleared.frame⟩
  obtain ⟨_, back, acc⟩ := laws.law.agree s.rows s.chosen
  obtain rfl := Library.ok_inj (acc.row.symm.trans here)
  obtain ⟨_, back', acc'⟩ := laws.law.agree rows s.chosen
  obtain rfl := Library.ok_inj (acc'.row.symm.trans (cleared.fwd here))
  have front := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have boots : ∀ (t : Rows) (sk : Socket U P), sk.tx = sock.tx → (uRowsWr mem).row t s.chosen = ok (some sk) →
      Udp.first_boots mem { s with rows := t, chosen := core.num.Usize.MAX } s.chosen = ok false := by
    intro t sk sameTx row
    have first : Udp.first mem { s with rows := t, chosen := core.num.Usize.MAX } s.chosen = ok (some m) :=
      (first_effect mem _ _ _).mpr (.socket row (by rw [sameTx]; exact front))
    unfold Udp.first_boots; rw [first]; simp only [Std.bind_ok]
    exact boots_false_of mem _ m (coldWildcard_not_bootstrap_unspecified (mem := mem) s.bootstrap entry queued)
  have bootsS := boots s.rows sock rfl here
  have bootsP := boots rows _ ((lookups s.chosen).clear_tx sock) acc'.row
  have resolves : resolved m.local s.source4 s.source6 =
      ok (coldWildcardResolvedAddr occ.family s.source4 s.source6) := by
    rw [entry.localEq]; exact coldWildcard_resolved_eq _ _ _
  unfold udpEmit Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at run ⊢
  simp only [bootsS, acc.row_mut, front, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
    entry.entryEq, resolves] at run
  simp only [bootsP, acc'.row_mut, ColdWildcardLookup.clear_tx, front, Std.bind_ok, Std.uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte, entry.entryEq, resolves]
  obtain ⟨len, sum, run⟩ := Library.bind_ok_inv run
  rw [sum, Std.bind_ok]
  have whole : (Slice.len out != len) = false := by
    have added := UScalar.add_equiv HEADER m.len
    rw [sum] at added
    have lenVal := added.2.1
    rw [UdpLayerSend.header_val, entry.lenEq] at lenVal
    rw [bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (by rw [slice_len_val, size, lenVal])
  simp only [whole, Bool.false_eq_true, ↓reduceIte] at run ⊢
  obtain ⟨data, read, run⟩ := Library.bind_ok_inv run
  rw [read, Std.bind_ok]
  have finish : ∀ (tx' : Queue U P) (next : Usize) (wv : WaitV6),
      UdpLookupsCleared mem (lookups.set s.chosen .none)
        { s with rows := back (some { sock with wait_v6 := wv, tx := tx' }), turn := next,
                 chosen := core.num.Usize.MAX }
        { s with rows := back' (some { (lookups s.chosen).clear sock with wait_v6 := wv, tx := tx' }),
                 turn := next, chosen := core.num.Usize.MAX } := by
    intro tx' next wv
    have w := laws.law.write _ _ _ _ acc.row_mut { sock with wait_v6 := wv, tx := tx' }
    have w' := laws.law.write _ _ _ _ acc'.row_mut
      { (lookups s.chosen).clear sock with wait_v6 := wv, tx := tx' }
    obtain ⟨c, r, w0⟩ := cleared.written (i := s.chosen) (l := .none) w.count w'.count
      (by simpa using w.rows s.chosen)
      (by
        have := w'.rows s.chosen
        rw [ite_eq_left rfl] at this
        rw [this]; cases lookups s.chosen <;> rfl)
      (fun j hj => by simpa [hj] using w.rows j) (fun j hj => by simpa [hj] using w'.rows j)
      fun h => (h rfl).elim
    exact ⟨rfl, c, r, w0⟩
  have remote := occ.remoteOk
  rw [← entry.remoteEq] at remote
  cases fam : occ.family with
  | v4 =>
    have idle : lookups s.chosen = .none := by
      by_contra some_; rw [family some_] at fam; cases fam
    obtain ⟨_, dst, _⟩ := (fam ▸ remote : coldWildcardFamilyMatches .v4 m.remote)
    simp only [fam, coldWildcardResolvedAddr, dst, Std.bind_ok, Std.uncurry_apply_pair] at run ⊢
    obtain ⟨out1, written, run⟩ := Library.bind_ok_inv run
    obtain ⟨tx', popped, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, added, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    rw [written, Std.bind_ok, popped, Std.bind_ok, added, Std.bind_ok]
    have last := finish tx' next sock.wait_v6
    rw [idle] at last ⊢
    exact ⟨_, rfl, last⟩
  | v6 =>
    obtain ⟨_, dst, _⟩ := (fam ▸ remote : coldWildcardFamilyMatches .v6 m.remote)
    simp only [fam, coldWildcardResolvedAddr, dst, Std.bind_ok, Std.uncurry_apply_pair] at run ⊢
    obtain ⟨out1, written, run⟩ := Library.bind_ok_inv run
    obtain ⟨tx', popped, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, added, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    rw [written, Std.bind_ok, popped, Std.bind_ok, added, Std.bind_ok]
    exact ⟨_, rfl, finish tx' next .None⟩

end ResolvingWrite

#print axioms udp_deferred_cleared
#print axioms udp_unsent_cleared
#print axioms udp_emit_cleared

end StackGlue.Poll
