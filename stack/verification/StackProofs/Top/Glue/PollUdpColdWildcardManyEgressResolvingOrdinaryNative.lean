import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingSelect
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingWrite

/-! # Native `emit` and `waiting_for_v6` on a row with no wildcard lookup

Each call is followed on the table and on the same table with its lookups taken
off. The chosen row is the same in both, so the calls do the same there, and
every other row keeps its lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingOrdinaryNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

variable {mem : memory.Memory UM U P Rows Addr} {lookups : ColdWildcardLookups}

/-- The same change to row `i`, which has no lookup, on both tables. -/
theorem UdpLookupsCleared.put_row {s p s' p' : UdpState} {i : Usize} {o : Option (Socket U P)}
    (cleared : UdpLookupsCleared mem lookups s p) (idle : lookups i = .none)
    (frame : p' = { s' with rows := p'.rows })
    (countS : (uRowsOn mem).count s'.rows = (uRowsOn mem).count s.rows)
    (countP : (uRowsOn mem).count p'.rows = (uRowsOn mem).count p.rows)
    (rowS : (uRowsOn mem).row s'.rows i = ok o) (rowP : (uRowsOn mem).row p'.rows i = ok o)
    (otherS : ∀ j, j ≠ i → (uRowsOn mem).row s'.rows j = (uRowsOn mem).row s.rows j)
    (otherP : ∀ j, j ≠ i → (uRowsOn mem).row p'.rows j = (uRowsOn mem).row p.rows j) :
    UdpLookupsCleared mem lookups s' p' := by
  refine ⟨frame, countP.trans (cleared.count.trans countS.symm), fun j => ?_, fun j sk some_ read => ?_⟩
  · by_cases eq : j = i
    · subst eq; rw [rowS, rowP, idle]; cases o <;> simp [ColdWildcardLookup.clear]
    · rw [otherS j eq, otherP j eq, cleared.row]
  · have eq : j ≠ i := fun h => some_ (h ▸ idle)
    exact cleared.waits j sk some_ ((otherS j eq).symm.trans read)

theorem udp_waiting_cleared (laws : RowsOk (uRowsOn mem)) {s s' p : UdpState} {hop : U128}
    (idle : lookups s.chosen = .none) (cleared : UdpLookupsCleared mem lookups s p)
    (run : udpWaitingV6 mem s hop = ok s') :
    (∃ p', udpWaitingV6 mem p hop = ok p' ∧ UdpLookupsCleared mem lookups s' p') ∧
    s'.chosen = s.chosen ∧ (uRowsOn mem).count s'.rows = (uRowsOn mem).count s.rows ∧
    ((∃ sock, (uRowsOn mem).row s.rows s.chosen = ok (some sock)) →
      ∃ sock, (uRowsOn mem).row s'.rows s.chosen = ok (some sock)) := by
  obtain ⟨rows, rfl⟩ : ∃ rows, p = { s with rows := rows } := ⟨_, cleared.frame⟩
  have same_ := cleared.same_row laws idle
  obtain ⟨_, again, effect⟩ := waiting_for_v6_effect mem laws s hop
  rw [Library.ok_inj (again.symm.trans run)] at effect
  obtain ⟨p', runP, effectP⟩ := waiting_for_v6_effect mem laws { s with rows := rows } hop
  refine ⟨⟨p', runP, ?_⟩, ?_⟩
  swap
  · obtain ⟨rfl, _⟩ | ⟨sock, _, fields, count, reads⟩ := effect
    · exact ⟨rfl, rfl, id⟩
    · exact ⟨by rw [fields], count, fun _ => ⟨_, (reads _).trans (ite_eq_left rfl)⟩⟩
  dsimp only at effectP same_
  obtain ⟨rfl, absent⟩ | ⟨sock, row, fields, count, reads⟩ := effect <;>
    obtain ⟨rfl, absentP⟩ | ⟨sockP, rowP, fieldsP, countP, readsP⟩ := effectP
  · exact cleared
  · rw [same_, absent] at rowP; cases Library.ok_inj rowP
  · rw [same_, row] at absentP; cases Library.ok_inj absentP
  · obtain rfl := Option.some.inj (Library.ok_inj (rowP.symm.trans (same_.trans row)))
    refine cleared.put_row idle ?_ count countP ((reads _).trans (ite_eq_left rfl))
      ((readsP _).trans (ite_eq_left rfl)) (fun j hj => (reads j).trans (ite_eq_right hj))
      fun j hj => (readsP j).trans (ite_eq_right hj)
    rw [fields]; exact fieldsP

theorem udp_emit_idle_cleared (laws : RowsOk (uRowsOn mem)) {s s' p : UdpState} {now : U64}
    {out wire : Slice U8} (idle : lookups s.chosen = .none) (cleared : UdpLookupsCleared mem lookups s p)
    (run : udpEmit mem s now out = ok (s', wire)) :
    ∃ p', udpEmit mem p now out = ok (p', wire) ∧ UdpLookupsCleared mem lookups s' p' := by
  obtain ⟨rows, rfl⟩ : ∃ rows, p = { s with rows := rows } := ⟨_, cleared.frame⟩
  obtain ⟨o, back, acc⟩ := laws.law.agree s.rows s.chosen
  obtain ⟨o', back', acc'⟩ := laws.law.agree rows s.chosen
  obtain rfl : o' = o := Library.ok_inj (acc'.row.symm.trans ((cleared.same_row laws idle).trans acc.row))
  have same_ := (cleared.sameButWaits laws).1
  have boots : Udp.first_boots mem { s with rows := rows, chosen := core.num.Usize.MAX } s.chosen =
      Udp.first_boots mem { s with chosen := core.num.Usize.MAX } s.chosen := by
    have first := udp_first_waits same_ { s with chosen := core.num.Usize.MAX } s.chosen
    have asks := udp_boots_waits same_ { s with chosen := core.num.Usize.MAX }
    dsimp only at first asks
    unfold Udp.first_boots
    rw [first]
    simp only [asks]
  -- Writing the same row back on both tables.
  have put : ∀ (new : Option (Socket U P)) (t : Usize), (o' = none → new = none) →
      (new = none → o' = none) →
      UdpLookupsCleared mem lookups { s with rows := back new, turn := t, chosen := core.num.Usize.MAX }
        { s with rows := back' new, turn := t, chosen := core.num.Usize.MAX } := by
    intro new t h1 h2
    cases o' with
    | none =>
      obtain rfl := h1 rfl
      rw [laws.none_back _ _ _ acc.row_mut, laws.none_back _ _ _ acc'.row_mut]
      exact ⟨rfl, cleared.count, cleared.row, cleared.waits⟩
    | some sock =>
      cases new with
      | none => cases h2 rfl
      | some new =>
        have w := laws.law.write _ _ _ _ acc.row_mut new
        have w' := laws.law.write _ _ _ _ acc'.row_mut new
        exact cleared.put_row idle rfl w.count w'.count (by simpa using w.rows s.chosen)
          (by simpa using w'.rows s.chosen) (fun j hj => by simpa [hj] using w.rows j)
          fun j hj => by simpa [hj] using w'.rows j
  unfold udpEmit Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at run ⊢
  dsimp only at run ⊢
  rw [boots]
  obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
  rw [hb, Std.bind_ok]
  rw [acc.row_mut, Std.bind_ok, Std.uncurry_apply_pair] at run
  rw [acc'.row_mut, Std.bind_ok, Std.uncurry_apply_pair]
  cases o' with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨_, rfl, put none _ (fun _ => rfl) fun _ => rfl⟩
  | some sock =>
    have put := fun new t => put (some new) t (fun h => by cases h) fun h => by cases h
    dsimp only at run ⊢
    obtain ⟨front, hf, run⟩ := Library.bind_ok_inv run
    rw [hf, Std.bind_ok]
    cases front with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨_, rfl, put _ _⟩
    | some m =>
      dsimp only at run ⊢
      obtain ⟨len, hl, run⟩ := Library.bind_ok_inv run
      rw [hl, Std.bind_ok]
      split at run
      · rename_i short
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        rw [ite_eq_left short]
        exact ⟨_, rfl, put _ _⟩
      · rename_i whole
        rw [ite_eq_right whole]
        obtain ⟨port, hp, run⟩ := Library.bind_ok_inv run
        rw [hp, Std.bind_ok]
        obtain ⟨local_, hlo, run⟩ := Library.bind_ok_inv run
        rw [hlo, Std.bind_ok]
        obtain ⟨data, hd, run⟩ := Library.bind_ok_inv run
        rw [hd, Std.bind_ok]
        obtain ⟨⟨wait, addresses⟩, ha, run⟩ := Library.bind_ok_inv run
        rw [ha, Std.bind_ok]
        simp only [Std.uncurry_apply_pair] at run ⊢
        obtain ⟨out1, ho, run⟩ := Library.bind_ok_inv run
        rw [ho, Std.bind_ok]
        obtain ⟨tx, hx, run⟩ := Library.bind_ok_inv run
        rw [hx, Std.bind_ok]
        obtain ⟨next, hn, run⟩ := Library.bind_ok_inv run
        rw [hn, Std.bind_ok]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact ⟨_, rfl, put _ _⟩

end ResolvingOrdinaryNative

#print axioms udp_waiting_cleared
#print axioms udp_emit_idle_cleared

end StackGlue.Poll
