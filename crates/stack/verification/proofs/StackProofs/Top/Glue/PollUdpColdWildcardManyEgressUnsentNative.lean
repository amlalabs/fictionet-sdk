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

/-- What native `deferred` at `now` did with the chosen row `i`, one of `n`. At
the largest time native code only forgets the choice. -/
structure UdpDeferredRow (mem : memory.Memory UM U P Rows Addr) (n : Usize) (s s' : UdpState)
    (now : U64) (i : Usize) : Prop where
  count : (uRowsUn mem).count s'.rows = ok n
  other : ∀ j, j ≠ i → (uRowsUn mem).row s'.rows j = (uRowsUn mem).row s.rows j
  marked : now < core.num.U64.MAX →
    s' = { s with rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX, deferred_at := now } ∧
    s'.turn = s.turn ∧
    ∀ sock, (uRowsUn mem).row s.rows i = ok (some sock) →
      (uRowsUn mem).row s'.rows i = ok (some { sock with deferred := true })
  idle : ¬ now < core.num.U64.MAX → s' = { s with chosen := core.num.Usize.MAX }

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
    cases o with
    | none =>
      cases Library.ok_inj run
      rw [laws.none_back _ _ _ hMut]
      exact ⟨count, fun _ _ => rfl,
        fun _ => ⟨rfl, rfl, fun _ h => by rw [hRead] at h; cases Library.ok_inj h⟩, fun h => (h early).elim⟩
    | some sock =>
      cases Library.ok_inj run
      have w := laws.law.write s.rows s.chosen sock back hMut { sock with deferred := true }
      refine ⟨w.count.trans count, fun j hj => by simpa [hj] using w.rows j,
        fun _ => ⟨rfl, rfl, fun old h => ?_⟩, fun h => (h early).elim⟩
      obtain rfl := Option.some.inj (Library.ok_inj (hRead.symm.trans h))
      simpa using w.rows s.chosen
  · simp only [early, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨count, fun _ _ => rfl, fun h => (early h).elim, fun _ => rfl⟩

end ColdWildcardEgressUnsentNative

#print axioms udp_deferred_row_of_run

end StackGlue.Poll
