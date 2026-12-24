import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Tx.Memory
import StackProofs.Effect.Stack.DrainNotice
import IpLayer.Effect.Host.Add4
import IpLayer.Effect.Host.Add6
import FictionetStack.Groups.Stack_configure_loop0
import FictionetLayerIp.Groups.Ip_apply6
import Library

/-! The stack's host has four places for the addresses of each family, and the
native calls that add an address never count past them. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A count below the four places is at most four after one more. -/
private theorem place_next {α : Type} {places : Slice α} {held count : Usize} {other : Bool}
    (length : places.length = (4#usize : Usize).val)
    (room : ¬ (decide (held ≥ Slice.len places) || other) = true)
    (counted : held + 1#usize = ok count) : count.val ≤ 4 := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at room
  have below : held.val < 4 := by
    have := room.1
    have : (Slice.len places).val = 4 := by rw [Slice.len_val]; exact length
    scalar_tac
  obtain ⟨found, added, value⟩ := ok_of_spec (Usize.add_spec (x := held) (y := 1#usize) (by scalar_tac))
  rw [Library.ok_inj (counted.symm.trans added), value]
  exact below

theorem native_add4_fits {host after : StackDifftest.StackHost R MB} {cidr : Cidr4} {added : Bool}
    (fits : host.v4_len.val ≤ 4) (run : Host.add4 (ipMem R MB) host cidr = ok (added, after)) :
    after.v4_len.val ≤ 4 ∧ after.v6_len = host.v6_len := by
  rw [IpEffect.add4_eq] at run
  obtain ⟨⟨places, back⟩, view, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, read, _, length, -⟩ :=
    ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec host.v4)
  have same : places = found.1 := congrArg Prod.fst (Library.ok_inj (view.symm.trans read))
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · cases (Library.ok_pair_inj run).2; exact ⟨fits, rfl⟩
  · rename_i room
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    have next := place_next (by rw [same]; exact length) room counted
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · cases (Library.ok_pair_inj run).2; exact ⟨next, rfl⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2; exact ⟨fits, rfl⟩

theorem native_add6_fits {host after : StackDifftest.StackHost R MB} {cidr : Cidr6} {added : Bool}
    (fits : host.v6_len.val ≤ 4) (run : Host.add6 (ipMem R MB) host cidr = ok (added, after)) :
    after.v6_len.val ≤ 4 := by
  rw [IpEffect.add6_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨places, back⟩, view, run⟩ := Library.bind_ok_inv run
    obtain ⟨found, read, _, length, -⟩ :=
      ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec host.v6)
    have same : places = found.1 := congrArg Prod.fst (Library.ok_inj (view.symm.trans read))
    simp only [Std.uncurry_apply_pair] at run
    split at run
    · cases (Library.ok_pair_inj run).2; exact fits
    · rename_i room
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
      have next := place_next (by rw [same]; exact length) room counted
      cases (Library.ok_pair_inj run).2; exact next
  · cases (Library.ok_pair_inj run).2; exact fits

private theorem cursor_next {cursor stop next : Usize} (active : cursor < stop)
    (stepped : cursor + 1#usize = ok next) : stop.val - next.val < stop.val - cursor.val := by
  have below : cursor.val < stop.val := active
  obtain ⟨found, added, value⟩ := ok_of_spec
    (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
  rw [Library.ok_inj (stepped.symm.trans added), value]
  change stop.val - (cursor.val + 1) < _
  omega

private theorem hold6_loop_fits (deprecated : Bool) :
    ∀ (fuel : Nat) (host : StackDifftest.StackHost R MB) (cursor : Usize) {out : _},
      host.six.len.val - cursor.val ≤ fuel → host.v6_len.val ≤ 4 →
      Host.hold6_loop (ipMem R MB) host deprecated cursor = ok out → out.2.2.2.2.1.val ≤ 4 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro host cursor out enough fits run
    rw [Host.hold6_loop] at run
    split at run
    · rename_i active
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, selected, run⟩ := Library.bind_ok_inv run
      obtain ⟨nextCursor, stepped, run⟩ := Library.bind_ok_inv run
      have kept : next.six = host.six ∧ next.v6_len.val ≤ 4 := by
        split at selected
        · obtain ⟨cidr, _, selected⟩ := Library.bind_ok_inv selected
          obtain ⟨⟨_, _⟩, add, selected⟩ := Library.bind_ok_inv selected
          obtain rfl := Library.ok_inj selected
          obtain ⟨_, _, _, shape⟩ := StackDifftest.add6_shape host cidr
          exact ⟨by rw [(Library.ok_pair_inj (add.symm.trans shape)).2], native_add6_fits fits add⟩
        · obtain rfl := Library.ok_inj selected
          exact ⟨rfl, fits⟩
      have less := cursor_next active stepped
      exact ih _ (Nat.lt_of_lt_of_le (by rw [kept.1]; exact less) enough) next nextCursor
        (Nat.le_refl _) kept.2 run
    · cases Library.ok_inj run
      exact fits

theorem native_hold6_fits {host after : StackDifftest.StackHost R MB} {deprecated : Bool}
    (fits : host.v6_len.val ≤ 4) (run : Host.hold6 (ipMem R MB) host deprecated = ok after) :
    after.v6_len.val ≤ 4 := by
  unfold Host.hold6 at run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  have kept := hold6_loop_fits deprecated _ host 0#usize (Nat.le_refl _) fits loop
  rw [← Library.ok_inj run]
  exact kept

private theorem configure_loop1_fits (addresses : Array Cidr4 8#usize) (len : Usize) :
    ∀ (fuel : Nat) (host : StackDifftest.StackHost R MB) (link : _) (broadcasts : Array U32 4#usize)
      (broadcastCount cursor : Usize) {out : _}, len.val - cursor.val ≤ fuel → host.v4_len.val ≤ 4 →
      Stack.configure_loop1 addresses len host link broadcasts broadcastCount cursor = ok out →
      out.1.v4_len.val ≤ 4 ∧ out.1.v6_len = host.v6_len := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro host link broadcasts broadcastCount cursor out enough fits run
    rw [Stack.configure_loop1] at run
    split at run
    · rename_i active
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨added, afterAdd⟩, addedRun, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨after, broadcastNext, countNext, _⟩, prepared, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨linkNext, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, increment, run⟩ := Library.bind_ok_inv run
      have same : after = afterAdd := by
        cases added
        · exact (congrArg Prod.fst (Library.ok_inj prepared)).symm
        · simp only [↓reduceIte] at prepared
          obtain ⟨⟨assembled, _, _⟩, assembledRun, prepared⟩ := Library.bind_ok_inv prepared
          have reads : assembled = afterAdd := by
            split at assembledRun
            · obtain ⟨_, _, assembledRun⟩ := Library.bind_ok_inv assembledRun
              obtain ⟨⟨_, _⟩, _, assembledRun⟩ := Library.bind_ok_inv assembledRun
              exact (congrArg Prod.fst (Library.ok_inj assembledRun)).symm
            · exact (congrArg Prod.fst (Library.ok_inj assembledRun)).symm
          rw [← reads]
          exact (congrArg Prod.fst (Library.ok_inj prepared)).symm
      have kept := native_add4_fits fits addedRun
      rw [← same] at kept
      have rest := ih _ (Nat.lt_of_lt_of_le (cursor_next active increment) enough) after linkNext
        broadcastNext countNext next (Nat.le_refl _) kept.1 run
      exact ⟨rest.1, rest.2.trans kept.2⟩
    · cases Library.ok_inj run
      exact ⟨fits, rfl⟩

/-- The loop of `configure` that adds the IPv4 addresses. The count of the IPv6 ones stays. -/
theorem native_configure_loop1_fits {addresses : Array Cidr4 8#usize} {len : Usize}
    {host : StackDifftest.StackHost R MB} {link : _} {broadcasts : Array U32 4#usize}
    {broadcastCount cursor : Usize} {out : _} (fits : host.v4_len.val ≤ 4)
    (run : Stack.configure_loop1 addresses len host link broadcasts broadcastCount cursor = ok out) :
    out.1.v4_len.val ≤ 4 ∧ out.1.v6_len = host.v6_len :=
  configure_loop1_fits addresses len _ host link broadcasts broadcastCount cursor (Nat.le_refl _) fits run

#print axioms native_configure_loop1_fits
#print axioms native_hold6_fits

end StackGlue.Poll
