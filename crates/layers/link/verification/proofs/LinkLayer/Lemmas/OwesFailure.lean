import LinkLayer.Lemmas.Arp.Ring
import FictionetLayerLink.Groups.Link_owes_failure_loop

/-! # `Link::owes_failure`, the one place proofs read it

It says whether IP is still owed the failure of a lookup of `hop`. No lookup of a hop starts
while it is, so a failure on its way to IP is always that of the last lookup.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerOwesFailure

variable {lm : _root_.Link.Calls.LinkMemory}

/-- From place `k` on, the loop finds the hop's failure when a notice there reads as it. -/
private theorem loop_spec (s : lm.State) (hop : fictionet_core.addresses.Address)
    (start : s.owed_up_start.val < s.owed_up.val.length) (len : s.owed_up_len.val ≤ s.owed_up.val.length) :
    ∀ (left : Nat) (k : Usize), s.owed_up_len.val - k.val = left →
      ∃ owes, Link.owes_failure_loop s.owed_up_start s.owed_up_len hop s.owed_up.to_slice k = ok owes ∧
        (owes = true ↔ ∃ j, k.val ≤ j ∧ j < s.owed_up_len.val ∧
          ∃ silent, readOwedUp (s.owed_up.val.getD ((s.owed_up_start.val + j) % s.owed_up.val.length) default) =
            .unreachable (readAddress hop) silent) := by
  intro left
  induction left with
  | zero =>
    intro k done
    rw [Link.owes_failure_loop, ite_eq_right (by scalar_tac)]
    exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff]; rintro ⟨j, _, _, _⟩; omega⟩
  | succ left ih =>
    intro k more
    have size : (Slice.len s.owed_up.to_slice).val = s.owed_up.val.length := up_slice_len _
    obtain ⟨place, ringAt, placeVal⟩ := ring_at_spec s.owed_up_start k (Slice.len s.owed_up.to_slice)
      (by omega) (by omega)
    rw [size] at placeVal
    have inside : place.val < s.owed_up.val.length := placeVal ▸ Nat.mod_lt _ (by omega)
    obtain ⟨item, read, itemVal⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s.owed_up.to_slice place (by simpa [Slice.length] using inside))
    have here : s.owed_up.val.getD ((s.owed_up_start.val + k.val) % s.owed_up.val.length) default = item := by
      rw [← placeVal, itemVal, List.getD_eq_getElem _ _ inside]
      simp only [up_slice_val]
    obtain ⟨next, nextRun, nextVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    obtain ⟨later, laterRun, laterIff⟩ := ih next (by simp at nextVal; omega)
    have step {test : Result Bool} {same : Bool} (tested : test = ok same)
        (reads : same = true ↔ ∃ silent, readOwedUp item = .unreachable (readAddress hop) silent) :
        ∃ owes, (do
            let same ← test
            if same then ok true
            else do
              let k1 ← k + 1#usize
              Link.owes_failure_loop s.owed_up_start s.owed_up_len hop s.owed_up.to_slice k1) = ok owes ∧
          (owes = true ↔ ∃ j, k.val ≤ j ∧ j < s.owed_up_len.val ∧
            ∃ silent, readOwedUp (s.owed_up.val.getD ((s.owed_up_start.val + j) % s.owed_up.val.length) default) =
              .unreachable (readAddress hop) silent) := by
      rw [tested, Std.bind_ok]
      cases same with
      | true => exact ⟨true, rfl, iff_of_true rfl ⟨k.val, le_refl _, by omega, here ▸ reads.mp rfl⟩⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true, nextRun, Std.bind_ok]
        refine ⟨later, laterRun, laterIff.trans ⟨fun ⟨j, from_, rest⟩ => ⟨j, by simp at nextVal; omega, rest⟩,
          fun ⟨j, from_, inRing, eq⟩ => ⟨j, ?_, inRing, eq⟩⟩⟩
        have other : j ≠ k.val := by
          rintro rfl
          exact Bool.false_ne_true (reads.mpr (here ▸ eq))
        simp at nextVal
        omega
    rw [Link.owes_failure_loop, ite_eq_left (by scalar_tac)]
    dsimp only
    rw [ringAt, Std.bind_ok, read, Std.bind_ok]
    cases item with
    | Address _ | Parameters _ => cases hop <;> exact step rfl (by simp [readOwedUp])
    | Unreachable failed | NoSource failed | GivenUp failed =>
      cases hop with
      | V4 a =>
        refine step rfl (iff_of_false Bool.false_ne_true fun ⟨_, eq⟩ => ?_)
        have lengths := congrArg List.length (_root_.Link.Calls.Up.unreachable.inj eq).1
        simp [bytes16_length, readAddress] at lengths
      | V6 a =>
        refine step (by dsimp only; rw [lift, Std.bind_ok]) ?_
        simp only [decide_eq_true_eq, readOwedUp, readAddress, ← from_be_bytes16_eq, _root_.Link.Calls.Up.unreachable.injEq]
        exact ⟨fun same => ⟨_, congrArg bytes16 same, rfl⟩, fun ⟨_, same, _⟩ => bytes16_inj same⟩
    | Unreachable4 failed =>
      cases hop with
      | V4 a =>
        refine step (by dsimp only; rw [lift, Std.bind_ok]) ?_
        simp only [decide_eq_true_eq, readOwedUp, readAddress, ← from_be_bytes4_eq, _root_.Link.Calls.Up.unreachable.injEq]
        exact ⟨fun same => ⟨_, congrArg bytes4 same, rfl⟩, fun ⟨_, same, _⟩ => bytes4_inj same⟩
      | V6 a =>
        refine step rfl (iff_of_false Bool.false_ne_true fun ⟨_, eq⟩ => ?_)
        have lengths := congrArg List.length (_root_.Link.Calls.Up.unreachable.inj eq).1
        simp [bytes4_length, readAddress] at lengths

/-- `owes_failure` is whether a notice owed to IP reads as the hop's failure. -/
theorem owes_failure_spec (s : lm.State) (hop : fictionet_core.addresses.Address)
    (start : s.owed_up_start.val < s.owed_up.val.length) (len : s.owed_up_len.val ≤ s.owed_up.val.length) :
    ∃ owes, Link.owes_failure lm.mem s hop = ok owes ∧
      (owes = true ↔ ∃ silent, .unreachable (readAddress hop) silent ∈
        (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp) := by
  obtain ⟨owes, run, iff⟩ := loop_spec s hop start len _ 0#usize rfl
  refine ⟨owes, by rw [Link.owes_failure, mem_owed_up_ref, Std.bind_ok]; exact run, iff.trans ?_⟩
  simp [ringElems, and_or_left, exists_or]

/-- With nothing owed to IP, no failure is. -/
theorem owes_failure_quiet {s : lm.State} (quiet : s.owed_up_len.val = 0)
    (hop : fictionet_core.addresses.Address) : Link.owes_failure lm.mem s hop = ok false := by
  rw [Link.owes_failure, mem_owed_up_ref, Std.bind_ok, Link.owes_failure_loop, ite_eq_right (by scalar_tac)]

/-- A failure owed to IP is a notice owed to it. -/
theorem owes_failure_waits {s : lm.State} {hop : fictionet_core.addresses.Address}
    (owes : Link.owes_failure lm.mem s hop = ok true) : 0 < s.owed_up_len.val := by
  by_contra none_
  exact Bool.false_ne_true (Library.ok_inj ((owes_failure_quiet (by omega) hop).symm.trans owes))

section Invariant

variable {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}

/-- For an IPv6 hop: whether the specification owes IP its failure. -/
theorem owes_failure6 (inv : StateInv c s q) (address : U128) :
    ∃ owes, Link.owes_failure lm.mem s (.V6 (core.num.U128.to_be_bytes address)) = ok owes ∧
      (owes = true ↔ ∃ silent, .unreachable (ip6Of address).toList silent ∈ q.nd.owedUp) := by
  have spec := owes_failure_spec s (.V6 (core.num.U128.to_be_bytes address)) inv.owed_up_start_lt
    inv.owed_up_len_le
  rwa [← inv.owed_up_eq, readAddress, CodecMeaning.u128_to_be_bytes, ← bytes16, ← ip6Of_toList] at spec

/-- For an IPv4 hop: whether the specification owes IP its failure. -/
theorem owes_failure4 (inv : StateInv c s q) (address : U32) :
    ∃ owes, Link.owes_failure lm.mem s (.V4 (core.num.U32.to_be_bytes address)) = ok owes ∧
      (owes = true ↔ ∃ silent, .unreachable (bytes4 address) silent ∈ q.nd.owedUp) := by
  have spec := owes_failure_spec s (.V4 (core.num.U32.to_be_bytes address)) inv.owed_up_start_lt
    inv.owed_up_len_le
  rwa [← inv.owed_up_eq, readAddress, to_be_bytes4_eq] at spec

end Invariant

end LinkLayerOwesFailure
