import StackProofs.Effect.Sockets.UdpTableReused
import StackProofs.Top.Glue.PollUdpPublicSocketsReused
import UdpLayer.Top.SocketsRead
import UdpLayer.Top.SocketsReused

/-! # The sockets of a UDP table whose free places were reused -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What the row `next` at `i` was in `before`, which had `n` rows. -/
inductive UdpRowWas (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Rows) (n i : Usize) (next : Socket U P) : Prop
  | kept {old deferred} (was : (udpRowsOf udp).row before i = ok (some old)) (is : next = { old with waiting := deferred })
  | refit {old sizes} (was : (udpRowsOf udp).row before i = ok (some old)) (size : SizesFit sizes)
      (refit : RowRefit (udpMemOf udp) sizes old next)
  | new (past : n.val ≤ i.val) (bare : UdpRowBare udp next)

variable {before after : Udp UM U P Rows Addr} {n : Usize} {entries : Udp.Host.Sockets}

theorem _root_.StackEffect.UdpLayerReused.was (reused : UdpLayerReused udp before after)
    (laws : RowsLawful (udpRowsOf udp)) (are : SocketsAre (udpMemOf udp) before.rows entries)
    (all : entries.length = n.val) {i : Usize} {next : Socket U P}
    (read : (udpRowsOf udp).row after.rows i = ok (some next)) : UdpRowWas udp before.rows n i next := by
  rcases reused.back laws read with ⟨old, was, one⟩ | ⟨none_, bare⟩
  · cases one with
    | same => exact .kept (deferred := next.waiting) was rfl
    | settled => exact .kept was rfl
    | refit _ size refit => exact .refit was size refit
  · refine .new (Nat.le_of_not_lt fun inside => ?_) bare
    obtain ⟨_, there⟩ := are.there laws (all ▸ inside)
    cases Library.ok_inj (none_.symm.trans there)

/-- **The sockets of `rfc/udp` after it.** Each stays or got other queues, and there may be more. -/
theorem _root_.StackEffect.UdpLayerReused.sockets (reused : UdpLayerReused udp before after)
    (laws : RowsLawful (udpRowsOf udp)) (are : SocketsAre (udpMemOf udp) before.rows entries)
    (count : (udpRowsOf udp).count before.rows = ok n) (all : entries.length = n.val) :
    ∃ n' new, (udpRowsOf udp).count after.rows = ok n' ∧ n.val ≤ n'.val ∧
      SocketsAre (udpMemOf udp) after.rows new ∧ new.length = n'.val ∧
      List.Forall₂ SocketReused (entries ++ .replicate (n'.val - n.val) { octets := 0 }) new := by
  obtain ⟨n', count', more, made⟩ := reused.made n count
  obtain ⟨new, now, length, each⟩ := are.reused (t' := after.rows) (n := n') (fun i inside => by
    obtain ⟨next, read⟩ : ∃ next, (udpRowsOf udp).row after.rows i = ok (some next) := by
      by_cases there : i.val < n.val
      · obtain ⟨old, was⟩ := are.there laws (all ▸ there)
        exact (reused.some_ i old was).imp fun _ => And.left
      · exact (made i (Nat.le_of_not_lt there) inside).imp fun _ => And.left
    refine ⟨next, read, ?_⟩
    cases reused.was laws are all read with
    | kept was is => subst is; exact .inl ⟨_, was, {}, rfl, rfl⟩
    | refit was size refit => exact .inr ⟨_, _, size, refit, .inl was⟩
    | new past bare =>
      obtain ⟨_, size, unbound⟩ := bare
      exact .inr ⟨_, _, size, unbound.gotQueues size, .inr ((rows_ok laws).past _ _ _ count past)⟩)
    ((rows_ok laws).inside count')
  refine ⟨n', new, count', more, now, length, List.forall₂_iff_get.mpr ⟨by simp; omega, fun i left right => ?_⟩⟩
  simp only [List.get_eq_getElem, List.getElem_append]
  rcases each i _ (List.getElem?_eq_getElem right) with there | ⟨free, least, was⟩
  · obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp there
    exact .inl ((dite_eq_left inside).trans is)
  · refine .inr ⟨?_, free, least⟩
    split
    · next inside => exact was _ (List.getElem?_eq_getElem inside)
    · rw [List.getElem_replicate]

/-- The row at `slot` has a send queue of `octets` now, and had queues of other sizes, or is new. -/
def UdpRowRefitted (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : Rows) (slot octets : Nat) : Prop :=
  ∃ (i : Usize) (next : Socket U P), i.val = slot ∧ (udpRowsOf udp).row after i = ok (some next) ∧
    (∃ list, (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref next.tx.payload = ok list ∧ list.length = octets) ∧
    ∀ old, (udpRowsOf udp).row before i = ok (some old) → ¬ SameMemory (udpMemOf udp) old next

theorem _root_.StackEffect.UdpLayerReused.refitted (reused : UdpLayerReused udp before after)
    (laws : RowsLawful (udpRowsOf udp)) (are : SocketsAre (udpMemOf udp) before.rows entries) {n' : Usize} {fresh new}
    (now : SocketsAre (udpMemOf udp) after.rows new) (all : new.length = n'.val) {slot octets : Nat}
    (refit : SocketRefitted (entries ++ fresh) new slot octets) : UdpRowRefitted udp before.rows after.rows slot octets := by
  obtain ⟨has, other⟩ := refit
  have inside := (List.getElem?_eq_some_iff.mp has).1
  let i : Usize := ⟨BitVec.ofNat _ slot⟩
  have is_ : i.val = slot := Nat.mod_eq_of_lt (by have := n'.hBounds; scalar_tac)
  obtain ⟨next, read⟩ := now.there (i := i) laws (is_ ▸ inside)
  obtain ⟨_, there, reads⟩ := now.at_row read
  rw [is_, has, Option.some.injEq, Udp.Host.SocketMemory.mk.injEq] at there
  obtain ⟨rfl, port⟩ := there
  refine ⟨i, next, is_, read, reads next.tx (by simp), fun old was same_ => other ?_⟩
  obtain ⟨_, there, held⟩ := are.at_row was
  obtain ⟨_, again, one⟩ := reused.some_ i old was
  cases Library.ok_inj (again.symm.trans read)
  obtain ⟨_, before_, rfl⟩ := held old.tx (by simp)
  obtain ⟨_, after_, rfl⟩ := reads next.tx (by simp)
  obtain ⟨_, again, octets⟩ := same_.tx.octets.read before_
  cases Library.ok_inj (again.symm.trans after_)
  have free : next.port = 0#u16 := by
    by_contra bound
    exact nomatch port.trans (ite_eq_right bound)
  rw [has, ← is_, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1, there, octets,
    ite_eq_left (one.port.symm.trans free)]

end StackGlue.Poll
