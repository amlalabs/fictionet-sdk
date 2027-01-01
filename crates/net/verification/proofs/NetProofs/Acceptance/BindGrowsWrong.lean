import NetProofs.Acceptance.BindGrows
import NetProofs.Acceptance.HeapNetwork
import NetProofs.Acceptance.HeapWitness

/-! # A table that keeps to its first rows does not meet the statement

`neverAsks` binds while a row is free, and answers `Full` when none is, without a request to the heap. It meets the
clause of `RefusalsMeet` on `Full`. It is tried on a network made for no UDP socket, with the premise that `native`
makes one. `bindsOnHeaps` does as the code where memory comes later, and answers `Full` where none does, though a row is
free there.

`QueuesGoBack` names no call, so no other stack can be put in its place: it is about the one that runs. Here it is only
shown that it speaks of some row (`free_udp_row`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

open Classical in
noncomputable def neverAsks : OpenCalls :=
  { nativeOpens with
    bindUdp := fun p _ into n at_ buffers options =>
      if UdpRoom n buffers then nativeOpens.bindUdp p into n at_ buffers options else ok (.Err .Full, n) }

open Classical in
noncomputable def bindsOnHeaps : OpenCalls :=
  { nativeOpens with
    bindUdp := fun p _ into n at_ buffers options =>
      if p.udp.AT_OPEN = ok true then nativeOpens.bindUdp p into n at_ buffers options else ok (.Err .Full, n) }

theorem neverAsks_refuted (right : NewNetworkMeets native.{1}) : ¬ BindGrows neverAsks := by
  intro grows
  obtain ⟨n, new⟩ := unused right counted_grows (0, 0) no_udp_good
  have none_ : n.sockets.udp.entries.written.len.val = 0 := new.udp
  have noRoom : ¬ UdpRoom n defaultUdp := by
    rintro ⟨_, _, _, _, read, held, -⟩
    cases Library.ok_inj ((table_as_ref n.sockets.udp.entries).symm.trans read)
    exact Nat.not_lt_zero _ ((List.getElem?_eq_some_iff.mp held).1.trans_eq none_)
  rcases (grows (into := ⟨ok⟩) (at_ := { address := none, port := .Number 7#u16 }) (buffers := defaultUdp)
    (options := StackAccept.newUdpOptions) new.reached (.inl rfl) (ite_eq_right noRoom)).gives rfl
    counted_counts with more | many | many
  · exact lt_irrefl _ more
  all_goals scalar_tac

theorem bindsOnHeaps_refuted (right : NewNetworkMeets native.{1}) : ¬ BindGrows bindsOnHeaps := fun grows =>
  have ⟨_, new⟩ := one_row right (shut_grows counted_grows) (0, 0)
  ((grows (into := ⟨ok⟩) (at_ := { address := none, port := .Number 7#u16 }) (buffers := noUdpBytes)
    (options := StackAccept.newUdpOptions) new.reached (.inl rfl) (ite_eq_right fun on =>
      nomatch Library.ok_inj ((owned_udp_at_open false (shut counted)).symm.trans on : ok false = ok true))).fixed rfl).1 (new.room rfl).2

/-- A network on a heap has free rows, of which `QueuesGoBack` speaks. -/
theorem free_udp_row (right : NewNetworkMeets native.{1}) :
    ∃ (n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) counted_grows)) (entry : sockets.UdpEntry), Reached n ∧
      n.sockets.udp.entries.written.slice.val[0]? = some entry ∧ entry.state = .Free := by
  obtain ⟨n, new⟩ := one_row right counted_grows (0, 0)
  have inside : 0 < n.sockets.udp.entries.written.slice.val.length := Nat.lt_of_lt_of_eq Nat.one_pos new.udp.symm
  have here := List.getElem?_eq_getElem inside
  refine ⟨n, _, new.reached, here, ?_⟩
  rw [new.udpFree 0#u32 _ ⟨_, table_as_ref _, here⟩, sockets.UdpEntry.EMPTY]

end NetAccept
