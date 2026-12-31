import NetProofs.Acceptance.SocketMemory
import NetProofs.Lemmas.Calls.UdpBeside
import StackProofs.Top.Accept.UdpPlaceTaken

/-! # Which rows an open finds

An add first frees the rows of closed sockets that have nothing left to send, and then looks for a row that suits. Where
the rows keep their queues, the ones that suit then are those that `UdpSuits` names on the network before the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect StackGlue.Poll NetAccept
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace NetCalls

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {m : PublicModel p} {buffers : UdpBuffers} {sizes : QueueSizes}

/-- The rows that suit are the same ones on the swept table. -/
theorem udp_suits_iff (reached : PublicReached p (stateOf n dev) m) {swept : p.UdpTable}
    (sweep : sockets.udp.UdpSockets.sweep_leaving p.udp n.sockets.udp = ok swept) (keeps : p.udp.AT_OPEN = ok false) {i : Usize} :
    UdpSuits n buffers i.val sizes ↔ UdpRowSuits p.udp swept ⟨buffers.datagrams, buffers.bytes⟩ i sizes := by
  have table := udp_table_of reached
  have laws := p.storage.udpLayer
  obtain ⟨_, again, sweep', reused, occupied, waits⟩ :=
    udpSockets_sweep_leaving_table laws p.storage.udpEntries p.storage.udpMemory table
  cases Library.ok_inj (sweep.symm.trans again)
  obtain ⟨entries, read, length, -⟩ := table.backing
  obtain ⟨new, now, each⟩ := reused.entries entries read
  obtain ⟨_, asked, free⟩ := udpSockets_free_iff (at_ := i) now
  have freed := each i.val
  -- The queues of a row that the network has.
  have queues (inside : i.val < m.udpRows.val) : ∃ held old next,
      Udp.queue_sizes (udpMemOf p.udp) n.sockets.udp.udp i = ok (some held) ∧
      Udp.queue_sizes (udpMemOf p.udp) swept.udp i = ok (some held) ∧ held.payload_bytes.val < Usize.max ∧
      (udpRowsOf p.udp).row n.sockets.udp.udp.rows i = ok (some old) ∧ (udpRowsOf p.udp).row swept.udp.rows i = ok (some next) ∧
      UdpRowReused p.udp old next := by
    obtain ⟨held, has, small⟩ := StackAccept.udp_row_sizes reached inside
    obtain ⟨old, was, -⟩ := udpQueueSizes_iff.mp has
    obtain ⟨next, there, one⟩ := reused.some_ i old was
    refine ⟨held, old, next, has, ?_, small, was, there, one⟩
    obtain ⟨_, again, same_⟩ := (sweep'.left laws p.storage.udpMemory p.storage.udpEntries i next there nofun).resolve_right
      fun gives => nomatch Library.ok_inj (keeps.symm.trans gives.1)
    cases Library.ok_inj (was.symm.trans again)
    exact same_.queue_sizes was there has
  constructor
  · rintro ⟨_, e, again, here, spare, idle, ⟨j, at_, has⟩, places, octets⟩
    obtain rfl := UScalar.eq_of_val_eq at_
    cases Library.ok_inj (read.symm.trans again)
    have inside : j.val < m.udpRows.val := length ▸ (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨_, old, next, before, after, small, was, there, one⟩ := queues inside
    cases Library.ok_inj (before.symm.trans has)
    rw [here] at freed
    have found : ∃ e, new[j]? = some e ∧ e.state = .Free ∧ e.generation < core.num.U32.MAX := by
      generalize seen : new.val[j.val]? = e' at freed
      cases freed with
      | left => exact ⟨_, rfl, rfl, spare⟩
      | same =>
        refine ⟨e, rfl, idle.resolve_right ?_, spare⟩
        rintro ⟨-, leaving, _, _, at_, again, none_⟩
        obtain rfl := UScalar.eq_of_val_eq at_
        cases Library.ok_inj (was.symm.trans again)
        obtain ⟨_, again, busy⟩ := waits _ _ _ now seen leaving
        cases Library.ok_inj (there.symm.trans again)
        exact busy (one.idle none_)
    exact ⟨⟨_, occupied.rowCount, inside⟩, free.mpr found ▸ asked, after, places, octets,
      .inl (small.trans_eq (by scalar_tac))⟩
  · rintro ⟨⟨_, counted, inside⟩, is, has, places, octets, -⟩
    cases Library.ok_inj (occupied.rowCount.symm.trans counted)
    obtain ⟨e', seen, state, spare⟩ := free.mp (Library.ok_inj (asked.symm.trans is))
    obtain ⟨_, old, next, before, after, -, was, there, one⟩ := queues inside
    cases Library.ok_inj (after.symm.trans has)
    obtain ⟨_, here⟩ : ∃ e, entries.val[i.val]? = some e := ⟨_, List.getElem?_eq_getElem (inside.trans_eq length.symm)⟩
    rw [here, show new.val[i.val]? = some e' from seen] at freed
    cases freed with
    | same => exact ⟨entries, e', read, here, spare, .inl state, ⟨i, rfl, before⟩, places, octets⟩
    | left leaving =>
      refine ⟨entries, _, read, here, spare, .inr ⟨keeps, leaving, i, old, rfl, was, ?_⟩, ⟨i, rfl, before⟩, places, octets⟩
      obtain ⟨_, again, length, _, facts⟩ := occupied.backing
      cases Library.ok_inj (now.symm.trans again)
      have none_ := (facts i _ inside seen).2 next there
      cases one with
      | same => exact none_
      | settled idle => exact idle
      | refit gives => exact nomatch Library.ok_inj (keeps.symm.trans gives)

end NetCalls
