import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- A populated row before an accepted close has the same transmit queue and
wait on the actual returned row. -/
theorem UdpCloseOutcome.transmit_after {UM UE U P Rows Addr : Type}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {h : sockets.UdpHandle}
    {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row) {i : Usize} {old : Socket U P}
    (read : (udpRowsOf udp).row before.udp.rows i = ok (some old)) :
    ∃ next, (udpRowsOf udp).row after.udp.rows i = ok (some next) ∧
      next.tx = old.tx ∧ next.wait_v6 = old.wait_v6 := by
  have existsRow : ∃ next, (udpRowsOf udp).row after.udp.rows i = ok (some next) := by
    rw [closed.rows]
    by_cases same : i = slot
    · rw [same] at read
      obtain rfl := Library.ok_inj (closed.priorRow.symm.trans read)
      exact ⟨udpRowAfterClose old, by simp [same]⟩
    · exact ⟨old, by simp [same, read]⟩
  obtain ⟨next, nextRow⟩ := existsRow
  obtain ⟨prior, priorRow, sameTx, sameWait⟩ := closed.transmit_before nextRow
  obtain rfl := Option.some.inj (Library.ok_inj (priorRow.symm.trans read))
  exact ⟨next, nextRow, sameTx, sameWait⟩

#print axioms UdpCloseOutcome.transmit_after

end StackGlue.Poll
