import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsPolls
import StackProofs.Top.Glue.PollTcpLeavingRows

/-! # The rows that sockets left, after a poll

The ledger drops the connection of such a row at a poll when it is over on record and TCP owes no reset. The sweep that
ends a poll lets the row go then, so the clause `leaving` of `ProgramOf` holds after a poll that ends with its sweep
(`StandsWith.leaving_polled`). Every finished poll ends so (`TcpSlotPolled.untouched`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State}

/-- A finished poll leaves no mark of a touched table. -/
theorem _root_.StackGlue.Poll.TcpSlotPolled.untouched {slot : Usize} {before after : p.TcpTable}
    (polled : TcpSlotPolled p.tcp p.udp slot before after) : after.touched = false := by
  obtain ⟨_, _, _, -, finish, rfl⟩ := polled
  exact (finish_egress_poll_bookkeeping p.storage.tcpLayer.rows finish).touchedFalse

variable {call : PublicCall p before after} {s : Settings} {n : Nat} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r : Records}

/-- A row that is left after a poll was left before it, and its name still fits. -/
theorem StandsWith.left_before (stands : StandsWith codeOffsets s n before m g r)
    (up : setsTcpClock (shownBy call) = true) {row : U32} {e : sockets.TcpEntry}
    (at_ : TcpEntryAt after.sockets row e) (leaves : e.state = .Leaving) :
    ∃ x ∈ g.leaving, x.1 = row ∧ LeftRow after.sockets.tcp x := by
  obtain ⟨_, _, moved⟩ := stands.reached.tcp_polled call up
  obtain ⟨es, held, here⟩ := at_
  have slotVal := handleRow_val row
  obtain ⟨was, rows⟩ := moved.leaving_rows p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory (UScalar.cast .Usize row)
    (leaving_entry.mpr ⟨es, e, held, by rw [slice_getElem?_eq_val, slotVal]; exact here, leaves⟩)
  obtain ⟨es₀, e₀, held₀, here₀, leaves₀⟩ := leaving_entry.mp was
  obtain ⟨x, member, rfl, place, same⟩ := stands.program.leaving row e₀
    ⟨es₀, held₀, by rw [slice_getElem?_eq_val, slotVal] at here₀; exact here₀⟩ leaves₀
  refine ⟨x, member, rfl, place, fun now slot => ?_⟩
  obtain ⟨old, prior, as_⟩ := rows now (place ▸ slot)
  exact as_.generation ▸ same old (place ▸ prior)

/-- `ProgramOf.leaving` after a poll that ends with its sweep. -/
theorem StandsWith.leaving_polled (stands : StandsWith codeOffsets s n before m g r)
    (up : setsTcpClock (shownBy call) = true) (untouched : after.sockets.tcp.touched = false)
    (valid : call.Valid p m next seen) (reached : PublicReached p after next)
    (read : UdpItemsOf (PublicObservation.udps seen) items) {row : U32} {e : sockets.TcpEntry}
    (at_ : TcpEntryAt after.sockets row e) (leaves : e.state = .Leaving) :
    ∃ x ∈ g.leaving, ¬ (Over codeOffsets s (r.and (recordsSeen seen items)) x.2 ∧
        ¬ OwesReset (r.and (recordsSeen seen items))) ∧ x.1 = row ∧ LeftRow after.sockets.tcp x := by
  have rel := tcpRel_of_reached reached (stands.records.step valid read) (stands.holds.follows valid.follows)
  obtain ⟨x, member, rfl, place, number⟩ := stands.left_before up at_ leaves
  obtain ⟨es, held, here⟩ := at_
  replace here : es[UScalar.cast .Usize x.1]? = some e := by rw [slice_getElem?_eq_val, handleRow_val]; exact here
  refine ⟨x, member, ?_, rfl, place, number⟩
  rintro ⟨⟨_, _, _, _, reads, now, _, over⟩, nothing⟩
  rw [tcpHost_code, codeOffsets_cookie] at reads
  obtain ⟨now_, slot⟩ := (stands.reached.tcpTableKept stands.table call).seated.row es held (UScalar.cast .Usize x.1) e
    here
  exact (stands.reached.leaving_kept reached stands.table stands.leaving call).left untouched _ now_ (leaving_entry.mpr ⟨es, e, held, here, leaves⟩) slot
    ((number now_ (place ▸ slot)).elim
      (fun zero => have bare := rel.unopened _ now_ slot zero; ⟨bare.closed, bare.reset⟩)
      (TcpTop.row_over rel nothing reads now over (place ▸ slot)))

#print axioms TcpSlotPolled.untouched
#print axioms StandsWith.left_before
#print axioms StandsWith.leaving_polled

end StackAccept
