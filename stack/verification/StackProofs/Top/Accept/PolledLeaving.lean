import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpLeavingRows

/-! # The rows that sockets left, after a poll

The ledger drops the connection of such a row at a poll when it is over on record and TCP owes no reset. The sweep that
ends a poll lets the row go then, so the clause `leaving` of `ProgramOf` holds after a poll that ends with its sweep
(`StandsWith.leaving_polled`). `poll` and `poll_egress` end so
(`poll_untouched`, `poll_egress_untouched`), and so does a `poll_ingress_single` that took a frame
(`poll_ingress_single_untouched`).

NOT PROVED here: `leaving` after a `poll_ingress_single` that found no frame. It ends without the sweep, and the ledger
drops the connection all the same. It waits for #1495.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {timestamp : time.Instant}

theorem poll_untouched {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : after.sockets.tcp.touched = false := by
  obtain ⟨_, _, _, _, _, _, sweep, _⟩ := (public_poll_run_iff p.driver p.tcp p.udp before after timestamp answer).1 ran
  exact (finish_egress_poll_bookkeeping p.storage.tcpLayer.rows sweep).touchedFalse

theorem poll_egress_untouched {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : after.sockets.tcp.touched = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).1 ran
  exact (finish_egress_poll_bookkeeping p.storage.tcpLayer.rows run.sweep).touchedFalse

theorem poll_ingress_single_untouched {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) (found : answer ≠ .None) : after.sockets.tcp.touched = false := by
  obtain ⟨_, _, _, _, _, _, _, run⟩ := ingress_single_run_iff.1 ran
  cases run.receive with
  | empty _ => cases found rfl
  | frame _ _ _ _ _ _ _ finish _ =>
    unfold sockets.upper.SocketSet.finish_poll at finish
    exact (finish_egress_poll_bookkeeping p.storage.tcpLayer.rows finish).touchedFalse

variable {call : PublicCall p before after} {s : Settings} {n : Nat} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r : Records}

/-- `ProgramOf.leaving` after a poll that ends with its sweep. -/
theorem StandsWith.leaving_polled (stands : StandsWith codeOffsets s n before m g r)
    (isPoll : polls (shownBy call) = true) (untouched : after.sockets.tcp.touched = false)
    (valid : call.Valid p m next seen) (reached : PublicReached p after next)
    (read : UdpItemsOf (PublicObservation.udps seen) items) {row : U32} {e : sockets.TcpEntry}
    (at_ : TcpEntryAt after.sockets row e) (leaves : e.state = .Leaving) :
    ∃ x ∈ g.leaving, ¬ (Over codeOffsets s (r.and (recordsSeen seen items)) x.2 ∧
        ¬ OwesReset (r.and (recordsSeen seen items))) ∧ x.1 = row ∧ LeftRow after.sockets.tcp x := by
  have rel := tcpRel_of_reached reached (stands.records.step valid read) (stands.holds.follows valid.follows)
  obtain ⟨_, moved⟩ := stands.reached.tcp_polled call isPoll
  obtain ⟨es, held, here⟩ := at_
  have slotVal := handleRow_val row
  have leaving : sockets.tcp.TcpSockets.leaving p.tcp after.sockets.tcp (UScalar.cast .Usize row) = ok true :=
    leaving_entry.mpr ⟨es, e, held, by rw [slice_getElem?_eq_val, slotVal]; exact here, leaves⟩
  obtain ⟨was, rows⟩ := moved.leaving_rows p.storage.tcpEntries p.storage.tcpLayer _ leaving
  obtain ⟨es₀, e₀, held₀, here₀, leaves₀⟩ := leaving_entry.mp was
  obtain ⟨x, member, rfl, place, same⟩ := stands.program.leaving row e₀
    ⟨es₀, held₀, by rw [slice_getElem?_eq_val, slotVal] at here₀; exact here₀⟩ leaves₀
  have number (now) (slot : TcpLayerTopInv.SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host
      x.2.row now) : now.generation = x.2.generation := by
    obtain ⟨old, prior, as_⟩ := rows now (place ▸ slot)
    exact as_.generation.trans (same old (place ▸ prior))
  refine ⟨x, member, ?_, rfl, place, number⟩
  rintro ⟨⟨_, _, _, _, reads, now, _, over⟩, nothing⟩
  rw [tcpHost_code, codeOffsets_cookie] at reads
  obtain ⟨now_, slot⟩ := (stands.reached.tcpTableKept stands.table call).seated es held (UScalar.cast .Usize row) e
    (by rw [slice_getElem?_eq_val, slotVal]; exact here)
  exact (stands.reached.leaving_kept reached stands.table stands.leaving call).left untouched _ now_ leaving slot
    (TcpTop.row_over rel nothing reads now over (place ▸ slot) (number now_ (place ▸ slot)))

#print axioms poll_untouched
#print axioms poll_egress_untouched
#print axioms poll_ingress_single_untouched
#print axioms StandsWith.leaving_polled

end StackAccept
