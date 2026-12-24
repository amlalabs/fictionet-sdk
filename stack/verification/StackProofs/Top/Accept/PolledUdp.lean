import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.ProgramOfUdpFrame
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls

/-! # What the program knows of its UDP sockets, after a poll

Each of the four polls leaves the UDP table aged (`UdpTableAged`): it writes an error in an entry and nothing else, and
arrivals go behind the datagrams that wait. So the rows are the same (`SameUdpRows`, which gives `udps`, `udpRows` and
`next` of `ProgramOf`), and of a socket (`UdpSocketOf`)
`named`, `options`, `slot`, `placed` and `draft` hold after it with the ledger as it was.

NOT PROVED here: `error` of a socket, and `bound` and `permitted`, which read UDP's record.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

theorem udp_aged {before after : p.State} (call : PublicCall p before after)
    (isPoll : polls (shownBy call) = true) : UdpTableAged p.udp before.sockets.udp after.sockets.udp := by
  cases call with
  | poll _ _ _ ran => exact public_poll_udp_aged p.storage.udpLayer p.storage.udpEntries ran
  | pollEgress _ _ _ ran => exact public_poll_egress_udp_aged p.storage.udpLayer p.storage.udpEntries ran
  | pollIngressSingle _ _ _ ran => exact public_poll_ingress_single_udp_aged p.storage.udpLayer p.storage.udpEntries ran
  | pollMaintenance _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := public_maintenance_iff.mp ran
    exact .refl _
  | _ => cases isPoll

variable {set set' : p.Sockets} {row : U32}

private theorem udp_forth (aged : UdpTableAged p.udp set.udp set'.udp) {e : sockets.UdpEntry}
    (at_ : UdpEntryAt set row e) : ∃ e', UdpEntryAt set' row e' ∧ UdpEntryAged e e' := by
  obtain ⟨es, read, here⟩ := at_
  obtain ⟨es', read', _, entry⟩ := aged.entries es read
  obtain ⟨e', here', aged⟩ := entry _ e here
  exact ⟨e', ⟨es', read', here'⟩, aged⟩

private theorem udp_back (aged : UdpTableAged p.udp set.udp set'.udp) {e' : sockets.UdpEntry}
    (at' : UdpEntryAt set' row e') : ∃ e, UdpEntryAt set row e ∧ UdpEntryAged e e' := by
  obtain ⟨es', read', here'⟩ := at'
  obtain ⟨es, _, read, _⟩ := p.storage.udpEntries set.udp.entries
  obtain ⟨_, again, length, entry⟩ := aged.entries es read
  obtain rfl := Library.ok_inj (read'.symm.trans again)
  have inside := (List.getElem?_eq_some_iff.mp here').1
  have here := List.getElem?_eq_getElem (l := es.val) (i := row.val) (Nat.lt_of_lt_of_eq inside length)
  obtain ⟨late, there, held⟩ := entry _ _ here
  obtain rfl := Option.some.inj (here'.symm.trans there)
  exact ⟨_, ⟨es, read, here⟩, held⟩

/-- An error is no part of a row's tag, state or generation. -/
theorem SameUdpRows.of_aged (aged : UdpTableAged p.udp set.udp set'.udp) : SameUdpRows set set' where
  back row e' at' := by
    obtain ⟨e, at_, rfl | ⟨_, _, rfl⟩⟩ := udp_back aged at' <;> exact ⟨_, at_, rfl, rfl, rfl⟩
  forth row e at_ := by
    obtain ⟨_, at', rfl | ⟨_, _, rfl⟩⟩ := udp_forth aged at_ <;> exact ⟨_, at', rfl, rfl, rfl⟩
  queues := aged.rows.queues

variable {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}

/-- Of `ProgramOf.udp` after a poll: every part of `UdpSocketOf` but `error`. -/
theorem ProgramOf.udp_polled (before : ProgramOf o s state g r) (aged : UdpTableAged p.udp state.sockets.udp set'.udp)
    {h : sockets.UdpHandle} {e' : sockets.UdpEntry} (named : UdpNamed set' h e') :
    e'.state = .Named ∧ g.udpOptions h = ⟨e'.hop_limit, e'.df_mode⟩ ∧
      (∀ slot port, g.port h = some (slot, port) → slot.val = h.row.val) ∧
      ((g.draft h).isSome ↔ e'.pending.len ≠ core.num.Usize.MAX) ∧
      ∀ data to_, g.draft h = some (data, to_) → e'.pending.len.val = data.length ∧
        e'.pending.remote = to_.remote.address ∧ e'.pending.port = to_.remote.port := by
  obtain ⟨minted, at', tag⟩ := named
  obtain ⟨e, at_, rfl | ⟨_, _, rfl⟩⟩ := udp_back aged at' <;>
  · have old := before.udp h _ ⟨minted, at_, tag⟩
    exact ⟨old.named, old.options, old.slot, old.placed, old.draft⟩

#print axioms udp_aged
#print axioms SameUdpRows.of_aged
#print axioms ProgramOf.udp_polled

end StackAccept
