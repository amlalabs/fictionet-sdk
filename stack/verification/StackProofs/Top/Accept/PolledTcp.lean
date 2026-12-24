import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import StackProofs.Top.Glue.PollPublicReachedSettingsPolls
import StackProofs.Top.Glue.PollTcpTableAged

/-! # What the program knows of its TCP sockets, after a poll

Each of the four polls leaves the TCP entries aged (`TcpEntryAged`): it writes reports, and makes an entry free that
its socket left. So these parts of `ProgramOf` hold after it with the ledger as it was: `tcps`, `tcpRows`, the number
of entries in `tcpPlaces`, and of a socket (`TcpSocketOf`) `named`, `nm`, `listens` and `options`.

NOT PROVED here: that TCP has as many rows as before (`tcpPlaces`), `leaving`, `over`, `shown`, `runs`, and of a socket
`icmp`, `abandoned` and `room`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

theorem tcp_aged {before after : p.State} (call : PublicCall p before after)
    (isPoll : polls (shownBy call) = true) :
    TcpEntriesRel p.tcp TcpEntryAged before.sockets.tcp after.sockets.tcp := by
  have frame := (TcpPollFrame.aged p.storage.tcpEntries before.sockets.tcp).entries
  have start : TcpEntriesRel p.tcp TcpEntryAged before.sockets.tcp before.sockets.tcp := fun es read =>
    ⟨es, read, rfl, fun _ e _ one two => Option.some.inj (one.symm.trans two) ▸ .refl e⟩
  cases call with
  | poll _ _ _ ran => exact frame.poll ran start
  | pollEgress _ _ _ ran => exact frame.poll_egress ran start
  | pollIngressSingle _ _ _ ran => exact frame.poll_ingress_single ran start
  | pollMaintenance _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := public_maintenance_iff.mp ran
    exact start
  | _ => cases isPoll

variable {R : sockets.TcpEntry → sockets.TcpEntry → Prop} {set set' : p.Sockets} {row : U32}

private theorem tcp_forth (rel : TcpEntriesRel p.tcp R set.tcp set'.tcp) {e : sockets.TcpEntry}
    (at_ : TcpEntryAt set row e) : ∃ e', TcpEntryAt set' row e' ∧ R e e' := by
  obtain ⟨es, read, here⟩ := at_
  obtain ⟨es', read', length, entry⟩ := rel es read
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have here' := List.getElem?_eq_getElem (l := es'.val) (i := row.val) (Nat.lt_of_lt_of_eq inside length.symm)
  obtain ⟨at_, same⟩ := slice_index_usize es inside
  exact ⟨_, ⟨es', read', here'⟩, entry at_ _ _ (by rw [slice_getElem?_eq_val, same, here])
    (by rw [slice_getElem?_eq_val, same, here'])⟩

private theorem tcp_back (rel : TcpEntriesRel p.tcp R set.tcp set'.tcp) {e' : sockets.TcpEntry}
    (at' : TcpEntryAt set' row e') : ∃ e, TcpEntryAt set row e ∧ R e e' := by
  obtain ⟨es', read', here'⟩ := at'
  obtain ⟨es, _, read, _⟩ := p.storage.tcpEntries set.tcp.entries
  obtain ⟨_, again, length, _⟩ := rel es read
  obtain rfl := Library.ok_inj (read'.symm.trans again)
  have inside := (List.getElem?_eq_some_iff.mp here').1
  have here := List.getElem?_eq_getElem (l := es.val) (i := row.val) (Nat.lt_of_lt_of_eq inside length)
  obtain ⟨late, ⟨_, reads, there⟩, held⟩ := tcp_forth rel ⟨es, read, here⟩
  obtain rfl := Library.ok_inj (read'.symm.trans reads)
  obtain rfl := Option.some.inj (here'.symm.trans there)
  exact ⟨_, ⟨es, read, here⟩, held⟩

variable {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}

/-- `ProgramOf.tcps` after a poll. -/
theorem ProgramOf.tcps_polled (before : ProgramOf o s state g r)
    (aged : TcpEntriesRel p.tcp TcpEntryAged state.sockets.tcp set'.tcp) (h : sockets.TcpHandle) :
    h ∈ g.tcps ↔ ∃ e, TcpNamed set' h e := by
  rw [before.tcps h]
  constructor
  · rintro ⟨e, minted, at_, tag⟩
    obtain ⟨e', at', aged⟩ := tcp_forth aged at_
    exact ⟨e', minted, at', aged.tag.trans tag⟩
  · rintro ⟨e', minted, at', tag⟩
    obtain ⟨e, at_, aged⟩ := tcp_back aged at'
    exact ⟨e, minted, at_, aged.tag.symm.trans tag⟩

/-- `ProgramOf.tcpRows` after a poll. -/
theorem ProgramOf.tcpRows_polled (before : ProgramOf o s state g r)
    (aged : TcpEntriesRel p.tcp TcpEntryAged state.sockets.tcp set'.tcp) (row : U32) (e' : sockets.TcpEntry)
    (at' : TcpEntryAt set' row e') : e'.generation.val = g.tcpRows.count row := by
  obtain ⟨e, at_, aged⟩ := tcp_back aged at'
  rw [aged.generation]
  exact before.tcpRows row e at_

/-- Of `ProgramOf.tcpPlaces` after a poll: the entries are as many as the settings say. -/
theorem ProgramOf.tcpEntries_polled (before : ProgramOf o s state g r)
    (aged : TcpEntriesRel p.tcp TcpEntryAged state.sockets.tcp set'.tcp) :
    ∃ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set'.tcp.entries = ok es ∧
      es.length = s.tcpPlaces := by
  obtain ⟨-, ⟨es, read, length⟩, -⟩ := before.tcpPlaces
  obtain ⟨es', read', same, -⟩ := aged es read
  exact ⟨es', read', same.trans length⟩

/-- Of `ProgramOf.tcp` after a poll: `named`, `nm`, `listens` and `options` of `TcpSocketOf`. -/
theorem ProgramOf.tcp_polled (before : ProgramOf o s state g r)
    (aged : TcpEntriesRel p.tcp TcpEntryAged state.sockets.tcp set'.tcp) {h : sockets.TcpHandle} {e' : sockets.TcpEntry}
    (named : TcpNamed set' h e') :
    e'.state = .Named ∧ (g.nm h = e'.opened.map fun generation => ⟨UScalar.cast .Usize h.row, generation⟩) ∧
      e'.listen = (g.listens h).getD ⟨none, 0#u16⟩ ∧ SettingsOf (g.options h) e'.settings := by
  obtain ⟨minted, at', tag⟩ := named
  obtain ⟨e, at_, aged⟩ := tcp_back aged at'
  have old := before.tcp h e ⟨minted, at_, aged.tag.symm.trans tag⟩
  obtain ⟨_, _, rfl⟩ := aged.of_named old.named
  exact ⟨old.named, old.nm, old.listens, old.options⟩

#print axioms tcp_aged
#print axioms ProgramOf.tcps_polled
#print axioms ProgramOf.tcpRows_polled
#print axioms ProgramOf.tcpEntries_polled
#print axioms ProgramOf.tcp_polled

end StackAccept
