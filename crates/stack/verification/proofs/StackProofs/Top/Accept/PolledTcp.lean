import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollPublicReachedSettingsPolls
import StackProofs.Top.Glue.PollReturnsTcpTablePolls
import StackProofs.Top.Glue.PollTcpRowsFrame
import StackProofs.Top.Glue.PollTcpTableAged

/-! # What the program knows of its TCP sockets, after a poll

Each of the three polls, and a list of addresses that is taken, leaves the TCP entries aged (`TcpEntryAged`): it writes reports, and makes an entry free that
its socket left. It keeps the number of TCP's rows (`TcpTablePolled.rows`). So these parts of `ProgramOf` hold after it
with the ledger as it was: `tcps`, `tcpRows`, `tcpPlaces`, and of a socket (`TcpSocketOf`) `named`, `nm`, `listens` and
`options`. For `over` and `shown` see `PolledRecords`.

For `leaving` see `PolledLeaving`.

For `room` and `dated` see `PolledRoom`.

For the whole table see `PolledTables`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

theorem tcp_aged {before after : p.State} (call : PublicCall p before after)
    (up : setsTcpClock (shownBy call) = true) :
    TcpEntriesRel p.tcp TcpEntryAged before.sockets.tcp after.sockets.tcp := by
  have frame := TcpPollFrame.aged p.storage.tcpEntries before.sockets.tcp
  have start : TcpEntriesRel p.tcp TcpEntryAged before.sockets.tcp before.sockets.tcp := fun es read =>
    ⟨es, read, rfl, fun _ e _ one two => Option.some.inj (one.symm.trans two) ▸ .refl e⟩
  cases call with
  | poll _ _ _ ran => exact frame.poll ran start
  | pollEgress _ _ _ ran => exact frame.poll_egress ran start
  | pollIngressSingle _ _ _ ran => exact frame.phase.poll_ingress_single frame.finish_poll ran start
  | setIpAddrs _ answer _ _ ran =>
    obtain rfl : answer = true := up
    obtain ⟨_, -, tells⟩ := StackEffect.set_ip_addrs_taken ran
    exact frame.phase.tell_ip_addrs tells start
  | _ => cases up

/-- From its clock step on, each of the three polls, and a list of addresses that is taken, moves the TCP table as a poll
does. -/
theorem _root_.StackGlue.Poll.PublicReached.tcp_polled {before after : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (call : PublicCall p before after) (up : setsTcpClock (shownBy call) = true) :
    ∃ reads micros, TcpTablePolled p.tcp p.udp reads (clockedSockets before.sockets reads micros).tcp after.sockets := by
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, -, moved⟩ := public_poll_tcp_table_polled p.storage.tcpLayer.rows p.storage.tcpEntries
      reached.lower.maxTime reached.lower.timeRead ran
    exact ⟨_, _, moved⟩
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, -, moved⟩ := reached.poll_egress_polled ran
    exact ⟨_, _, moved⟩
  | pollIngressSingle _ _ _ ran =>
    obtain ⟨_, _, -, moved⟩ := reached.poll_ingress_single_polled ran
    exact ⟨_, _, moved⟩
  | setIpAddrs _ answer _ _ ran =>
    obtain rfl : answer = true := up
    obtain ⟨_, gives, tells⟩ := StackEffect.set_ip_addrs_taken ran
    obtain ⟨_, there⟩ := reached.given gives
    exact ⟨_, _, there.tell_ip_addrs_polled _ tells⟩
  | _ => cases up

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

theorem tcp_back (rel : TcpEntriesRel p.tcp R set.tcp set'.tcp) {e' : sockets.TcpEntry}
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

/-- `ProgramOf.tcpPlaces` after a poll. -/
theorem ProgramOf.tcpPlaces_polled {after : p.State} {m : PublicModel p} (before : ProgramOf o s state g r)
    (reached : PublicReached p state m) (call : PublicCall p state after) (up : setsTcpClock (shownBy call) = true) :
    TcpPlaces s after.sockets.tcp := by
  obtain ⟨⟨n, count, places⟩, ⟨es, read, length⟩, bound⟩ := before.tcpPlaces
  obtain ⟨_, _, moved⟩ := reached.tcp_polled call up
  obtain ⟨es', read', same, -⟩ := tcp_aged call up es read
  exact ⟨⟨n, (moved.rows p.storage.tcpLayer p.storage.tcpEntries).trans count, places⟩,
    ⟨es', read', same.trans length⟩, bound⟩

/-- Of `ProgramOf.tcp` after a poll: `named`, `nm`, `listens` and `options` of `TcpSocketOf`. -/
theorem ProgramOf.tcp_polled (before : ProgramOf o s state g r)
    (aged : TcpEntriesRel p.tcp TcpEntryAged state.sockets.tcp set'.tcp) {h : sockets.TcpHandle} {e' : sockets.TcpEntry}
    (named : TcpNamed set' h e') :
    e'.state = .Named ∧ (g.nm h = e'.opened.map fun generation => ⟨UScalar.cast .Usize h.row, generation⟩) ∧
      e'.listen = (g.listens h).getD ⟨none, 0#u16⟩ ∧ SettingsOf (g.options h) e'.settings := by
  obtain ⟨minted, at', tag⟩ := named
  obtain ⟨e, at_, aged⟩ := tcp_back aged at'
  have old := before.tcp h e ⟨minted, at_, aged.tag.symm.trans tag⟩
  obtain ⟨_, _, _, rfl⟩ := aged.of_named old.named
  exact ⟨old.named, old.nm, old.listens, old.options⟩

#print axioms tcp_aged
#print axioms PublicReached.tcp_polled
#print axioms ProgramOf.tcps_polled
#print axioms ProgramOf.tcpRows_polled
#print axioms ProgramOf.tcpPlaces_polled
#print axioms ProgramOf.tcp_polled

end StackAccept
