import StackProofs.Top.Accept.PolledRecords
import StackProofs.Top.Accept.PolledUdp
import StackProofs.Top.Accept.QuietRecords
import StackProofs.Top.Accept.TcpRowWritten
import StackProofs.Top.Accept.UdpItemsCrossed
import StackProofs.Top.Accept.UdpTableOfReused
import StackProofs.Top.Glue.PollTcpRowsRuns

/-! # The two socket tables after a poll

What a poll writes in the tables is what the transports handed up in it (`PublicPollKept`), and it records no call of the
program. So the ledger that `Program.after` makes is true of the UDP table after it (`StandsWith.udpTable_polled`), and
of the TCP table (`StandsWith.tcpTable_polled`) once these are known: how the rooms of the sockets end, which rows left
still wait, and that a reset or octets that came in the poll for a connection the program watches are on record.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {s : Settings} {n : Nat}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r : Records}
  {step : Step} {tcpNow : Nat} {told : Prop}

/-- The entry of a socket after a poll is the one before it with TCP's reports kept in it, but for its room. -/
theorem ProgramOf.tcp_told {o : Offsets} (program : ProgramOf o s before g r) (up : setsTcpClock (shownBy call) = true)
    {events : List TcpLayerTopJoin.LayerEvSettle}
    (reports : TcpReportsKept before.sockets.tcp after.sockets.tcp events) {h : sockets.TcpHandle} {e : sockets.TcpEntry}
    (named : TcpNamed after.sockets h e) :
    ∃ old, TcpNamed before.sockets h old ∧
      ∃ room, e = { tcpEntryTold (UScalar.cast .Usize h.row) events old with room } := by
  have aged := tcp_aged call up
  obtain ⟨old, was⟩ := (program.tcps h).mp ((program.tcps_polled aged h).mpr ⟨e, named⟩)
  obtain ⟨es, read, here⟩ := was.2.1
  obtain ⟨es', read', entries, -⟩ := reports es read
  obtain ⟨state, room, now, -⟩ := entries (UScalar.cast .Usize h.row) old (by rw [handleRow_val]; exact here)
  obtain rfl := named.2.1.unique ⟨es', read', by rw [handleRow_val] at now; exact now⟩
  obtain rfl : state = .Named := (program.tcp_polled aged named).1
  obtain ⟨_, _, kept⟩ := tcpEntryTold_keeps (UScalar.cast .Usize h.row) events old
  refine ⟨old, was, room, ?_⟩
  rw [kept, ← (program.tcp h old was).named]

theorem StandsWith.tcpTable_polled (stands : StandsWith codeOffsets s n before m g r)
    (up : setsTcpClock (shownBy call) = true) (valid : call.Valid p m next seen) (reached : PublicReached p after next)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (kept : PublicTransportsKept before.sockets after.sockets m seen told) :
    let g' := g.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow
    (∀ h e, TcpNamed after.sockets h e →
      (g'.room h).length = (if e.room_epoch = after.sockets.tcp.epoch then e.room.val else 0) ∧
        (e.room ≠ 0#usize → e.room_epoch.val ≤ after.sockets.tcp.epoch.val)) →
    (∀ row e, TcpEntryAt after.sockets row e → e.state = .Leaving →
      ∃ x ∈ g'.leaving, x.1 = row ∧ LeftRow after.sockets.tcp x) →
    (∀ h, (∃ d ∈ g.dials, d.handle = h ∧ ResetCame s g step (r.and (recordsSeen seen items)) d) → ∀ nm, g.nm h = some nm →
      ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) nm fun _ log => OverAs .reset log) →
    (∀ h, (∃ d ∈ g.dials, d.handle = h ∧ OctetsCame s g step (r.and (recordsSeen seen items)) d) →
      ShownWaits codeOffsets s (r.and (recordsSeen seen items)) (g.nm h) ((step.read.getLast?.getD []).drop 40) ∧
        ∀ nm, g.nm h = some nm → TcpTop.RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst (connectionMemory s r nm)
          after.sockets.tcp.host nm (connectionMemory s r nm).receive_bytes.val) →
    TcpTableOf codeOffsets s after.sockets g' (r.and (recordsSeen seen items)) := by
  intro g' room leaving reset octets
  have aged := tcp_aged call up
  have noCall : NoTcpCall (PublicObservation.tcps seen) :=
    ⟨fun _ here => kept.noUserCall _ here trivial, fun _ here => kept.noUserCall _ here trivial⟩
  refine
    { tcps := stands.program.tcps_polled aged
      tcpOnce := stands.program.tcpOnce
      unheld := stands.program.unheld
      tcp := fun h e named => ?_
      leaving
      tcpRows := stands.program.tcpRows_polled aged
      over := fun {how} h nm over has => ?_
      shown := fun h => ?_
      ahead := fun h e nm named has => ?_
      runs := fun h nm has => ?_ }
  · obtain ⟨old, was, _, rfl⟩ := stands.program.tcp_told up kept.tcpReports named
    have is := (stands.program.tcp h old was).reported (set' := before.sockets) rfl (PublicObservation.tcps seen)
    exact ⟨is.named, is.nm, is.listens, is.icmp, is.abandoned, is.options, (room h _ named).1,
      (room h _ named).2, is.follows⟩
  · by_cases came : ∃ d ∈ g.dials, d.handle = h ∧ ResetCame s g step (r.and (recordsSeen seen items)) d
    · obtain rfl : .reset = how := Option.some.inj ((ite_eq_left came).symm.trans over)
      exact reset h came nm has
    · exact stands.over_polled up valid reached read ((ite_eq_right came).symm.trans over) has
  · by_cases came : ∃ d ∈ g.dials, d.handle = h ∧ OctetsCame s g step (r.and (recordsSeen seen items)) d
    · rw [show g'.shown h = _ from ite_eq_left came]
      exact (octets h came).1
    · rw [show g'.shown h = _ from ite_eq_right came]
      exact stands.shown_polled up valid reached read (fun _ => noCall.calls _) h
  · obtain ⟨old, was, _, rfl⟩ := stands.program.tcp_told up kept.tcpReports named
    have ahead := stands.program.ahead h old nm was has
    by_cases came : ∃ d ∈ g.dials, d.handle = h ∧ OctetsCame s g step (r.and (recordsSeen seen items)) d
    · exact (RunAhead.of_whole ahead.named ((octets h came).2 nm has)).after (List.prefix_append _ _)
        (fun _ _ holds => holds) le_rfl
    · rw [show g'.shown h = _ from ite_eq_right came]
      obtain ⟨_, _, moved⟩ := stands.reached.tcp_polled call up
      obtain ⟨_, _, marks⟩ := tcpEntryTold_keeps (UScalar.cast .Usize h.row) (PublicObservation.tcps seen) old
      exact ahead.after (List.prefix_append _ _) (fun _ => moved.run_holds)
        (by simp [marks])
  · rw [show (r.and (recordsSeen seen items)).tcpEvents = r.tcpEvents ++ PublicObservation.tcps seen from rfl,
      noCall.userCalls_append]
    exact stands.program.runs h nm has

/-- A socket without a port took no error in a poll. Its row was idle: nothing waited there, and UDP held no refusal. -/
theorem StandsWith.udpError_unbound {o : Offsets} (stands : StandsWith o s n before m g r)
    {set : p.Sockets} (aged : UdpTableAged p.udp before.sockets.udp set.udp) {h : sockets.UdpHandle}
    {e : sockets.UdpEntry} (named : UdpNamed set h e) (free : g.port h = none) : g.udpError h = e.error := by
  obtain ⟨old, was⟩ := (SameUdpRows.of_aged aged).named named
  have socket := stands.program.udp h old was
  have slot := handleRow_val h.row
  have names := stands.names.held h ((stands.program.udps h).mpr ⟨old, was⟩) (UScalar.cast .Usize h.row) slot
  obtain ⟨-, ⟨es, read, here⟩, -⟩ := was
  obtain ⟨-, ⟨new, readNew, there⟩, -⟩ := named
  rw [← slot] at here there
  obtain ⟨held, readRow, bound⟩ := Library.bind_ok_inv names
  have quiet : ∀ row ∈ held, row.port = 0#u16 ∧ row.tx.len = 0#usize := by
    rintro row rfl
    have port : row.port = 0#u16 := by simpa [free] using congrArg Prod.snd (Library.ok_inj bound)
    exact ⟨port, (stands.idle es read _ old row here readRow port).resolve_left fun left =>
      nomatch socket.named.symm.trans left⟩
  obtain ⟨_, same⟩ := aged.idle _
    ⟨⟨held, readRow, quiet⟩, fun owed => by rw [stands.unowed] at owed; cases owed⟩
  obtain ⟨_, again, same⟩ := same es read
  obtain rfl := Library.ok_inj (readNew.symm.trans again)
  obtain rfl := Option.some.inj (there.symm.trans (same.trans here))
  exact socket.error

theorem StandsWith.udpTable_polled {o : Offsets} (stands : StandsWith o s n before m g r)
    (up : setsTcpClock (shownBy call) = true) (read : UdpItemsOf (PublicObservation.udps seen) items)
    (kept : PublicTransportsKept before.sockets after.sockets m seen told) :
    UdpTableOf after.sockets
      (g.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨mid, aged, reused⟩ := udp_aged call up
  have noCall : NoUdpCall (ordinaryIn items) := by
    rw [read.ordinary_eq]
    exact ⟨fun _ here => kept.noUdpCall _ here trivial, fun _ here => kept.noUdpCall _ here trivial⟩
  obtain ⟨_, crossing, errors⟩ := kept.udpErrors
  obtain rfl := read.crossed_eq crossing
  generalize ledger : g.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow = g'
  have table : UdpTableOf after.sockets { g with udpError := g'.udpError } r := by
    refine UdpTableOf.reused (set := { after.sockets with udp := mid }) ?_ reused
    refine stands.program.udpTable.same_rows (.of_aged aged) (.set g _ _ _ _) (fun h e named => ?_)
      stands.program.drafted
    obtain ⟨inUse, options, slot, placed, draft⟩ := stands.program.udp_polled aged named
    refine ⟨inUse, options, ?_, slot, placed, draft⟩
    subst ledger
    cases port : g.port h with
    | none => simpa [Program.after, port] using stands.udpError_unbound aged named port
    | some at_ =>
      obtain ⟨at_, _⟩ := at_
      obtain ⟨old, was⟩ := (SameUdpRows.of_aged aged).named named
      have before_ := stands.program.udp h old was
      obtain ⟨-, ⟨es, was, here⟩, -⟩ := was
      obtain ⟨es', read', here'⟩ := named.2.1.reused reused inUse
      have place : at_.val = h.row.val := slot _ _ port
      obtain ⟨_, again, entries⟩ := errors es was
      obtain rfl := Library.ok_inj (read'.symm.trans again)
      obtain rfl := Option.some.inj (here'.symm.trans (place ▸ entries at_ old (place ▸ here) before_.named))
      simp [Program.after, port, stands.holds.mtu, before_.error, recordsSeen]
  subst ledger
  have records := table.same_records (r' := r.and (recordsSeen seen items)) (fun slot => ?_) (by simp [Records.and])
  · exact { records with udp := fun h e named => { records.udp h e named with } }
  · simp only [Records.and, recordsSeen, ordinaryIn_append, noCall.udpCalls_append, noCall.permittedAt_append, and_self]

#print axioms StandsWith.tcpTable_polled
#print axioms StandsWith.udpTable_polled

end StackAccept
