import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.DialsBefore
import StackProofs.Top.Accept.DialsLeft
import StackProofs.Top.Accept.NoHostCalls
import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Accept.TcpReadable
import StackProofs.Top.Glue.PollTcpOpenAborts
import StackProofs.Top.Glue.PollTcpTableRanAccept
import TcpLayer.Top.Calls.LeftRow

/-! # No call leaves a connection that is still a dial after it

A call that ends the connection of a dial takes the dial from the ledger, but for a `connect`, `listen` or `accept` that
is refused (`Tells.left_by_refused`). That one lets the connection go only from TIME-WAIT, which a connection reaches
after the user's CLOSE, or from LISTEN, where no active OPEN is (`StandsWith.refused_left`). So `DialsNotLeft` is kept
(`StandsWith.not_left_step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpHostCall)
open TcpLayerTopJoin (project TcpSettleCall TcpSettleAnswer)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {m next : PublicModel p}
  {g told : Program} {r : Records} {call : PublicCall p before after} {nm : fictionet_interface_streams.tcp.TcpName}

/-- A refused open that ended the connection `nm` found its row in TIME-WAIT or in LISTEN. -/
private theorem StandsWith.refused_left (stands : StandsWith o s n before m g r)
    {row : fictionet_layer_tcp.conn.Conn p.B p.G}
    (read : fictionet_core.layer.Rows.row
      p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.sockets.tcp.host.rows nm.row = ok (some row)) (named : row.generation = nm.generation)
    (owned : row.orphaned = false) (refused : OpenRefused (shownBy call))
    {calls : List (TcpSettleCall × TcpSettleAnswer)} (made : call.TcpCallsOf calls) {asked : TcpHostCall}
    {data : Slice U8} {out : List U8} (taken : (.inl (asked, data), .inl (.Taken, out)) ∈ calls)
    (leaves : TcpTop.LeavesCall nm asked) :
    row.incarnation.state = .TimeWait ∨ row.incarnation.state = .Listen := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have seat := TcpLayerTopJoin.slotSome_of_read p.storage.tcpLayer (related_counted rel) read
  have listens {handle : sockets.TcpHandle} {at_ e last}
      (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle at_ = ok (.Err e, last))
      (made : tcpListenCalls p.tcp before.sockets.tcp handle at_ = ok calls) : row.incarnation.state = .TimeWait :=
    let ⟨_, _, _, _, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries ran made
    (aborts_of_left unopened taken leaves).time_wait rel ⟨rfl, row, seat, named, owned, rfl⟩
  cases call with
  | listen _ _ _ answer _ ran =>
    rw [StackEffect.tcp_view_listen] at ran
    cases answer with
    | Ok _ => exact refused.elim
    | Err _ => exact .inl (listens ran made)
  | connect _ _ _ _ answer _ _ ran =>
    rw [StackEffect.tcp_view_connect] at ran
    cases answer with
    | Ok _ => exact refused.elim
    | Err _ =>
      obtain ⟨_, _, _, _, unopened⟩ := public_tcp_connect_err_calls p.storage.tcpEntries ran made
      exact (aborts_of_left unopened taken leaves).state read
  | accept listener minted _ _ _ ran =>
    have none_ (quiet : tcpAcceptCalls p.tcp p.udp before.sockets listener = ok []) : False := by
      cases Library.ok_inj (quiet.symm.trans made)
      cases taken
    cases accept_run ran with
    | port zero => exact (none_ (accept_unusable_no_call (named := minted) (.inl zero) ran)).elim
    | hopLimit _ zero => exact (none_ (accept_unusable_no_call (named := minted) (.inr zero) ran)).elim
    | stale row status => exact (none_ (accept_unknown_no_call (named := minted) row status ran)).elim
    | relistenRefused row status closed nothing listen _ usable =>
      exact .inl (listens listen ((tcpAcceptCalls_relisten row status closed nothing usable).symm.trans made))
    | _ => exact refused.elim
  | _ => exact refused.elim

/-- **Every call keeps it.** -/
theorem StandsWith.not_left_step {seen : List (PublicObservation p)} {step : Step} {items : List UdpItem}
    (stands : StandsWith o s n before m g r) (saw : call.Saw m next seen) (follows : m.Follows seen next)
    (reached : PublicReached p after next) (records : RecordsOf n next (r.and (recordsSeen seen items)))
    (shown : StepOf call step) (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (tcpNow : Nat) :
    DialsNotLeft (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro d (dialled : d ∈ told.dials) x member left
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have rel' := tcpRel_of_reached reached records (stands.holds.follows follows reached)
  obtain ⟨t, user, is, leaves⟩ := rel'.asked_of_userLeft (Uniq.mem_subLog member) left
  rw [recordOf_and] at member
  rcases List.mem_append.mp member with old | added
  · rcases dial_was_or_new stands.reached reached follows stands.records tells dialled with was | ⟨-, -, none_⟩
    · exact stands.notLeft d was x old left
    · rw [none_] at old
      cases old
  have entry := Uniq.mem_subLog added
  obtain ⟨_, _, _, _, crossed, -⟩ := TcpTop.left_entry rel rel' entry is leaves
  have told_ := tells.1
  rw [shown.said] at told_
  cases saw with
  | nothing | receiveLimit => cases crossed
  | tcp _ calls made steps _ _ onRecord =>
    have log : (recordsSeen (tcpRanSeen (p := p) steps calls) items).tcpLog = steps :=
      congrArg Records.tcpLog (recordsSeen_tcpRanSeen steps calls)
    have events : (recordsSeen (tcpRanSeen (p := p) steps calls) items).tcpEvents = tcpHostEvents calls :=
      congrArg Records.tcpEvents (recordsSeen_tcpRanSeen steps calls)
    obtain ⟨n', asked, data, out, taken, same, leaves⟩ := onRecord.left _ x t user (log ▸ entry) is leaves
    obtain rfl := tcpNameId_inj same
    have kinds : EndsName d.nm (userCallOf asked data .Taken out) := by
      cases asked with
      | Set _ setting =>
        cases setting with
        | R2Ms ms => exact (made.sets_options stands.table taken : False).elim
        | _ => exact leaves.elim
      | Close => cases leaves; exact .inl rfl
      | Abort => cases leaves; exact .inr (.inl rfl)
      | Release => cases leaves; exact .inr (.inr rfl)
      | _ => exact leaves.elim
    have fresh call nm h
        (opened : .opened call nm ∈ userCalls (recordsSeen (tcpRanSeen (p := p) steps calls) items).tcpEvents)
        (has : g.nm h = some nm) : False := by
      obtain ⟨numbered, _, read, named, -⟩ := stands.program.row_owns stands.table has
      exact subLog_ne_nil _ (TcpTop.row_named rel read named numbered)
        (fresh_name stands.reached reached follows stands.records opened)
    obtain ⟨was, refused⟩ := tells.left_by_refused fresh dialled (events ▸ mem_userCalls_answered taken) kinds
    obtain ⟨-, row, read, named, owned⟩ := stands.program.row_owns stands.table (stands.dials.each d was).nm
    rcases stands.refused_left read named owned (shown.said ▸ refused) made taken leaves with waits | listens
    · obtain ⟨y, inside, gone⟩ := rel.left_of_timeWait stands.table.listens read named waits
      exact stands.notLeft d was y inside gone
    · obtain ⟨_, _, _, _, opened⟩ := stands.syns.opened was
      exact rel.not_listen_of_active stands.table.listens read named opened listens
  | poll _ polls =>
    refine (userCalls_ne_nil crossed ?_).elim
    cases call <;> first | exact told_ | cases polls
  | taken => exact (userCalls_ne_nil crossed told_).elim
  | udp _ _ _ named | setting _ _ _ _ named | made _ _ _ _ named =>
    refine (userCalls_ne_nil crossed ?_).elim
    cases call <;> first | exact told_ | exact (named : False).elim

#print axioms StandsWith.not_left_step

end StackAccept
