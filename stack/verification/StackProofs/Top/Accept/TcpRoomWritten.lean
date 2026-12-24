import StackProofs.Top.Accept.ProgramOfTcpTable
import StackProofs.Top.Accept.TcpReportsWritten

/-! # The ledger where the room of one TCP socket changes

* `ProgramOf.tcp_room`: a call wrote another room in the entry of a socket, and nothing else of the table.
* `ProgramOf.no_room`: the ledger alone takes a room away, of a socket that had none or that the program does not
  hold.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {handle : sockets.TcpHandle}

theorem ProgramOf.tcp_room (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64) {slot : Usize}
    {entry : sockets.TcpEntry} {next : p.TcpTable}
    (selected : StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp handle slot entry) {room : Usize} {count : U64}
    (written : TcpEntryWritten p.tcp before.sockets.tcp next slot entry
      { entry with room := room, room_epoch := count })
    {held : List U8} (left : held.length = if count = before.sockets.tcp.epoch then room.val else 0) :
    TcpTableOf o s (before.withTcp next).sockets { g with room := put g.room handle held } r := by
  have epoch : next.epoch = before.sockets.tcp.epoch := congrArg (·.epoch) written.frame
  have clock : next.now = before.sockets.tcp.now := congrArg (·.now) written.frame
  have forgets : ProgramOf o s (before.withTcp next)
      { g with room := put g.room handle held, settledAt := none } r := by
    refine program.frame_tcp rfl (sameTcpRows_of_written written rfl rfl rfl) (program.tcpPlaces.written written)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun h e named => ?_)
      program.limit program.anyIp program.now program.addrs (program.given.frame rfl rfl rfl)
      (program.tcpNow.trans (congrArg (·.val) clock.symm)) nofun
    rcases tcpNamed_of_written selected written rfl named with ⟨rfl, rfl⟩ | ⟨ne, named⟩
    · have was := program.tcp h entry (tcpNamed_of_selected minted selected)
      exact ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned, was.options, by
        show (put g.room h held h).length = if count = next.epoch then room.val else 0
        rw [epoch]; simpa [put] using left⟩
    · have was := program.tcp h e named
      exact ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned, was.options, by
        show (put g.room handle held h).length = if e.room_epoch = next.epoch then e.room.val else 0
        rw [epoch]; simpa [put, ne] using was.room⟩
  exact forgets.tcpTable.same
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ProgramOf.no_room (program : ProgramOf o s before g r) (none_ : handle ∈ g.tcps → g.room handle = []) :
    ProgramOf o s before { g with room := put g.room handle [] } r := by
  refine program.frame_tcp rfl ⟨fun _ e at_ => ⟨e, at_, rfl, rfl, rfl⟩, fun _ e at_ => ⟨e, at_, rfl, rfl, rfl⟩⟩
    program.tcpPlaces ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    program.limit program.anyIp program.now program.addrs (program.given.frame rfl rfl rfl) program.tcpNow
    program.settled
  intro h e named
  have was := program.tcp h e named
  have same : put g.room handle [] h = g.room h := by
    unfold put
    split
    · next is => subst is; exact (none_ ((program.tcps h).mpr ⟨e, named⟩)).symm
    · rfl
  exact ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned, was.options, by
    show (put g.room handle [] h).length = _
    rw [same]; exact was.room⟩

#print axioms ProgramOf.tcp_room
#print axioms ProgramOf.no_room

end StackAccept
