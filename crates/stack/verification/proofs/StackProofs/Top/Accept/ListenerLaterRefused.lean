import StackProofs.Top.Accept.TcpRefusedOpen
import TcpLayer.Top.Calls.ResetStays

/-! # What refused a LISTEN on a closed socket refuses it later too

`StandsWith.listen_refused_closed`: a socket whose connection is CLOSED can't listen for want of names, or of room
for the reset of that connection. Later calls on other sockets change neither (`TellsTcp.later_not_listening`): no
reset leaves the queue in them (`OwedGrows`) and the row stays (`SameButReports`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {a b : p.State} {s : Settings} {n n' : Nat} {m m' : PublicModel p} {g g' told told' : Program}
  {r more : Records} {step : Step} {h : sockets.TcpHandle} {calls : List UserCall}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- Why a closed socket can't listen. -/
def ClosedRefused (s : Settings) (r : Records) (g : Program) (h : sockets.TcpHandle) : Prop :=
  NamesUsed r ∨ NoRoomForReset s r g h

theorem StandsWith.listen_refused_closed {opens : Usize → Prop} {endpoint : sockets.ListenEndpoint} {next : p.TcpTable}
    {made : List (TcpSettleCall × TcpSettleAnswer)}
    (stands : StandsWith codeOffsets s n a m g r) (minted : h.tag ≠ 0#u64)
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp a.sockets.tcp h endpoint = ok (.Err .InvalidState, next))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens a.sockets.tcp made next)
    (named : tcpListenCalls p.tcp a.sockets.tcp h endpoint = ok made)
    (rel : TcpTop.TcpRel TcpMem p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu (tcpAtMtu next.host s.mtu)
      (r.and more).tcpLog (r.and more).tcpEvents)
    (closed : ∀ nm row, g.nm h = some nm → (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      a.sockets.tcp.host.rows nm.row = ok (some row) → row.incarnation.state = .Closed) :
    ClosedRefused s (r.and more) g h := by
  refine (stands.listen_refused minted run ran named rel).imp_right fun why => why.resolve_right ?_
  rintro ⟨⟨nm, has, -⟩, open_⟩
  obtain ⟨-, row, read, -⟩ := stands.program.row_owns stands.table has
  exact open_ nm row has read (closed nm row has read)

/-- A LISTEN that was refused. For a wrong handle or port nothing is asked. -/
theorem TellsTcp.later_not_listening {at_ e}
    (tells : TellsTcp codeOffsets s r step calls g g' (.tcpListen h at_ (.Err e)))
    (stands : StandsWith codeOffsets s n a m told r) (after : StandsWith codeOffsets s n' b m' told' (r.and more))
    (why : e = .InvalidState → ClosedRefused s r g h ∧
      a.sockets.tcp.host.owed_len.val ≤ b.sockets.tcp.host.owed_len.val ∧
      ∀ nm, g.nm h = some nm → TcpTop.SameButReports TcpMem nm.row a.sockets.tcp.host b.sockets.tcp.host) :
    TellsTcp codeOffsets s (r.and more) step calls g g' (.tcpListen h at_ (.Err e)) := by
  obtain ⟨around, no, is⟩ := tells
  refine ⟨around, ?_, is⟩
  cases no with
  | handle unknown => exact .handle unknown
  | port zero => exact .port zero
  | busy | reset | names =>
    obtain ⟨why, grows, stays⟩ := why rfl
    rcases why with used | ⟨nm, st, has, state, waits, full⟩
    · exact .names (used.and more)
    · have same := stays nm has
      obtain ⟨st', state', waits', full'⟩ := TcpTop.reset_stays
        (tcpRel_of_reached stands.reached stands.records stands.holds)
        (tcpRel_of_reached after.reached after.records after.holds) ⟨same.count, same.row⟩ grows state waits full
      exact .reset ⟨nm, st', has, state', waits', full'⟩

end StackAccept
