import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.ReadsTcpStatusFlags
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpReadable
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLive

/-! # The status of a TCP socket: the row its connection is on

`tcpStatus_seen`: a status answered for a socket that names a connection is read off the row of that
connection (`TcpLiveStatus`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpName)
open Machines.Storage StackEffect.StorageSliceVec
open TcpLayerTopInv (bufLaw)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records}

/-- What a status says is read off this row, which holds the connection `nm`. -/
structure TcpSeen (p : PublicProfile) (before : p.State) (g : Program) (handle : sockets.TcpHandle) (nm : TcpName)
    (entry : sockets.TcpEntry) (row : conn.Conn p.B p.G) (status : sockets.tcp.TcpStatus) : Prop where
  at_ : TcpLiveAt p.tcp before.sockets.tcp handle nm.row entry row
  generation : row.generation = nm.generation
  numbered : nm.generation ≠ 0#u64
  socket : TcpSocketOf before.sockets g handle entry
  said : TcpLiveStatus (bufLaw p.storage.tcpLayer) (g.tcpMemory handle) entry row status

/-- An answered status is that of a socket of the table. -/
theorem tcpStatus_at {handle : sockets.TcpHandle} {status : sockets.tcp.TcpStatus}
    (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok status)) :
    ∃ slot entry, TcpSocketAt p.tcp before.sockets.tcp handle slot entry := by
  refine (tcpSocketAt_or_refused p.storage.tcpEntries before.sockets.tcp handle).resolve_left fun refused => ?_
  have none_ := (tcpSockets_observations_refused 0#usize (Array.to_slice (Std.Array.empty U8)) refused).1
  cases Library.ok_inj (ran.symm.trans none_)

/-- The entry a handle is at has it named. -/
theorem tcpNamed_of_at {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize}
    {entry : sockets.TcpEntry} (place : TcpSocketAt p.tcp before.sockets.tcp handle slot entry) :
    TcpNamed before.sockets handle entry :=
  let ⟨es, read, here⟩ := place.entryAt
  ⟨minted, ⟨es, read, by rw [← place.place]; exact here⟩, place.tag⟩

theorem tcpStatus_seen (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {nm : TcpName} (hasNm : g.nm handle = some nm)
    {status : sockets.tcp.TcpStatus}
    (memory : g.memory s r handle = g.tcpMemory handle)
    (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok status)) :
    ∃ entry row, TcpSeen p before g handle nm entry row status := by
  obtain ⟨slot, entry, place⟩ := tcpStatus_at ran
  obtain ⟨es, read, here⟩ := place.entryAt
  have socket := stands.program.tcp handle entry (tcpNamed_of_at minted place)
  have cast_ : UScalar.cast .Usize handle.row = slot :=
    UScalar.eq_of_val_eq ((handleRow_val handle.row).trans place.place.symm)
  have is := socket.nm.symm.trans hasNm
  rw [cast_] at is
  cases opened : entry.opened with
  | none => rw [opened] at is; cases is
  | some generation =>
    rw [opened] at is
    obtain rfl : (⟨slot, generation⟩ : TcpName) = nm := Option.some.inj is
    obtain ⟨row, there⟩ := stands.table.seated.row es read slot entry here
    have held := stands.table.named es read slot entry row here socket.named there
    rw [opened] at held
    have same : row.generation = generation := held.generation
    obtain ⟨_, _, _, rowAt⟩ := there
    have at_ : TcpLiveAt p.tcp before.sockets.tcp handle slot entry row :=
      { place with opened := by rw [opened, same], rowAt := rowAt, owned := held.owned }
    have rel := tcpRel_of_reached stands.reached stands.records stands.holds
    have wf := TcpTop.row_wf_of_rel rel rowAt held.owned
    obtain ⟨status', ran', said⟩ := tcpSockets_status_live p.storage.tcpLayer at_ wf.1
    cases Library.ok_inj (ran.symm.trans ran')
    have sized : TcpProtoSpec.HostCalls.rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host.rows
        slot.val = g.tcpMemory handle := by
      rw [TcpTop.row_places_of_rel rel rowAt held.owned, ← memory, Program.memory, hasNm, ← same]; rfl
    rw [sized] at said
    exact ⟨entry, row, at_, same, fun zero => held.numbered (congrArg some zero), socket, said⟩

/-- The connection holds the row. -/
theorem TcpSeen.owns {handle : sockets.TcpHandle} {nm : TcpName} {entry : sockets.TcpEntry} {row : conn.Conn p.B p.G}
    {status : sockets.tcp.TcpStatus} (seen : TcpSeen p before g handle nm entry row status) :
    TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm :=
  ⟨seen.numbered, row, seen.at_.rowAt, seen.generation, seen.at_.owned⟩

/-- The unread octets of the row are the two runs `readable` gives. -/
theorem TcpSeen.runs (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} {nm : TcpName} {entry : sockets.TcpEntry} {row : conn.Conn p.B p.G}
    {status : sockets.tcp.TcpStatus} (seen : TcpSeen p before g handle nm entry row status) :
    ∃ first second, stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm =
        ok (first, second) ∧ (first.val ++ second.val).length = status.recv_queue.val := by
  have wf := TcpTop.row_wf_of_rel (tcpRel_of_reached stands.reached stands.records stands.holds) seen.at_.rowAt seen.at_.owned
  obtain ⟨first, second, run, runs⟩ := seen.at_.readable p.storage.tcpLayer wf.2.1
  refine ⟨first, second, ?_, ?_⟩
  · rw [seen.generation] at run; exact run
  · rw [seen.said.recv_queue, ← runs.total, List.length_append]

#print axioms tcpStatus_seen

end StackAccept
