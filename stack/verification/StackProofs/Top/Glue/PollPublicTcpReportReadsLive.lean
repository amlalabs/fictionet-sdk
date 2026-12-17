import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import StackProofs.Top.Glue.PollPublicTcpLifecycleLifts
import StackProofs.Top.Glue.PollMixedAppliedRoutes

/-! # The public state after a read of a TCP report

The read changes one entry of the TCP socket table. The joined layers and every
relation over them stand as they were, at the same joined state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- What the literal call consumed. -/
theorem NativeTcpReportRead.observe (law : SliceLawful EntriesRef EntriesMut) {before after : State}
    (call : NativeTcpReportRead tcp before after) : call.Observation := by
  cases call with
  | icmpError _ _ ran _ => exact .of_run law ran
  | abandoned _ _ ran _ => exact .of_run law ran

/-- A read that returned the same table kept everything. -/
theorem TcpReportReadKeeps.of_same {before after : State} (same : after = before) :
    TcpReportReadKeeps tcp before after := by
  subst same
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, .refl tcp _⟩

/-- A write over one entry that keeps its naming keeps the rest of the state. -/
theorem TcpEntryWritten.keeps {before after : State} {slot : Usize} {entry next : sockets.TcpEntry}
    (written : TcpEntryWritten tcp before.sockets.tcp after.sockets.tcp slot entry next)
    (rest : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } })
    (state : next.state = entry.state) (tag : next.tag = entry.tag) (generation : next.generation = entry.generation) :
    TcpReportReadKeeps tcp before after := by
  refine ⟨rest, by rw [rest], by rw [rest], by rw [rest], by rw [written.frame], written.frame,
    written.row_of tag, fun entries read => ?_⟩
  obtain ⟨old, new, readOld, readNew, length, atNew, others⟩ := written.other
  obtain rfl := Library.ok_inj (read.symm.trans readOld)
  obtain ⟨_, _, read', _, atOld, _⟩ := written.table
  obtain rfl := Library.ok_inj (read.symm.trans read')
  refine ⟨new, readNew, length, fun i was is_ was_ is => ?_⟩
  by_cases row : i = slot
  · subst row
    obtain rfl := Option.some.inj (atOld.symm.trans was_)
    obtain rfl := Option.some.inj (atNew.symm.trans is)
    exact ⟨state, tag, generation⟩
  · obtain rfl := Option.some.inj (was_.symm.trans ((others i row).symm.trans is))
    exact ⟨rfl, rfl, rfl⟩

/-- What the literal call kept. -/
theorem NativeTcpReportRead.keeps (law : SliceLawful EntriesRef EntriesMut) {before after : State}
    (call : NativeTcpReportRead tcp before after) : TcpReportReadKeeps tcp before after := by
  obtain ⟨rest, written⟩ : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } } ∧
      (after.sockets.tcp = before.sockets.tcp ∨ ∃ slot entry next,
        TcpEntryWritten tcp before.sockets.tcp after.sockets.tcp slot entry next ∧
        next.state = entry.state ∧ next.tag = entry.tag ∧ next.generation = entry.generation) := by
    cases call with
    | icmpError _ _ ran rest => exact ⟨rest, (TcpIcmpErrorRead.of_run law ran).same_or_written⟩
    | abandoned _ _ ran rest => exact ⟨rest, (TcpAbandonedRead.of_run law ran).same_or_written⟩
  rcases written with same | ⟨_, _, _, written, state, tag, generation⟩
  · exact .of_same (rest.trans (by rw [same]))
  · exact written.keeps rest state tag generation

/-- The step that the applied-routes history reads. -/
theorem TcpReportReadKeeps.deferredObservation {before after : State}
    (keeps : TcpReportReadKeeps tcp before after) :
    PublicMixedDeferredObservation driver tcp udp before after :=
  .socket (by rw [keeps.ifaceState]) (by rw [keeps.ifaceState]) (by rw [keeps.ifaceState]) keeps.dev

/-- The live poll state stands at the same joined layers, with the same calls
made, for any `live` that reads the sockets only through the TCP host and UDP. -/
theorem TcpReportReadKeeps.live {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    (reads : ∀ s ss ss' control joined, ss'.tcp.host = ss.tcp.host → ss'.udp = ss.udp →
      live s ss control joined → live s ss' control joined)
    {initial joined : Layers} {control : Control} {before after : State}
    (keeps : TcpReportReadKeeps tcp before after)
    (reached : PollLiveStateByRows tcp udp api live initial before.ifaceState before.sockets control joined) :
    PollLiveStateByRows tcp udp api live initial after.ifaceState after.sockets control joined := by
  rw [keeps.ifaceState]
  refine ⟨⟨keeps.host ▸ reached.related.1, ?_⟩, reached.prior, reached.lastNowLeMax, reached.clockMicros,
    reached.linkDue, ⟨keeps.host ▸ reached.quiet.1, keeps.udp ▸ reached.quiet.2⟩,
    reads _ _ _ _ _ keeps.host keeps.udp reached.startLive⟩
  rw [reached.related.2]
  simp only [joinedView, withTcpRows, keeps.host, keeps.udp]

end StackGlue.Poll
