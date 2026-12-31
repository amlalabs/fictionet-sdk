import StackProofs.Acceptance.Listeners
import StackProofs.Top.Accept.DialsBefore
import TcpLayer.Top.Calls.OpenedNames

/-! # A socket that listened in a call has a connection of that call

The list of a listener can come back to a socket. `accept` met it closed the first time and had it listen again, so at
the second visit its connection is one that the records before the call don't have, and those after it do
(`OpenedSince`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state state' : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {n : Nat} {now r : Records} {nm : fictionet_interface_streams.tcp.TcpName}

/-- A name of a log has an event there. -/
private theorem record_of_named {Message : Type} {nm : Nat} {log : List (HostEv Message)} (named : nm ∈ names log) :
    subLog nm log ≠ [] := by
  induction log with
  | nil => cases named
  | cons e rest ih => cases e <;> grind [names, subLog]

/-- The name that an OPEN got in a call is on the record after the call, and was not before it. -/
theorem openedSince_of_opened (reached : PublicReached p state m) (there : PublicReached p state' next)
    (follows : m.Follows seen next) (before : RecordsOf n m now) (after : RecordsOf n next r)
    {call : fictionet_interface_streams.tcp.TcpHostCall}
    (opened : .opened call nm ∈ userCalls (PublicObservation.tcps seen)) : OpenedSince r now nm := by
  refine ⟨fun named => record_of_named named (fresh_name reached there follows before opened), ?_⟩
  have rel := there.tcp
  unfold PublicTcpReached at rel
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at rel
  obtain ⟨_, named⟩ := named_of_opened opened
  have on : tcpNameId nm ∈ names (toHostLog (project (m.tcpLog ++ PublicObservation.tcpSteps seen))) := by
    rw [TcpLayerTopJoin.project_append]
    exact TcpLayerTopJoin.mem_names_of_nameGiven
      (TcpLayerTopJoin.nameGiven_append.mpr (.inr (TcpTop.TcpRel.given_of_named reached.tcp.1 rel.1 named)))
  rw [← follows.tcpLog, ← after.tcpLog] at on
  exact on

/-- **A socket that listened** in a part of a call has, after that part, a connection of the call. -/
theorem TellsTcp.openedSince {o : Offsets} {s : Settings} {r' : Records} {step : Step} {calls : List UserCall}
    {g g' : Program} {h : sockets.TcpHandle} {at_ : sockets.ListenEndpoint}
    (tells : TellsTcp o s r' step calls g g' (.tcpListen h at_ (.Ok ())))
    (opens : ∀ call nm, .opened call nm ∈ calls → OpenedSince r now nm) :
    ∃ nm, g'.nm h = some nm ∧ OpenedSince r now nm := by
  obtain ⟨-, call, nm, ⟨_, _, rfl, -⟩, -, rfl, -⟩ := tells
  exact ⟨nm, by simp [Program.opened, put], opens call nm (List.mem_append_right _ List.mem_cons_self)⟩

end StackAccept
