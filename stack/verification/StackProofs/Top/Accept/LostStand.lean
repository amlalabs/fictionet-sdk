import RfcFormLinkWorth.Runs
import StackProofs.Top.Accept.HopCooled
import StackProofs.Top.Glue.PollSegmentsPlaced

/-! # A segment lost below was lost for a hop that did not answer

`LostPlaced s r`: each segment that TCP's record has as lost for a local network error is a SEND that IP's record has as
refused for a next hop, and over IPv4 the lookup of that hop had failed. It stands before the first call, and every call
keeps it (`CallRan.lostPlaced`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open StackAcceptJoin StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- The lookup of `hop` failed on Link's record. -/
def LookupLost (s : Settings) (log : List LinkEvent) (hop : List UInt8) : Prop :=
  ∀ x, Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) log x → LookupFailed s.link log x hop

theorem LookupLost.more {s : Settings} {log : List LinkEvent} {hop : List UInt8} (lost : LookupLost s log hop)
    (more : List LinkEvent) : LookupLost s (log ++ more) hop := by
  induction more using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton more e ih =>
    intro x runs
    rw [← List.append_assoc] at runs ⊢
    obtain ⟨_, runs, step⟩ := _root_.Link.Calls.Logs.runs_last runs
    exact (ih _ runs).step step

/-- Each segment that TCP has as lost is a SEND that IP has as refused, over IPv4 for a hop whose lookup failed. -/
def LostPlaced (s : Settings) (r : Records) : Prop :=
  ∀ nm pair tx more, .unsentSeg nm pair tx more (.refused .localNetwork) true ∈ project r.tcpLog →
    ∃ hop, IpRefused s.ip r.ipLog pair hop ∧ ((∃ a, pair.remoteSocket.address = .v4 a) → LookupLost s r.linkLog hop)

theorem LostPlaced.start (s : Settings) : LostPlaced s {} := fun _ _ _ _ here => (List.not_mem_nil here).elim

#print axioms LookupLost.more

end StackAccept
