import RfcFormLinkWorth.Runs
import StackProofs.Acceptance.Rules
import StackProofs.Top.Accept.HopCooled
import StackProofs.Top.Glue.PollSegmentsPlaced

/-! # A segment lost below was lost for a hop that did not answer

`LostPlaced s r`: each segment that TCP's record has as lost for a local network error is a SEND that IP's record has as
refused for a next hop, and over IPv4 the lookup of that hop had failed. One refused for its size over IPv4 is over the limit
that the refusal names, and none is refused for a neighbor that did not answer. It stands before the first call, and every
call keeps it (`CallRan.lostPlaced`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open StackGlue.Poll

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

/-- What the records say of a segment that TCP has as refused below. -/
structure LostPlaced (s : Settings) (r : Records) : Prop where
  /-- One lost for a local network error is a SEND that IP has as refused, over IPv4 for a hop whose lookup failed. -/
  away : ∀ nm pair tx more, .unsentSeg nm pair tx more (.refused .localNetwork) true ∈ project r.tcpLog →
    ∃ hop, IpRefused s.ip r.ipLog .localNetwork pair hop ∧
      ((∃ a, pair.remoteSocket.address = .v4 a) → LookupLost s r.linkLog hop)
  /-- One refused for its size over IPv4 is over the limit it was told, no less than the floor of a path. -/
  large : ∀ e ∈ project r.tcpLog, ∀ pair tx, TooLarge pair tx e → (∃ a, pair.remoteSocket.address = .v4 a) →
    OverNamed s.ip.mtu.val tx e
  /-- A bare IPv6 send on a supporting device has only a path size limit, with no local network refusal. -/
  bare6 : s.link.bareIp = true → 1280 ≤ s.ip.mtu.val → ∀ e ∈ project r.tcpLog, ∀ pair tx,
    (∃ a, pair.remoteSocket.address = .v6 a) →
    (TooLarge pair tx e → ∃ limit, .sizeRefusal limit ∈ e.below ∧ limit < tx.bytes.length ∧ 1280 ≤ limit + 40) ∧
    (∀ nm more lost, e ≠ .unsentSeg nm pair tx more (.refused .localNetwork) lost)
  /-- None was refused for a neighbor that did not answer: Link reports that by itself. -/
  reached : ∀ nm pair tx more why lost, .unsentSeg nm pair tx more why lost ∈ project r.tcpLog →
    IpRefusal.below (Message := fictionet_interface_datagrams.IcmpMessage) why ≠ .sendError .addressUnreachable6

theorem LostPlaced.start (s : Settings) : LostPlaced s {} :=
  ⟨fun _ _ _ _ here => (List.not_mem_nil here).elim, fun _ here => (List.not_mem_nil here).elim,
    fun _ _ _ here => (List.not_mem_nil here).elim,
    fun _ _ _ _ _ _ here => (List.not_mem_nil here).elim⟩

end StackAccept
