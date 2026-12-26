import LinkLayer.Top.Form.Agree
import RfcFormLinkWorth.Runs
import StackProofs.Acceptance.Rules
import StackProofs.Top.Accept.HopCooled
import StackProofs.Top.Accept.LinkLog
import StackProofs.Top.Glue.PollSegmentsPlaced

/-! # A segment lost below was lost for a hop that did not answer

`LostPlaced s r`: each segment that TCP's record has as lost for a local network error is a SEND that IP's record has as
refused for a next hop whose lookup had failed. One refused for its size is over the limit that the refusal names, and none
is refused for a neighbor that did not answer. It stands before the first call, and every call keeps it
(`CallRan.lostPlaced`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open LinkLayerForm StackGlue.Poll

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

/-- A lookup that failed in one run of Link's record failed in each, and stays failed. -/
theorem LookupFailed.lost {s : Settings} {log : List LinkConfigEv} {more : List LinkEvent} {q : LinkConfigState}
    {hop : List UInt8} (runs : Machines.Rfc.Runs (· = linkConfigInit s.link) (LinkConfigStep s.link) log q)
    (failed : LookupFailed s.link (log.map .of) (.of q) hop) : LookupLost s (log.map .of ++ more) hop := by
  refine LookupLost.more (fun x record => ?_) _
  obtain ⟨_, rfl, again⟩ := runs_back runs record
  exact { failed with told := failed.told.imp_left (linkConfigRuns_agree runs again).2.owedUp_perm.mem_iff.mp }

/-- What the records say of a segment that TCP has as refused below. -/
structure LostPlaced (s : Settings) (r : Records) : Prop where
  /-- One lost for a local network error is a SEND that IP has as refused, for a hop whose lookup failed. -/
  away : ∀ nm pair tx more, .unsentSeg nm pair tx more (.refused .localNetwork) true ∈ project r.tcpLog →
    ∃ hop, IpRefused s.ip r.ipLog .localNetwork pair hop ∧ LookupLost s r.linkLog hop
  /-- One refused for its size is over the limit it was told, no less than the floor of a path. -/
  large : ∀ e ∈ project r.tcpLog, ∀ pair tx, TooLarge pair tx e → OverNamed s.ip.mtu.val pair.remoteSocket.address tx e
  /-- None was refused for a neighbor that did not answer: Link reports that by itself. -/
  reached : ∀ nm pair tx more why lost, .unsentSeg nm pair tx more why lost ∈ project r.tcpLog →
    IpRefusal.below (Message := fictionet_interface_datagrams.IcmpMessage) why ≠ .sendError .addressUnreachable6

theorem LostPlaced.start (s : Settings) : LostPlaced s {} :=
  ⟨fun _ _ _ _ here => (List.not_mem_nil here).elim, fun _ here => (List.not_mem_nil here).elim,
    fun _ _ _ _ _ _ here => (List.not_mem_nil here).elim⟩

end StackAccept
