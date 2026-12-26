import StackProofs.Acceptance.LinkRules
import StackProofs.Top.Glue.PollSegmentsPlaced

/-! # A segment lost below was lost for a hop that did not answer

`LostPlaced s r`: each segment that TCP's record has as lost for a local network error is a SEND that IP's record has as
refused for a next hop, and over IPv4 Link held that hop back at some time, since its lookup had failed. It stands
before the first call, and every call keeps it (`CallRan.lostPlaced`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open StackAcceptJoin StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- The lookup of `hop` had failed at some time on Link's record, and Link held the next one back. -/
def Cooled (s : Settings) (log : List LinkEvent) (hop : List UInt8) : Prop :=
  ∃ past, past <+: log ∧ ∃ x, Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) past x ∧
    ∃ til, (hop, til) ∈ x.state.failed4

/-- Each segment that TCP has as lost is a SEND that IP has as refused, over IPv4 for a hop that Link held back. -/
def LostPlaced (s : Settings) (r : Records) : Prop :=
  ∀ nm pair tx more, .unsentSeg nm pair tx more (.refused .localNetwork) true ∈ project r.tcpLog →
    ∃ hop, IpRefused s.ip r.ipLog pair hop ∧
      ((∃ a, pair.remoteSocket.address = .v4 a) → hop.length = 4 ∧ Cooled s r.linkLog hop)

theorem LostPlaced.start (s : Settings) : LostPlaced s {} := fun _ _ _ _ here => (List.not_mem_nil here).elim

theorem Cooled.mono {s : Settings} {log : List LinkEvent} {hop : List UInt8} (cooled : Cooled s log hop)
    (more : List LinkEvent) : Cooled s (log ++ more) hop :=
  cooled.imp fun _ => And.imp_left (·.trans (List.prefix_append ..))

end StackAccept
