import StackProofs.Top.Accept.RecordOf
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Calls.ReportedNamed

/-! # TCP reports nothing on a connection that is not on its record -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec.HostCalls (tcpNameId toHostLog)
open TcpProtoSpec.HostForm (names)
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem no_report_unnamed {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) {nm : fictionet_interface_streams.tcp.TcpName}
    (unnamed : recordOf r (tcpNameId nm) = []) : reportsOn nm r.tcpEvents = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun e there => Option.eq_none_iff_forall_ne_some.mpr fun _ is => ?_
  suffices named : tcpNameId nm ∈ names (toHostLog (project r.tcpLog)) from TcpProtoSpec.HostForm.subLog_ne_nil _ named unnamed
  rw [records.tcpEvents] at there
  rw [records.tcpLog]
  split at is
  · split at is
    · rename_i same; exact same ▸ TcpTop.reported_named reached.tcp.1 (.inl there)
    · cases is
  · split at is
    · rename_i same; exact same ▸ TcpTop.reported_named reached.tcp.1 (.inr there)
    · cases is
  · cases is

end StackAccept
