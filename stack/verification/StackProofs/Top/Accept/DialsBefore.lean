import StackProofs.Top.Accept.DialsTold
import StackProofs.Top.Accept.RecordOf
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.UserCalls
import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Calls.NewName

/-! # The dials of a ledger before a call and after it

The name of a new dial is on no older event of TCP's record (`fresh_name`), so a dial after a call was there before it,
or its record begins in the call (`dial_was_or_new`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state state' : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {n : Nat} {r : Records}

/-- The name that an OPEN got in a call has nothing on the record before it. -/
theorem fresh_name (reached : PublicReached p state m) (there : PublicReached p state' next)
    (follows : m.Follows seen next) (records : RecordsOf n m r) {call : fictionet_interface_streams.tcp.TcpHostCall}
    {nm : fictionet_interface_streams.tcp.TcpName}
    (opened : .opened call nm ∈ userCalls (PublicObservation.tcps seen)) :
    recordOf r (tcpNameId nm) = [] := by
  obtain ⟨_, named⟩ := named_of_opened opened
  have rel := there.tcp
  unfold PublicTcpReached at rel
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at rel
  rw [recordOf, records.tcpLog]
  exact TcpTop.named_new reached.tcp.1 rel.1 (List.mem_filterMap.mpr ⟨_, named, rfl⟩)

/-- **A dial after a call** was there before it, or it is as long as the ledger then and its record begins in the call.
-/
theorem dial_was_or_new {items : List UdpItem} {o : Offsets} {s : Settings} {g told : Program} {step : Step}
    (reached : PublicReached p state m) (there : PublicReached p state' next) (follows : m.Follows seen next)
    (records : RecordsOf n m r)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) {d : Dial}
    (dialled : d ∈ told.dials) :
    d ∈ g.dials ∨ (d.got = g.got.length ∧ d.sent = g.sent.length ∧ recordOf r (tcpNameId d.nm) = []) :=
  (tells.dials.2.2.2 d dialled).imp_right fun ⟨got, sent, -, _, opened⟩ =>
    ⟨got, sent, fresh_name reached there follows records opened⟩

end StackAccept
