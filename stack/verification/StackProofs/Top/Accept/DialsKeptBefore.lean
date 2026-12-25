import StackProofs.Top.Accept.RecordOf
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.UserCalls
import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Calls.NewName

/-! # The dials of a ledger before a call and after it

A call leaves the dials it does not end, and a `connect` adds one (`Tells.dials`). The name of the new one is on no older
event of TCP's record (`fresh_name`), so a dial after the call was there before it, or its record begins in the call
(`dial_was_or_new`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- **A dial after a call** is one the ledger had, or the one the call made, as long as `got` and `sent` then. No call
tells of a frame. -/
theorem Tells.dials {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.got = g.got ∧ told.sent = g.sent ∧ ∀ d ∈ told.dials, d ∈ g.dials ∨
      (d.got = g.got.length ∧ d.sent = g.sent.length ∧ ∃ call, .opened call d.nm ∈ userCalls more.tcpEvents) := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  cases call <;> try exact (ti rfl) ▸ ⟨rfl, rfl, fun _ => .inl⟩
  case tcpAccept listener answer kept =>
    rcases answer with (_ | _) | _ <;> grind [TellsTcp, NextRow, Relisted, OpensOnce, Program.opened]
  case tcpClose h answer => cases answer <;> grind [TellsTcp, Program.ending]
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tt tu
      grind [Program.opened, Program.withoutTcp, Program.withoutUdp, Program.ending, OpensOnce]

variable {p : PublicProfile} {state state' : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {n : Nat} {r : Records}

/-- The name that an OPEN got in a call has nothing on the record before it. -/
theorem fresh_name (reached : PublicReached p state m) (there : PublicReached p state' next)
    (follows : m.Follows seen next) (records : RecordsOf n m r) {call : fictionet_interface_streams.tcp.TcpHostCall}
    {nm : fictionet_interface_streams.tcp.TcpName} (opened : .opened call nm ∈ userCalls (PublicObservation.tcps seen)) :
    recordOf r (tcpNameId nm) = [] := by
  obtain ⟨_, named⟩ := named_of_opened opened
  have rel := there.tcp
  unfold PublicTcpReached at rel
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at rel
  rw [recordOf, records.tcpLog]
  exact TcpTop.named_new reached.tcp.1 rel.1 (List.mem_filterMap.mpr ⟨_, named, rfl⟩)

/-- **A dial after a call** was there before it, or it is as long as the ledger then and its record begins in the call. -/
theorem dial_was_or_new {items : List UdpItem} {o : Offsets} {s : Settings} {g told : Program} {step : Step}
    (reached : PublicReached p state m) (there : PublicReached p state' next) (follows : m.Follows seen next)
    (records : RecordsOf n m r)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) {d : Dial}
    (dialled : d ∈ told.dials) :
    d ∈ g.dials ∨ (d.got = g.got.length ∧ d.sent = g.sent.length ∧ recordOf r (tcpNameId d.nm) = []) :=
  (tells.dials.2.2 d dialled).imp_right fun ⟨got, sent, _, opened⟩ =>
    ⟨got, sent, fresh_name reached there follows records opened⟩

end StackAccept
