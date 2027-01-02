import StackProofs.Lemmas.LeftOnly
import StackProofs.Lemmas.KeptBeside
import StackProofs.Top.Glue.PollNetTraceTcpRefusal
import TcpLayer.Top.Calls.RanNames
import TcpLayer.Top.Calls.RanRecord
import TcpLayer.Top.Calls.DialsNumbered
import TcpLayer.Top.Calls.LeftAlone

/-! # What TCP leaves alone, the answer each segment got, and the numbers of the dials

TCP leaves a packet alone only while it owes a reply or a reset (`TcpTop.taken_or_left_alone`), so its rules are
not finished then. And TCP's log has a segment as refused exactly when it is (`StackAccept.RefusedOnRecord`).
Each SYN of a dial has the number that the clock gave its row (`TcpTop.DialsStand`).
`TcpLeftRel` is TCP's relation with these clauses. A poll keeps them (`tcp_left_meets_rfc`), and so do
the host's calls, which offer TCP no packet (`TcpTop.CallsRan.stepped_left`). -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleEv TcpSettleCall TcpSettleAnswer LayerEvSettle OpenResolutionRelWithSettle)
open TcpProtoSpec.HostCalls (TcpHostConfig tcpBack tcpArrivalEvidence)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {log : List TcpSettleEv} {events : List LayerEvSettle}

/-- TCP's relation, and every packet TCP was given and left alone is one left while TCP was busy (`TcpTop.LeftBusy`),
and TCP's log has a segment as refused exactly when it is, and the dials stand. -/
def TcpLeftRel (mem : fictionet_layer_tcp.memory.Memory TM B G C O) (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (host : fictionet_layer_tcp.Tcp TM B G C O) (log : List TcpSettleEv)
    (events : List LayerEvSettle) : Prop :=
  OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events ∧
    StackAccept.LeftOnly (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
      (TcpTop.LeftBusy config key cookieKey deviceMtu) log events ∧
    StackAccept.RefusedOnRecord (TcpTop.tcpForm config key cookieKey deviceMtu) StackAccept.isRefusal log events ∧
    TcpTop.DialsStand mem laws config key cookieKey deviceMtu host log events

/-- A step of TCP that passes no packet and no refusal, and keeps the dials. -/
theorem TcpLeftRel.passes {host next : fictionet_layer_tcp.Tcp TM B G C O} {steps : List TcpSettleEv}
    {items : List LayerEvSettle} (live : TcpLeftRel mem laws config key cookieKey deviceMtu host log events)
    (after : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ steps) (events ++ items))
    (dials : TcpTop.DialsStand mem laws config key cookieKey deviceMtu next (log ++ steps) (events ++ items))
    (each : ∀ e ∈ items, StackAccept.PlainItem e) :
    TcpLeftRel mem laws config key cookieKey deviceMtu next (log ++ steps) (events ++ items) :=
  ⟨after, live.2.1.grows live.1.1 after.1 (.plain each),
    live.2.2.1.grows tcp_refuses_alone live.1.1 after.1 (.plain each), dials⟩

private theorem tcp_left_beside {memoryOf} :
    MeetsRfc (TcpLayerTopInv.tcpTakes mem) (TcpLayerTopJoin.tcpHostApiWithSettleOn mem memoryOf deviceMtu)
      (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
      (fun host log events => OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events ∧
        StackAccept.LeftOnly (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
          (TcpTop.LeftBusy config key cookieKey deviceMtu) log events ∧
        StackAccept.RefusedOnRecord (TcpTop.tcpForm config key cookieKey deviceMtu) StackAccept.isRefusal log events)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  refine StackAccept.MeetsRfc.beside TcpLayerTopJoin.tcp_meets_open_resolution_with_settle
    (fun before after call ⟨left, told⟩ => ⟨left.grows before after call,
      told.grows tcp_refuses_alone before after call⟩) ?_
  intro s l h now b rel evidence
  obtain ⟨s', es, _, ran, after, at_, on, rfl | ⟨rfl, held, control, _, before, later, rfl, mid, controlled, busy⟩⟩ :=
    TcpTop.taken_or_left_alone now b rel evidence
  · exact ⟨.Done, s', ran, trivial, .inl ⟨es, fun _ => after, at_, on, (fun held => by cases held), (fun _ up => by cases up)⟩⟩
  · exact ⟨.Done, s', ran, trivial, .inr ⟨rfl, .inr held, control, _, after,
      fun ⟨left, told⟩ => ⟨List.append_assoc .. ▸ (left.append_log.leave mid.1 controlled busy).append_log,
        told.left_alone tcp_refuses_alone rel.1 (StackAccept.kept_of_offered after.1) b⟩, at_, on⟩⟩

theorem tcp_left_meets_rfc {memoryOf} :
    MeetsRfc (TcpLayerTopInv.tcpTakes mem) (TcpLayerTopJoin.tcpHostApiWithSettleOn mem memoryOf deviceMtu)
      (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (TcpLeftRel mem laws config key cookieKey deviceMtu)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  unfold TcpLeftRel
  simpa only [and_assoc] using tcp_left_beside.restrict_log (TcpTop.dials_stand_keeps fun rel => rel.1)

/-- `TcpTop.CallsRan.stepped` with these clauses: the host's calls offer TCP no packet and hand none down. -/
theorem _root_.TcpTop.CallsRan.stepped_left {opens : Usize → Prop} {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpTop.CallsRan mem deviceMtu opens now host calls last)
    (live : TcpLeftRel mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLeftRel mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ TcpTop.callEvents calls) ∧
      (calls = [] → steps = []) ∧ TcpTop.CallsOnRecord log calls steps ∧
      TcpTop.TextStood mem laws config key cookieKey deviceMtu host log last (log ++ steps) ∧
      TcpTop.ListenersStand mem config key cookieKey deviceMtu host log last (log ++ steps) (events ++ TcpTop.callEvents calls) ∧
      (∀ from_,
        Stamped (TcpTop.tcpForm config key cookieKey deviceMtu) from_ now log →
        Stamped (TcpTop.tcpForm config key cookieKey deviceMtu) from_ now (log ++ steps)) := by
  obtain ⟨steps, after, quiet, onRecord, texts, stamped⟩ := ran.stepped live.1
  exact ⟨steps, live.passes after (ran.dials live.1 live.2.2.2 steps) fun e here => by
    obtain ⟨_, _, here⟩ := List.mem_flatMap.mp here
    simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl <;> trivial, quiet, onRecord, texts, ran.listeners live.1 after, stamped⟩

#print axioms tcp_left_meets_rfc
#print axioms TcpTop.CallsRan.stepped_left

end StackGlue.Poll
