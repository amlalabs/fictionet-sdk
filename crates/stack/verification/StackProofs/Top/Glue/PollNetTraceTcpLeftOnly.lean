import StackProofs.Lemmas.LeftOnly
import StackProofs.Lemmas.KeptBeside
import StackProofs.Top.Glue.PollNetTraceTcpRefusal
import StackProofs.Top.Glue.PollTcpHostRanRelated
import TcpLayer.Top.Calls.LeftAlone

/-! # What TCP leaves alone, and the answer each segment got

TCP leaves a packet alone only while it owes a reply it queued (`TcpTop.taken_or_left_alone`), so its rules are
not finished then. And TCP's log has a segment as refused exactly when it is (`StackAccept.RefusedOnRecord`).
`TcpLeftRel` is TCP's relation with these clauses. A poll keeps them (`tcp_left_meets_rfc`), and so do
the host's calls, which offer TCP no packet (`TcpHostRan.stepped_left`). -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleEv TcpSettleCall TcpSettleAnswer LayerEvSettle OpenResolutionRelWithSettle)
open TcpProtoSpec.HostCalls (tcpBack tcpArrivalEvidence)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {log : List TcpSettleEv} {events : List LayerEvSettle}

/-- TCP's relation, and every packet TCP was given and left alone is a control packet left while TCP's rules were
not finished, and TCP's log has a segment as refused exactly when it is. -/
def TcpLeftRel (mem : fictionet_layer_tcp.memory.Memory TM B G C O) (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (config : fictionet_layer_tcp.memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (host : fictionet_layer_tcp.Tcp TM B G C O) (log : List TcpSettleEv)
    (events : List LayerEvSettle) : Prop :=
  OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events ∧
    StackAccept.LeftOnly (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
      (fun log _ => ¬ (TcpTop.tcpForm config key cookieKey deviceMtu).Finished log) log events ∧
    StackAccept.RefusedOnRecord (TcpTop.tcpForm config key cookieKey deviceMtu) StackAccept.isRefusal log events

/-- A step of TCP that passes no packet and no refusal keeps both clauses. -/
theorem TcpLeftRel.passes {host next : fictionet_layer_tcp.Tcp TM B G C O} {steps : List TcpSettleEv}
    {items : List LayerEvSettle} (live : TcpLeftRel mem laws config key cookieKey deviceMtu host log events)
    (after : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ steps) (events ++ items))
    (each : ∀ e ∈ items, StackAccept.PlainItem e) :
    TcpLeftRel mem laws config key cookieKey deviceMtu next (log ++ steps) (events ++ items) :=
  ⟨after, live.2.1.grows live.1.1 after.1 (.plain each),
    live.2.2.grows tcp_refuses_alone live.1.1 after.1 (.plain each)⟩

theorem tcp_left_meets_rfc :
    MeetsRfc (TcpLayerTopInv.tcpTakes mem) (TcpLayerTopJoin.tcpHostApiWithSettleOn mem deviceMtu)
      (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (TcpLeftRel mem laws config key cookieKey deviceMtu)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  refine StackAccept.MeetsRfc.beside TcpLayerTopJoin.tcp_meets_open_resolution_with_settle
    (fun before after call ⟨left, told⟩ => ⟨left.grows before after call,
      told.grows tcp_refuses_alone before after call⟩) ?_
  intro s l h now b rel evidence
  obtain ⟨s', ran, ⟨es, after, at_, on⟩ | ⟨owes, control, unfinished, es, after, at_, on⟩⟩ :=
    TcpTop.taken_or_left_alone now b rel evidence
  · exact ⟨.Done, s', ran, trivial, .inl ⟨es, fun _ => after, at_, on, nofun, nofun⟩⟩
  · exact ⟨.Done, s', ran, trivial,
      .inr ⟨rfl, owes, control, es, after,
        fun ⟨left, told⟩ => ⟨(left.leave rel.1 control unfinished).append_log,
          told.left_alone tcp_refuses_alone rel.1 (StackAccept.kept_of_offered after.1) b⟩, at_, on⟩⟩

/-- `TcpHostRan.stepped` with these clauses: the host's calls offer TCP no packet and hand none down. -/
theorem TcpHostRan.stepped_left {opens : Usize → Prop} {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpLeftRel mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLeftRel mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ tcpHostEvents calls) ∧
      (calls = [] → steps = []) ∧ CallsOnRecord log calls steps ∧
      TcpTop.TextStood mem laws config key cookieKey deviceMtu host log last (log ++ steps) ∧
      (∀ from_,
        Stamped (TcpTop.tcpForm config key cookieKey deviceMtu) from_ now log →
        Stamped (TcpTop.tcpForm config key cookieKey deviceMtu) from_ now (log ++ steps)) := by
  obtain ⟨steps, after, rest⟩ := ran.stepped live.1
  exact ⟨steps, live.passes after fun e here => by
    obtain ⟨_, _, here⟩ := List.mem_flatMap.mp here
    simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl <;> trivial, rest⟩

#print axioms tcp_left_meets_rfc
#print axioms TcpHostRan.stepped_left

end StackGlue.Poll
