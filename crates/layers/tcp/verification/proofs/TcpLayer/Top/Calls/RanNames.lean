import TcpLayer.Top.Calls.DialsInPlace
import TcpLayer.Top.Calls.ListenersInPlace
import TcpLayer.Top.Calls.ListenersStood
import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Join.PlacesAfter
import TcpLayer.Top.Ran.Holders

/-! # What a run of calls keeps of the names of TCP's log

* `CallsRan.nameKept`: a connection that is over stays over, and one that its user ended stays ended.
* `CallsRan.dials`: each dial keeps its number, and the host marks one that has none yet.
* `CallsRan.numbered` and `CallsRan.listeners`: the numbers of the connections of listeners stand. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpRan (RowStep)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : Tcp M Bf Rn Rw Ow} {calls : Ran} {log : List TcpSettleEv} {events : List LayerEvSettle} {nm : TcpName}

theorem CallsRan.nameKept (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) : NameKept mem host last nm := by
  refine ran.walk live (P := fun host log _ _ => tcpNameId nm ∈ names (toHostLog (project log)) → NameKept mem host last nm)
    (fun _ _ => .refl _) (fun live did _ _ _ ih named => .trans ?_ (ih (named_append named))) named
  rcases did.holders with ⟨held, -⟩ | ⟨_, _, -, called⟩
  · exact .of_holders held
  · exact .of_api live named called

private theorem marked_step {one : Ran} {next : Tcp M Bf Rn Rw Ow} (did : RowStep mem laws deviceMtu opens now host one next)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) (marked : DialsMarked mem host) :
    DialsMarked mem next := by
  cases did with
  | call _ _ ran => exact marked.of_host_call live ran
  | room held => exact marked.of_rows_held held
  | sent room place _ ran _ same =>
    exact ((marked.of_rows_held room).of_send_in_place place ran rfl laws
      fun on => (Bool.or_eq_true ..).mpr (.inl on)).of_rows_held same
  | received place _ _ _ consumed => exact marked.of_consume_in_place place consumed rfl laws id
  | refused _ _ same =>
    have marked : DialsMarked mem { host with clock := effNow host now } := marked
    exact marked.of_rows_held same

theorem CallsRan.marked (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) (marked : DialsMarked mem host) :
    DialsMarked mem last :=
  ran.walk live (P := fun host _ _ _ => DialsMarked mem host → DialsMarked mem last) (fun _ => id)
    (fun live did _ _ _ ih marked => ih (marked_step did live marked)) marked

/-- The dials stand after the run, on every log that goes on with what the calls put on record. -/
theorem CallsRan.dials (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (stand : DialsStand mem laws config key cookieKey deviceMtu host log events) (steps : List TcpSettleEv) :
    DialsStand mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ callEvents calls) :=
  stand.step live (fun item here => by simp [callEvents] at here) (ran.marked live stand.marked) fun _ => ran.nameKept live

private theorem listeners_step {one : Ran} {next : Tcp M Bf Rn Rw Ow}
    (did : RowStep mem laws deviceMtu opens now host one next)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) : ListenersKept mem host next := by
  cases did with
  | call _ _ ran => exact .of_call live ran
  | room held => exact .of_rows_held held
  | sent room place _ ran _ same =>
    exact ((ListenersKept.of_rows_held room).trans (.of_send_in_place laws place ran)).trans (.of_rows_held same)
  | received place _ _ _ consumed => exact .of_consume_in_place laws place consumed
  | refused _ _ same =>
    have clock : ListenersKept mem host { host with clock := effNow host now } := ⟨rfl, (ListenersKept.refl host).rows⟩
    exact clock.trans (.of_rows_held same)

private theorem listeners_kept (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) : ListenersKept mem host last :=
  ran.walk live (P := fun host _ _ _ => ListenersKept mem host last) (fun _ => .refl _)
    fun live did _ _ _ ih => (listeners_step did live).trans ih

/-- The numbers that the connections of listeners have by a log `was`, they have after the calls. -/
theorem CallsRan.numbered {micros : Nat → U64} {was : List TcpSettleEv} (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (numbered : ListenersNumbered mem config key cookieKey deviceMtu micros host was) :
    ListenersNumbered mem config key cookieKey deviceMtu micros last was :=
  numbered.kept (listeners_kept ran live)

/-- The calls take no SYN and send none, so the numbers of the connections of listeners stand after what they put on
record. -/
theorem CallsRan.listeners {steps : List TcpSettleEv} (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (after : TcpRel mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ callEvents calls)) :
    ListenersStand mem config key cookieKey deviceMtu host log last (log ++ steps) (events ++ callEvents calls) :=
  ((ListenersStand.refl live.1).kept (listeners_kept ran live)).grows after (fun item here => by simp [callEvents] at here)
    fun item here => by simp [callEvents] at here

#print axioms CallsRan.nameKept
#print axioms CallsRan.dials
#print axioms CallsRan.listeners

end TcpTop
