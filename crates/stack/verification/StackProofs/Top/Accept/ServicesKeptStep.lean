import StackProofs.Top.Accept.OptionsOnRecord
import StackProofs.Top.Accept.TcpNamesKept

/-! # Every call keeps the type of service octets

A name that is new to TCP's log has nothing on record and no SET. A connection that is not over after the call was not
over before it, and refused no SET in it (`PublicCall.Saw.madeCalls`), so the last field on record is the one of the last
SET (`given_goes_on`). A poll calls nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem CallRan.servicesKept (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (services : ServicesKept p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host r) :
    ServicesKept p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host (r.and (recordsSeen seen items)) := by
  intro nm open_
  have with_ := c.stood.with_
  have past : 4 * (TcpTop.servicesOf (recordOf r (tcpNameId nm))).getLast?.getD 0 = serviceNow r nm := by
    by_cases named : tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project m.tcpLog))
    · exact services nm fun closed => open_ ((with_.reached.name_kept call named).closed closed)
    · have none_ : recordOf r (tcpNameId nm) = [] := by
        rw [recordOf, with_.records.tcpLog]; exact TcpLayerTopInv.subLog_nil_of_not_mem_names named
      rw [serviceNow, none_, (noSetOn_userCalls fun setting data there =>
        subLog_ne_nil _ (with_.sets nm setting data there) none_ : NoSetOn nm (userCalls r.tcpEvents)).settingNow]
      rfl
  rw [recordOf_and, TcpTop.servicesOf, TcpTop.givenOn_append]
  cases polled : call.isPoll with
  | true =>
    rw [c.poll_gives_nothing polled, List.append_nil, serviceNow, show (r.and (recordsSeen seen items)).tcpEvents =
      r.tcpEvents ++ PublicObservation.tcps seen from rfl, (c.saw.noTcpCall polled).userCalls_append]
    exact past
  | false =>
    obtain ⟨made, events, onRecord, -, over⟩ := c.saw.madeCalls polled with_.reached with_.table
    rw [serviceNow, show (r.and (recordsSeen seen items)).tcpEvents = r.tcpEvents ++ PublicObservation.tcps seen from rfl,
      events, Nat.mul_comm]
    refine congrArg (· * 4) (?_ : _ = _)
    exact given_goes_on (asked := fun field : U8 => field.val / 4) (start := 0#u8) (by simp) (fun _ => rfl)
      (fun setting => by rw [givenOf_ask]; cases setting <;> rfl)
      (fun _ there setting data why out is => open_ (over nm setting data why out (is ▸ there)))
      (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) ((Nat.mul_comm _ _).trans past)) (onRecord.given (tcpNameId nm))

#print axioms CallRan.servicesKept

end StackAccept
