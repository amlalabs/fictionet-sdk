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
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g told : Program} {r : Records} {step : Step}

theorem CallRan.servicesKept (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (services : ServicesKept p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host r)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) :
    ServicesKept p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host (r.and (recordsSeen seen items)) := by
  intro nm open_
  have with_ := c.stood.with_
  have past : 4 * (TcpTop.servicesOf (recordOf r (tcpNameId nm))).getLast?.getD 0 = serviceNow r nm := by
    by_cases named : tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project m.tcpLog))
    · exact services nm fun closed => open_ ((with_.reached.name_kept call named).closed closed)
    · have none_ : recordOf r (tcpNameId nm) = [] := with_.records.tcpLog ▸ subLog_nil_of_not_mem_names named
      rw [serviceNow, none_, (noSetOn_userCalls fun setting data there =>
        subLog_ne_nil _ (with_.sets nm setting data there) none_ : NoSetOn nm (userCalls r.tcpEvents)).settingNow]
      rfl
  rw [recordOf_and, TcpTop.servicesOf, TcpTop.givenOn_append]
  cases polled : call.isPoll with
  | true =>
    obtain ⟨uncalled, none_⟩ := c.poll_gives_nothing tells polled
    rw [none_, List.append_nil, serviceNow, show (r.and (recordsSeen seen items)).tcpEvents =
      r.tcpEvents ++ (recordsSeen seen items).tcpEvents from rfl, userCalls_append]
    exact past
  | false =>
    obtain ⟨made, events, onRecord, -, over⟩ := c.saw.madeCalls polled with_.reached with_.table
    have now := given_goes_on (asked := fun field : U8 => field.val / 4) (start := 0#u8)
      (kind := fun | .Tos v => some v | _ => none) (fun _ => rfl) (fun setting => by cases setting <;> try rfl)
      (fun _ there setting data why out is => open_ (over nm setting data why out (is ▸ there)))
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (past.trans (Nat.mul_comm _ _))) (onRecord.given (tcpNameId nm))
    rw [← events] at now
    exact (congrArg (4 * ·) now).trans (Nat.mul_comm _ _)

#print axioms CallRan.servicesKept

end StackAccept
