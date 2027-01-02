import StackProofs.Top.Accept.MessagesEnter
import StackProofs.Top.Accept.MessagesSpare
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4ControlLocal

/-! # What the call that brings IP a plain Echo Request leaves owed

`echo_call` runs `Ip::arrive` on the packet. While IP owes few messages, the reply goes at its end, or
the reply has no first hop and the ring is as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerSend IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines (callNow_callNow callNow_val callTime)
open RfcFormIpReading (ipWire)
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {im : IpMemory} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {s : StackDriven.IpState im}
  {st : IpEvolvedState} {most : Nat} {p : Slice U8}

/-- IP answers a plain Echo Request at once while it has a place for the reply and the octets to `Spare`. -/
theorem echo_call (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (room : s.host.icmp.len.val < s.host.icmp.most.val) (spare : Spare st.q.owed) (echo : PlainEcho (netsOf e4) most p.val) (now : U64) :
    ∃ host owed, (ipTakes im).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (.Done, { s with host := host }) ∧
      Owes (ipMem im) host.icmp owed ∧ host.now.val = max (callTime now) s.host.now.val ∧
      Leaves host p.val (AnswersEcho p.val) st.q.owed owed := by
  obtain ⟨plain, protocol, least, kind, -, sum⟩ := id echo
  obtain ⟨host, q1, entered, ready1, ring, -, before, -, clock⟩ := enter_plain base ready now
  rw [← ring] at room
  rw [← before] at spare ⊢
  have ok1 := ready1.inv.cfgOk
  have addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) .unicast :=
    plain_addressed ok1 plain.taken
  have accepted := plain_accepted plain.taken addressed true
  have cfg : hostTaking4 c e4 e6 st.groups4 st.groups6 host (wire p.val) = _ :=
    (hostTaking4_plain ready1.inv plain.taken).2
  obtain ⟨header, taken, info⟩ := taken_plain accepted plain.taken
  have to_ : header.destination = wordAt p.val 16 := UScalar.eq_of_val_eq (by
    rw [info.destination_eq, wordAt_val, v4Dst, show wire p.val = ipWire p.val from rfl, be32_ipWire])
  have from_ : header.source = wordAt p.val 12 := UScalar.eq_of_val_eq (by
    rw [info.source_eq, wordAt_val, v4Src, show wire p.val = ipWire p.val from rfl, be32_ipWire])
  have own : (hostOf c e4 e6 st.groups4 st.groups6).local4 (destination4 (wire p.val)) = true := by
    rw [show destination4 (wire p.val) = _ from (addresses_wire plain.2.2.2.1).2, ← wordAt_val, local4_hostOf_iff]
    exact plain_held plain.taken
  have icmp : v4Protocol (wire p.val) = 1 := by
    rw [show wire p.val = ipWire p.val from rfl, v4Protocol, byteAt_ipWire, protocol]
  have payload : payload4 (wire p.val) = ipWire (p.val.drop 20) := payload_plain plain
  obtain ⟨cast, classRun, -, -, ours, -⟩ := class4_hostTaking4 ready1.inv info .Unicast
  obtain rfl : cast = .Ours := ours.mpr (by rw [cfg]; exact ⟨addressed, own, by simp⟩)
  have checks : ChecksumVerifies (payload4 (wire p.val)) := by
    rw [payload]
    exact checksumVerifies_of_sum16_mod sum (sum16_ne_zero_of_head_ne_zero (by rw [octet_drop]; simp [kind]))
  have long : 8 ≤ (payload4 (wire p.val)).length := by rw [payload]; simp; omega
  have type : byteAt (payload4 (wire p.val)) 0 = 8 := by rw [payload, byteAt_ipWire, octet_drop]; exact kind
  have one : header.protocol = 1#u8 := UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)
  have short : (wire p.val).length ≤ 68 := by
    have := plain.2.2.2.2.1
    rw [wire_length]; omega
  obtain asked | ⟨full, -⟩ := ready1.inv.routed.asks_echo4 (callNow now) taken one checks long type .Unicast
  swap
  · exact absurd room (Nat.not_lt.mpr full)
  obtain ⟨octets, found, roomy⟩ | ⟨-, asks, -⟩ := asked
  swap
  · exact absurd asks.1 (spare.asks (by omega))
  obtain ⟨later, host', _, _, qa, delivered, atTime, -, same, redirect, -, shape, inv1, answered⟩ :=
    native_v4_deliver_echo_routed (.of_routed roomy ready1.inv.six.held_assigned) ready1.noStale ready1.inv (callNow now) .Unicast p
      header taken one accepted.2.1 (by rw [cfg]; exact addressed) (by rw [cfg]; exact own) checks long type octets found
  dsimp only at atTime shape answered
  rw [callNow_callNow] at atTime shape answered
  have owedSame : qa.owed = q1.owed := by rw [shape]
  have routesSame : qa.paths.routes = q1.paths.routes := by rw [shape]
  have still : takenFor4 later (wire p.val) = {} := (hostTaking4_plain inv1 plain.taken).1
  have arrived := routed_v4_call entered (routed_v4_whole_call taken info accepted.2.1 classRun (by simp) delivered)
  obtain ⟨-, lost⟩ | ⟨action, owe, step, -, inv', hops⟩ := answered
  · have holds := holds_plain inv1 plain.taken
    rw [← to_] at holds
    rw [IpAdmissionView.sends4, holds] at lost
    cases lost
  have atCall : max (callNow now).val host.now.val = host'.now.val := by rw [same, atTime]
  obtain ⟨_, _, answer⟩ := step_icmp4_facts step
  rw [still, atCall] at hops
  rw [still, hostConfigTaking_none, from_, ← same] at answer
  have stale : r4 = [] ∨ NoStaleRoute4 (redirOf host') qa.paths := by
    unfold NoStaleRoute4
    rw [redirect, routesSame]
    exact ready1.noStale
  rw [← owedSame]
  refine ⟨_, _, arrived, inv'.owed, by rw [← clock, ← atCall, callNow_val, callTime], ?_⟩
  have own := local4_facts _ e4 e6 st.groups4 st.groups6 (ok1.at1280 (any := false)) _ (plain_held plain.taken)
  rw [wordAt_val] at own
  rcases echo_owed echo answer.accepted.1.2.2.1 answer.answer (by omega) (plain_no_broadcast ok1 plain.taken)
    (fun key four => by
      obtain ⟨_, _, least, (limit : _ = min _ (qa.pmtu4.limit _ (addr4 key.destination)))⟩ :=
        inv1.routed.path_limit4 (by rw [shape]; exact atTime.symm) ⟨addr4 key.destination⟩
      have := plain.2.2.2.2.1
      have limitIs := (sendLimit_hostOf c e4 e6 st.groups4 st.groups6 qa.paths key).trans (ite_eq_right (by simp [four]))
      show _ ≤ min c.mtu.val (Pmtu4Cache.limit _ (HostPaths.sendLimit (hostOf c e4 e6 st.groups4 st.groups6) _ _) _)
      rw [limitIs]
      omega)
    (fun f member => by
      obtain ⟨-, tos, header⟩ := inv'.owedWire f (List.mem_append_right _ member)
      exact ⟨tos, header.four (hops f member).1⟩) with ⟨f, rfl, answers⟩ | ⟨rfl, tos, away⟩
  · exact .inl ⟨f, rfl, answers, hopBack_of_routed inv' stale plain answers (fun b is => ⟨is.1, by have := is.2.2.1; omega⟩)
      (by have hop := (hops f (.head _)).2.2; rwa [hostConfigTaking_none] at hop)⟩
  · refine .inr ⟨List.append_nil _, tos, Option.eq_none_iff_forall_ne_some.mpr fun hop is => away ?_⟩
    exact ((firstHop_back inv' stale plain tos).1).mpr ⟨hop, is⟩

end StackAccept
