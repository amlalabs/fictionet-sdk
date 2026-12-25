import StackProofs.Top.Accept.MessagesEnter
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4ControlLocal

/-! # What the call that brings IP a plain Echo Request leaves owed

`echo_call` runs `Ip::arrive` on the packet. While the ring of owed messages has room, the reply goes at its end, or
the reply has no first hop and the ring is as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerSend IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines (callNow_callNow callNow_val callTime)
open RfcFormIpReading (ipWire)
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {s : StackDriven.IpState R MB}
  {st : IpEvolvedState} {most : Nat} {p : Slice U8}

/-- IP answers a plain Echo Request at once while its ring of owed messages has room. -/
theorem echo_call (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (room : s.host.icmp.len.val < s.host.icmp.count.val) (echo : PlainEcho (netsOf e4) most p.val) (now : U64) :
    ∃ host owed, (ipTakes R MB).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (.Done, { s with host := host }) ∧
      Owes (ipMem R MB) host.icmp owed ∧ host.now.val = max (callTime now) s.host.now.val ∧
      Leaves host p.val (AnswersEcho p.val) st.q.owed owed := by
  obtain ⟨plain, protocol, least, kind, -, sum⟩ := id echo
  obtain ⟨host, q1, entered, ready1, ring, -, before, -, clock⟩ := enter_plain base ready now
  rw [← ring] at room
  rw [← before]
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
  have payload : payload4 (wire p.val) = ipWire (p.val.drop 20) := payload_plain plain.taken
  obtain ⟨cast, classRun, -, -, ours, -⟩ := class4_hostTaking4 ready1.inv info .Unicast
  obtain rfl : cast = .Ours := ours.mpr (by rw [cfg]; exact ⟨addressed, own, by simp⟩)
  obtain ⟨host, q1, pre, host', start, delivered, result⟩ :=
    native_v4_deliver_echo_routed ready1.inv ready1.noStale (callNow now) (callNow_callNow now) ready1.aged .Unicast p header
      taken info.well_formed accepted.2.1 info.clean (by rw [cfg]; exact addressed) (by rw [cfg]; exact own)
      info.header_len_eq info.total_len_eq info.source_eq info.destination_eq info.protocol_eq
      (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)) info.meaning
      (by rw [payload]; simp; omega)
      (by rw [payload]; exact checksumVerifies_of_sum16_mod sum (sum16_ne_zero_of_head_ne_zero (by rw [octet_drop]; simp [kind])))
      (by rw [payload, byteAt_ipWire, octet_drop]; exact kind)
  obtain ⟨-, rfl, rfl, rfl⟩ := start.resolve_left fun full => absurd full.1 (Nat.not_le.mpr room)
  obtain ⟨later, atTime, same, redirect, inv1, answered⟩ := result.resolve_left fun full => absurd full.2.1 (Nat.not_le.mpr room)
  have still : takenFor4 later (wire p.val) = {} := (hostTaking4_plain inv1 plain.taken).1
  have arrived := routed_v4_call entered (routed_v4_whole_call taken info accepted.2.1 classRun (by simp) delivered)
  obtain ⟨-, lost⟩ | ⟨action, owe, step, inv', hops⟩ := answered
  · have holds := holds_plain inv1 plain.taken
    rw [← to_] at holds
    rw [IpAdmissionView.sends4, holds] at lost
    cases lost
  have atCall : max (callNow now).val host.now.val = host'.now.val := by rw [same, atTime]
  obtain ⟨_, _, answer⟩ := step_icmp4_facts step
  rw [hostTaking4, still, hostConfigTaking_none, atCall] at hops
  rw [still, hostConfigTaking_none, from_, ← same] at answer
  have stale : r4 = [] ∨ NoStaleRoute4 (redirOf host') q1.paths := by rw [redirect]; exact ready1.noStale
  refine ⟨_, _, arrived, inv'.owed, by rw [← clock, ← atCall, callNow_val, callTime], ?_⟩
  have own := local4_facts _ e4 e6 st.groups4 st.groups6 (ok1.at1280 (any := false)) _ (plain_held plain.taken)
  rw [wordAt_val] at own
  rcases echo_owed echo answer.accepted.1.2.2.1 answer.answer (by omega) (plain_no_broadcast ok1 plain.taken)
    (fun key four => by
      have := (nativeConfigOk_mtu4_ge_68 ready1.inv.cfgOk).1
      have := plain.2.2.2.2.1
      rw [room4 _ _ four]
      omega)
    (fun f member => by
      obtain ⟨-, tos, header⟩ := inv'.owedWire f (List.mem_append_right _ member)
      exact ⟨tos, header (hops f member).1⟩) with ⟨f, rfl, answers⟩ | ⟨rfl, tos, away⟩
  · exact .inl ⟨f, rfl, answers, hopBack_of_routed inv' stale plain answers (fun b is => ⟨is.1, by have := is.2.2.1; omega⟩) hops⟩
  · refine .inr ⟨List.append_nil _, tos, Option.eq_none_iff_forall_ne_some.mpr fun hop is => away ?_⟩
    exact ((firstHop_back inv' stale plain tos).1).mpr ⟨hop, is⟩

end StackAccept
