import StackProofs.Top.Accept.MessagesHop
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4WholeLocal
import StackProofs.Top.Glue.PollNativeIpRingUnique

/-! # The call that brings IP a plain packet

`enter_plain`: what IP's clock step leaves before it reads the packet. `upper_call`: IP hands up a plain packet that
carries no ICMP message, and keeps its state but for that clock step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerSend IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines (callTime)
open RfcFormIpReading (ipWire)
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
  {st : IpEvolvedState} {most : Nat} {p : Slice U8}

/-- `host`, at `q`, is the host of `s` after the clock step of a call at `now`: it owes the same messages and counted
the same errors. -/
structure Entered (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (st : IpEvolvedState) (s : StackDriven.IpState R MB) (now : U64) (host : StackDifftest.StackHost R MB)
    (q : Whole.State) : Prop where
  ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := host } q
  icmp : host.icmp = s.host.icmp
  limit4 : host.limit4 = s.host.limit4
  owed : q.owed = st.q.owed
  later : s.host.now.val ≤ host.now.val
  clock : max (callTime now) host.now.val = max (callTime now) s.host.now.val

theorem enter_plain (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q) (now : U64) :
    ∃ host q, (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now) else ok s.host) =
      ok host ∧ Entered c e4 e6 r4 r6 st s now host q := by
  obtain ⟨host, q, -, entered, ready1, -, -, -, clock, -, -⟩ := routed_v4_enter base ready now
  obtain ⟨icmp, limit4, later⟩ : host.icmp = s.host.icmp ∧ host.limit4 = s.host.limit4 ∧ s.host.now.val ≤ host.now.val := by
    split at entered
    · obtain ⟨_, set, at_, -⟩ := ready.inv.with_set_now_later (callNow now)
      obtain rfl := Library.ok_inj (set.symm.trans entered)
      refine ⟨?_, ?_, by omega⟩ <;> rw [set_now_clock_and_caches entered]
    · cases Library.ok_inj entered; exact ⟨rfl, rfl, le_rfl⟩
  exact ⟨host, q, entered, ready1, icmp, limit4,
    Owes.unique (mem := ipMem R MB) ready1.inv.owed (by rw [icmp]; exact ready.inv.owed), later, clock⟩

/-- The parser takes a plain packet. -/
theorem taken_plain (accepted : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) .unicast)
    (plain : PlainPacket (netsOf e4) most p.val) :
    ∃ header, v4.taken_ingress p = ok (some header) ∧ TakenPost p header := by
  obtain ⟨parsed, taken, info⟩ := Library.ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | some header => exact ⟨header, taken, info.1⟩
  | none =>
    refine absurd ⟨accepted.1, accepted.2.2.2, ?_⟩ info
    rw [options4, show header4 (wire p.val) = ipWire (p.val.take 20) from header_plain plain.1]
    simp [optionList]

/-- IP hands up a plain packet that carries no ICMP message. -/
theorem upper_call (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q) (plain : PlainPacket (netsOf e4) most p.val)
    (other : octet p.val 9 ≠ 1) (now : U64) :
    ∃ proto dg host q, (ipTakes R MB).arrive s now (.Packet (.Ipv4 p .Unicast)) =
        ok (.Up (.Upward (.Transport proto dg)), { s with host := host }) ∧
      proto.val = octet p.val 9 ∧ HandsUp4 c e4 e6 st.groups4 st.groups6 p .Unicast dg ∧
      Entered c e4 e6 r4 r6 st s now host q := by
  obtain ⟨host, q, entered, after⟩ := enter_plain base ready now
  have addressed := plain_addressed after.ready.inv.cfgOk plain
  have accepted := plain_accepted plain addressed true
  obtain ⟨header, taken, info⟩ := taken_plain accepted plain
  have protocol : v4Protocol (wire p.val) = octet p.val 9 := byteAt_ipWire _ _
  obtain ⟨dg, run, up⟩ := routed_v4_transport_run after.ready.inv now p .Unicast header taken info
    (hostTaking4_plain after.ready.inv plain).1 addressed accepted.2.1 (by rw [protocol]; exact other)
  exact ⟨_, dg, host, q, routed_v4_call entered run, info.protocol_eq.trans protocol, up, after⟩

end StackAccept
