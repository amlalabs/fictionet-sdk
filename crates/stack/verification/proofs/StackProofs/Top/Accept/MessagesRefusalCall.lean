import IpLayer.Top.ErrorRate
import StackProofs.Top.Accept.MessagesHop
import StackProofs.Top.Accept.MessagesRefusal
import StackProofs.Top.Accept.MessagesSpare
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Refused

/-! # What the call that gives IP a refused plain packet back leaves owed

`refusal_call` runs `Ip::refused` for a packet that no transport took. While at most nine errors were counted before and
IP owes few messages, the error goes at its end, or it has no first hop and the ring is as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerQueue (Owes)
open Machines (callTime)
open RfcFormIpReading (ipWire)
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im} {q : Whole.State}
  {most : Nat}

/-- No rule forbids an error about a plain packet that carries no ICMP message (RFC 1122 3.2.2). -/
theorem error_allowed {p : List U8} {supports : Nat → Bool} (ok : RoutedConfigOk c e4 e6 g4 g6)
    (plain : PlainPacket (netsOf e4) most p) (other : octet p 9 ≠ 1) :
    let cfg := hostOf c e4 e6 g4 g6
    ¬ (Icmp4ErrorForbidden (errorContext4 cfg supports).srcIsBroadcast
        ⟨datagram4 (ipWire p), .unicast, broadcastTo4 cfg (destination4 (ipWire p))⟩ ∨
      (errorContext4 cfg supports).host.directedBroadcast (addr4 (destination4 (ipWire p)))) := by
  have to_ := plain_no_broadcast ok plain.taken (long p 16) (by simp)
  have from_ := plain_no_broadcast ok plain.taken (long p 12) (by simp)
  have own := local4_facts _ e4 e6 g4 g6 (ok.at1280 (any := false)) _ (plain_held plain.taken)
  have dest : destination4 (ipWire p) = natBytes 4 (wordAt p 16).val :=
    by rw [(addresses_wire plain.2.2.2.1).2, wordAt_val]
  have narrow : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 (wordAt p 16).val) = false :=
    Bool.eq_false_iff.mpr (mt (broadcastTo4_hostOf_iff c e4 e6 g4 g6 _).mp own.1)
  obtain ⟨zero, loop, low, -⟩ := plain.2.2.2.2.2.2.2.2.2
  have single : linkLocalBroadcast4 (natBytes 4 (long p 12)) = false := by
    have valid := (plain_addressed ok plain.taken).2.1
    rw [(addresses_wire plain.2.2.2.1).1] at valid
    simp only [validSource4InProfile, validSource4, Bool.and_eq_true, Bool.not_eq_true'] at valid
    exact valid.1.1.1.1.2
  have src := Nat.mod_eq_of_lt (long_lt p 12)
  have dst := Nat.mod_eq_of_lt (long_lt p 16)
  have offset : v4FragmentOffset (ipWire p) = 0 := by
    rw [v4FragmentOffset, be16_ipWire]
    rcases plain.2.2.2.2.2.1 with none_ | whole
    · rw [none_]
    · rw [whole]
  simp only [wordAt_val] at own
  simp only [datagram_plain plain, dest, narrow, addr4_natBytes, Icmp4ErrorForbidden, errorContext4,
    hostAddresses, v4Src, v4Dst, be32_ipWire, v4IsMulticast, v4IsLimitedBroadcast, v4IsThisNetwork, v4IsLoopback,
    v4IsClassE, BitVec.toNat_ofNat, src, dst, from_, single, offset, v4Protocol, byteAt_ipWire,
    other, Ipv4Arrival.linkLayerBroadcast]
  simp [show long p 16 % 4294967296 = _ from dst, to_]
  omega

/-- The code of the Destination Unreachable about a refused packet (RFC 792). -/
def unreachableCode : Refused → Nat
  | .Protocol => 2
  | .Port => 3

/-- IP answers at once for a plain packet that no transport took, while it has a place for the error and the octets to `Spare`, and it
counted at most nine errors before. -/
theorem refusal_call (ready : RoutedV4Ready c e4 e6 r4 r6 g4 g6 s q) (room : s.host.icmp.len.val < s.host.icmp.most.val)
    (spare : Spare q.owed)
    {past : List Nat} (counted : ErrorsCounted s.host.limit4 s.host.now.val past)
    {n : Nat} (within : ErrorsWithin s.host.limit4 n) (few : n ≤ 9)
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (unicast : dg.link = .Unicast)
    (plain : PlainPacket (netsOf e4) most dg.packet.val) (other : octet dg.packet.val 9 ≠ 1) (now : U64)
    {which : Refused} {why : V4Why} (reads : refusal_of why = ok (some (dg, which))) :
    ∃ host owed, (ipTakes im).refused s now why = ok { s with host := host } ∧ Owes (ipMem im) host.icmp owed ∧
      host.now.val = max (callTime now) s.host.now.val ∧
      Leaves host dg.packet.val
        (Unreachable4 (unreachableCode which) dg.packet.val) q.owed owed := by
  obtain ⟨at_, _, tick⟩ := host_tick_val (ipMem im) s.host now
  obtain rfl := tick.host_eq
  have atCall : at_.val = max (callTime now) s.host.now.val := by rw [tick.eff_val, callTime]; omega
  have later : s.host.now.val ≤ at_.val := by omega
  have ticked := ready.inv.with_now later (by have := ready.inv.nowBelowMax; rw [atCall, callTime]; omega)
  have ok_ := ticked.cfgOk
  obtain ⟨host', _, left, drops, _, refused⟩ := native_v4_refused_routed ticked ready.noStale at_ rfl .Unicast dg.packet which
  have leftEq : left = q := by
    have went := refused.room.went
    rw [refused.has_room room] at went
    rw [refused.retained, ← went.owed_of_nil]
  subst left
  have four : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
    rw [show wire dg.packet.val = ipWire dg.packet.val from rfl, byteAt_ipWire, plain.1]
  obtain @⟨owe, step, -, message⟩ | ⟨asks, -, -, -⟩ := refused.said
  swap
  · exact absurd asks.1 (spare.asks (by rw [longestError, ite_eq_left four]; exact Nat.min_le_right _ _))
  obtain ⟨b0, version, some_, first, shift, value⟩ := ip_refused_version_ev dg.packet
    (by have := plain.2.2.2.1; simp only [Slice.length]; omega)
  have run := ip_refused_step_ev s now at_ _ host' why dg which b0 version reads tick.run some_ first shift (by
    rw [unicast, ite_eq_right fun six => by rw [four, six] at value; cases value]; exact refused.run)
  have cfg : hostTaking4 c e4 e6 g4 g6 { s.host with now := at_ } (wire dg.packet.val) = hostOf c e4 e6 g4 g6 :=
    (hostTaking4_plain ticked plain.taken).2
  have stale : r4 = [] ∨ NoStaleRoute4 (redirOf host') q.paths := by
    rw [refused.redirect]; exact ready.noStale
  have hops := message.routed
  have clock : host'.now = at_ := refused.now_kept
  rw [cfg, ← clock] at hops
  rw [cfg] at step message
  refine ⟨_, _, run, refused.inv.owed, by rw [← atCall]; exact congrArg _ clock, ?_⟩
  have addressed := plain_addressed ok_ plain.taken
  have accepted := plain_accepted plain.taken addressed true
  have handed := handed4_of_accepted accepted.1 accepted.2.2.2
    (by rw [v4Protocol, byteAt_ipWire]; exact other) addressed
  rw [datagram_plain plain] at handed
  obtain ⟨src, dest⟩ := addresses_wire plain.2.2.2.1
  rcases refusal_owed plain step.1
    (fun key four => (nativeConfigOk_mtu4_ge_68 ok_).1.trans_eq
        (room4 (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) none q.paths four).symm) message.one
    (fun f member => by
      obtain ⟨-, tos, header⟩ := refused.inv.owedWire f (List.mem_append_right _ member)
      exact ⟨tos, header.four (hops f member).1⟩) message.from_ with rfl | ⟨f, rfl, answers⟩
  · refine .inr ⟨List.append_nil _, 0#u8, Option.eq_none_iff_forall_ne_some.mpr fun hop is => ?_⟩
    rcases message.silent rfl handed past (counted.kept later) with never | away | group | ⟨-, often⟩ | full | no
    · exact error_allowed ok_ plain other never
    · have held := (local4_hostOf_iff c e4 e6 g4 g6 _).mpr (plain_held plain.taken)
      rw [show destination4 (wire dg.packet.val) = _ from dest, ← wordAt_val, held] at away
      cases away
    · cases group
    · exact often ((counted.kept later).allows within few)
    · rw [ready.inv.ringFrozen, State.messages, ready.inv.owed.messages] at full
      omega
    · have found := ((firstHop_back refused.inv stale plain 0#u8).2 _).mpr ⟨hop, is, rfl⟩
      rw [show ({ s with host := host' } : StackDriven.IpState im).host.now = at_ from clock, PathKey.v4, ← dest, ← src] at found
      exact no ⟨_, found⟩
  · exact .inl ⟨f, rfl, by cases which <;> exact answers, hopBack_of_routed refused.inv stale plain answers
      (fun b is => ⟨is.1, by have := is.2.2.2.2.2.2.1; have := plain.2.2.2.1; omega⟩) (hops f (.head _)).2⟩

end StackAccept
