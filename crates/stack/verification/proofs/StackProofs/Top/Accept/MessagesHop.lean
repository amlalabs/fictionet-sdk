import StackProofs.Top.Accept.MessagesHost
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollNativeOrderedRouter4

/-! # The first hop of the answer to a plain packet

The host answers a packet from the address the packet went to. `hopBack` is the hop that its code finds for the answer,
and by the rules the answer has a first hop exactly when the code finds one. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open RfcFormIpReading (ipWire)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im} {q : Whole.State}
  {most : Nat} {p : List U8}

/-- The next hop that the host finds for its answer to `p` with this TOS. -/
def hopBack (host : StackDifftest.StackHost im) (p : List U8) (tos : U8) : Option U32 :=
  (ipAdmissionView host).nextHop4 host.now (wordAt p 16) (wordAt p 12) tos

/-- What a call leaves of the owed messages `owed`: the answer behind them, when the host has a hop for it, or the same
messages, when it has none. -/
def Leaves (host : StackDifftest.StackHost im) (p : List U8) (answers : List U8 → Prop)
    (owed owed' : List StackBoundary.Frame) : Prop :=
  (∃ f, owed' = owed ++ [f] ∧ (∀ b, f.bytes = ipWire b → answers b) ∧
    ∃ tos hop, hopBack host p tos = some hop ∧ f.nextHop = natBytes 4 hop.val) ∨
  (owed' = owed ∧ ∃ tos, hopBack host p tos = none)

/-- The addresses in the header of an IPv4 packet, as octets. -/
theorem addresses_wire (whole : 20 ≤ p.length) :
    source4 (ipWire p) = natBytes 4 (long p 12) ∧ destination4 (ipWire p) = natBytes 4 (long p 16) := by
  constructor
  · rw [source4, slice4_word (word := wordAt p 12) (by simpa using by omega) (by rw [wordAt_val, be32_ipWire]), wordAt_val]
  · rw [destination4, slice4_word (word := wordAt p 16) (by simpa using whole) (by rw [wordAt_val, be32_ipWire]), wordAt_val]

theorem source_plain (p : List U8) : wordAt p 12 = wireSource4 (ipWire p) :=
  UScalar.eq_of_val_eq (by rw [wordAt, wireSource4, v4Src, be32_ipWire])

theorem destination_plain (p : List U8) : wordAt p 16 = wireDestination4 (ipWire p) :=
  UScalar.eq_of_val_eq (by rw [wordAt, wireDestination4, v4Dst, be32_ipWire])

/-- The stack holds the address that a plain packet goes to. -/
theorem holds_plain (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (plain : TakenPacket (netsOf e4) p) :
    (ipAdmissionView s.host).holds4 (wordAt p 16) = true := by
  obtain ⟨-, -, addresses, -⟩ := inv.reading
  obtain ⟨e, member, same⟩ := plain_held plain
  rw [IpAdmissionView.holds4, addresses, List.any_eq_true]
  exact ⟨e, member, decide_eq_true (UScalar.eq_of_val_eq same)⟩

/-- So the host that judges the packet is the configured one. -/
theorem hostTaking4_plain (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (plain : TakenPacket (netsOf e4) p) :
    takenFor4 s.host (ipWire p) = {} ∧ hostTaking4 c e4 e6 g4 g6 s.host (ipWire p) = hostOf c e4 e6 g4 g6 := by
  have free : takenFor4 s.host (ipWire p) = {} := by
    refine takenFor4_named.2.1 (Option.eq_none_iff_forall_ne_some.mpr fun d is => ?_)
    obtain ⟨rfl, -, outside, -⟩ := takenFor4_named.2.2 d is
    rw [← destination_plain, holds_plain inv plain] at outside
    cases outside
  exact ⟨free, by rw [hostTaking4, free, hostConfigTaking_none]⟩

/-- By the rules, with the router that the table gives, the answer has a first hop when the code finds one. By the rules
that know the whole table, that hop is the one the code finds. -/
theorem firstHop_back (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (plain : PlainPacket (netsOf e4) most p) (tos : U8) :
    ((∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 (wordAt p 12) s.host.now) none)
        q.paths ⟨false, natBytes 4 (long p 16), natBytes 4 (long p 12), tos.val⟩ hop) ↔
      ∃ hop, hopBack s.host p tos = some hop) ∧
    ∀ to_, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val
        ⟨false, natBytes 4 (long p 16), natBytes 4 (long p 12), tos.val⟩ to_ ↔
      ∃ hop, hopBack s.host p tos = some hop ∧ to_ = natBytes 4 hop.val := by
  obtain ⟨-, cfg⟩ := hostTaking4_plain inv plain.taken
  have own : (hostTaking4 c e4 e6 g4 g6 s.host (ipWire p)).local4 (natBytes 4 (wordAt p 16).val) = true := by
    rw [cfg, local4_hostOf_iff]; exact plain_held plain.taken
  have ordered (hop) := hostTaking4_orderedFirstHop (tos := tos) (hop := hop) inv noStale (source_plain p)
    (destination_plain p) own
  simp only [cfg, wordAt_val] at ordered
  have chosen : OrderedRoute4Match r4 (addr4 (natBytes 4 (long p 12))) s.host.now.val (selectRoute4 r4 (wordAt p 12) s.host.now) := by
    rw [← wordAt_val p 12, addr4_natBytes]; exact selectRoute4_ordered r4 _ _
  refine ⟨?_, ordered⟩
  simp only [← orderedFirstHop4_iff (r6 := r6) inv.paths.failed chosen, ordered]
  exact ⟨fun ⟨_, next, is, _⟩ => ⟨next, is⟩, fun ⟨next, is⟩ => ⟨_, next, is, rfl⟩⟩

/-- An answer that goes to a first hop by the rules is one the code found a hop for. -/
theorem hopBack_of_routed (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (plain : PlainPacket (netsOf e4) most p)
    {f : StackBoundary.Frame} {answers : List U8 → Prop} (answer : ∀ b, f.bytes = ipWire b → answers b)
    (returns : ∀ b, answers b → Returns4 p b ∧ 20 ≤ b.length)
    (hop : OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val (Whole.key4 f.bytes) f.nextHop) :
    ∃ tos hop, hopBack s.host p tos = some hop ∧ f.nextHop = natBytes 4 hop.val := by
  obtain ⟨b, bytes⟩ : ∃ b, f.bytes = ipWire b := ⟨toWire f.bytes, (ipWire_toWire _).symm⟩
  obtain ⟨⟨-, -, -, -, -, -, src, dst, -⟩, whole⟩ := returns b (answer b bytes)
  refine ⟨⟨BitVec.ofNat 8 (octet b 1)⟩, ((firstHop_back inv noStale plain _).2 _).mp ?_⟩
  have key : Whole.key4 f.bytes = ⟨false, natBytes 4 (long p 16), natBytes 4 (long p 12), octet b 1⟩ := by
    rw [bytes, Whole.key4, (addresses_wire whole).1, (addresses_wire whole).2, src, dst, v4Tos, byteAt_ipWire]
  rw [key] at hop
  rwa [show (⟨BitVec.ofNat 8 (octet b 1)⟩ : U8).val = octet b 1 from Nat.mod_eq_of_lt (octet_lt b 1)]

end StackAccept
