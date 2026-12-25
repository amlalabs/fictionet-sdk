import StackProofs.Top.Accept.MessagesEcho
import StackProofs.Top.Accept.StationsNextHop
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollEntryIpTaken
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite

/-! # What the host makes of the addresses of a plain packet

A `PlainPacket` goes from a neighbour to an address the host holds. Such a packet is addressed to the host, and
neither of its addresses is a broadcast address there. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire)
open IpLayerSend (sendLimit_hostOf)
open StackGlue.Poll (NativeConfigOk)

set_option autoImplicit false

namespace StackAccept

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {most : Nat} {p : List U8}

/-- The word of a packet at `i`. -/
abbrev wordAt (p : List U8) (i : Nat) : U32 := ⟨BitVec.ofNat 32 (long p i)⟩

theorem wordAt_val (p : List U8) (i : Nat) : (wordAt p i).val = long p i := Nat.mod_eq_of_lt (long_lt p i)

/-- A neighbour has no broadcast address of the host. -/
theorem neighbour_not_directed {a : Nat} (near : Neighbour (netsOf e4) a) :
    ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = a := by
  rintro ⟨e, member, short, is⟩
  obtain ⟨inside, last⟩ := (directed_iff short a).mp is
  exact (near.2.2.2.2.2 _ (List.mem_map_of_mem member) inside short).2 last

theorem plain_held (plain : PlainPacket (netsOf e4) most p) : IsLocal4 e4 (wordAt p 16) := by
  obtain ⟨pair, member, same⟩ := List.mem_map.mp plain.2.2.2.2.2.2.2.2.1
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
  exact ⟨e, inside, by rw [wordAt_val]; exact same⟩

/-- Neither address of a plain packet is a broadcast address of the host. -/
theorem plain_no_broadcast (ok : NativeConfigOk c e4 e6 g4 g6) (plain : PlainPacket (netsOf e4) most p) :
    ∀ a ∈ [long p 16, long p 12], (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a) = false := by
  have to_ := (local4_facts _ e4 e6 g4 g6 ok.asConfigOk _ (plain_held plain)).1
  have from_ := neighbour_not_directed plain.2.2.2.2.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.eq_false_iff]
  constructor
  · rw [← wordAt_val, Ne, broadcast4_hostOf_iff]
    exact fun some_ => to_ (.inr (.inr some_))
  · rw [← wordAt_val, Ne, broadcast4_hostOf_iff, wordAt_val]
    exact from_

/-- A plain packet is addressed to the host. -/
theorem plain_addressed (ok : NativeConfigOk c e4 e6 g4 g6) (plain : PlainPacket (netsOf e4) most p) :
    Addressed4 (hostOf c e4 e6 g4 g6) (ipWire p) .unicast := by
  have here := plain_held plain
  obtain ⟨-, -, -, notLoop⟩ := local4_facts _ e4 e6 g4 g6 ok.asConfigOk _ here
  obtain ⟨-, -, -, least, -, -, -, -, -, near⟩ := plain
  have from_ := neighbour_not_directed near
  obtain ⟨-, loop, low, other, -⟩ := near
  have good : ¬ SrcBad4 e4 c.loopback (wordAt p 12) (wordAt p 16) := by
    simp only [SrcBad4, PrefixRejects4, wordAt_val] at notLoop ⊢
    rintro ((high | high) | high | high | ⟨e, member, rejects | ⟨-, same⟩⟩)
    · omega
    · omega
    · omega
    · omega
    · exact from_ ⟨e, member, rejects⟩
    · exact other (List.mem_map.mpr ⟨_, List.mem_map_of_mem member, same⟩)
  have cast := (addressed4_iff_spec _ e4 e6 g4 g6 ok.asConfigOk (ipWire p) (by simpa using least) (wordAt p 12) (wordAt p 16)
    (by rw [wordAt_val, v4Src, be32_ipWire]) (by rw [wordAt_val, v4Dst, be32_ipWire]) .Unicast).1
  refine cast.mp ?_
  rw [ite_eq_right good, ite_eq_left here]
  simp [final4F]

/-- Every IPv4 path of the host takes a packet of its MTU, whatever its router. -/
theorem room4 (router : Option U32) (paths : HostPaths) {key : PathKey} (four : key.ipv6 = false) :
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) router none
    min cfg.mtu4 (paths.sendLimit cfg key) = c.mtu.val := by
  have limit := sendLimit_hostOf c e4 e6 g4 g6 paths key
  rw [four] at limit
  exact (congrArg (min c.mtu.val) limit).trans (Nat.min_self _)

end StackAccept
