import StackProofs.Top.Accept.MessagesEcho
import StackProofs.Top.Accept.StationsNextHop
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite

/-! # What the host makes of the addresses of a plain packet

A `TakenPacket` goes to an address the host holds. Such a packet is addressed to the host, and neither of its
addresses is a broadcast address there. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire)
open IpLayerSend (sendLimit_hostOf)

set_option autoImplicit false

namespace StackAccept

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {p : List U8}

/-- The word of a packet at `i`. -/
abbrev wordAt (p : List U8) (i : Nat) : U32 := ⟨BitVec.ofNat 32 (long p i)⟩

theorem wordAt_val (p : List U8) (i : Nat) : (wordAt p i).val = long p i := Nat.mod_eq_of_lt (long_lt p i)

/-- The source of a packet the host takes is no broadcast address of the host. -/
theorem source_not_directed (plain : TakenPacket (netsOf e4) p) :
    ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = long p 12 := by
  rintro ⟨e, member, short, is⟩
  obtain ⟨inside, last⟩ := (directed_iff short _).mp is
  exact plain.narrow _ (List.mem_map_of_mem member) inside short last

theorem plain_held (plain : TakenPacket (netsOf e4) p) : IsLocal4 e4 (wordAt p 16) := by
  obtain ⟨pair, member, same⟩ := List.mem_map.mp plain.to_
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
  exact ⟨e, inside, by rw [wordAt_val]; exact same⟩

/-- Neither address of a packet the host takes is a broadcast address of the host. -/
theorem plain_no_broadcast (ok : RoutedConfigOk c e4 e6 g4 g6) (plain : TakenPacket (netsOf e4) p) :
    ∀ a ∈ [long p 16, long p 12], (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a) = false := by
  have to_ := (local4_facts _ e4 e6 g4 g6 (ok.at1280 (any := false)) _ (plain_held plain)).1
  have from_ := source_not_directed plain
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.eq_false_iff]
  constructor
  · rw [← wordAt_val, Ne, broadcast4_hostOf_iff]
    exact fun some_ => to_ (.inr (.inr some_))
  · rw [← wordAt_val, Ne, broadcast4_hostOf_iff, wordAt_val]
    exact from_

/-- A packet the host takes is addressed to it. -/
theorem plain_addressed (ok : RoutedConfigOk c e4 e6 g4 g6) (plain : TakenPacket (netsOf e4) p) :
    Addressed4 (hostOf c e4 e6 g4 g6) (ipWire p) .unicast := by
  have here := plain_held plain
  obtain ⟨-, -, -, notLoop⟩ := local4_facts _ e4 e6 g4 g6 (ok.at1280 (any := false)) _ here
  have from_ := source_not_directed plain
  obtain ⟨-, -, least, -, -, -, single, other, -⟩ := plain
  have good : ¬ SrcBad4 e4 c.loopback (wordAt p 12) (wordAt p 16) := by
    simp only [SrcBad4, PrefixRejects4, wordAt_val] at notLoop ⊢
    rintro ((high | high) | high | high | ⟨e, member, rejects | ⟨-, same⟩⟩)
    · omega
    · omega
    · omega
    · omega
    · exact from_ ⟨e, member, rejects⟩
    · exact other (List.mem_map.mpr ⟨_, List.mem_map_of_mem member, same⟩)
  have cast := (addressed4_iff_spec _ e4 e6 g4 g6 (ok.at1280 (any := false)) (ipWire p) (by simpa using least) (wordAt p 12) (wordAt p 16)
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
