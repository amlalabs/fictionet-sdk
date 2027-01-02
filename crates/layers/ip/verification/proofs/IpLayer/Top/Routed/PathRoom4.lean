import IpLayer.Lemmas.Pmtu4Cache
import IpLayer.Top.Error4.Cut
import IpLayer.Top.Routed.Inv

/-! # The room the path of an ICMPv4 error has

No path is read as shorter than 552 octets or the MTU of the link, whichever is less, nor as longer than that MTU. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem RoutedInv.path_room4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (target : U32) : PathRoom4 mem s.host target := by
  obtain ⟨entries, view, -, bounds, -⟩ := inv.pmtu4
  obtain ⟨payload, read, value⟩ := IpLayerPmtu.payload_max4_native mem s.host entries view target
  have least := IpLayerPmtu.pathSlot4_floor entries s.host.path_mtu_entries.1.val target
    fun row here some_ => (bounds row here some_).1
  have link := inv.pmax.payload4
  have low : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split_ifs at this <;> omega
  rw [← inv.cfgEq] at link low
  refine ⟨payload, read, ?_⟩
  split at value
  · rename_i held
    have := least held.1
    omega
  · omega

/-- At the time the estimates were aged to, the path to `target` holds the payload that the rules read off them. -/
theorem RoutedInv.path_limit4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val) (target : U32) :
    ∃ most, Host.payload_max4 mem s.host target = ok most ∧ 48 ≤ most.val ∧
      20 + most.val = min c.mtu.val (q.pmtu4.limit c.mtu.val target.bv) := by
  obtain ⟨most, read, low, high⟩ := inv.path_room4 target
  obtain ⟨entries, view, cache, -⟩ := inv.pmtu4
  obtain ⟨_, read', value⟩ := IpLayerPmtu.payload_max4_native mem s.host entries view target
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have link := inv.pmax.payload4
  have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split_ifs at this <;> omega
  rw [inv.cfgEq] at low high
  refine ⟨most, read, by omega, ?_⟩
  rw [← IpLayerPmtu.limit_estimates4, cache, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_limit]
  split at value <;> rename_i held <;> simp only [held, ↓reduceIte] <;> omega

/-- A place of the queue holds the longest IPv4 datagram that the host receives. -/
theorem RoutedInv.holds_longest4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 - 20 + 20 ≤ IpLayerQueue.longest s.host.icmp := by
  have size := inv.mtu_le_longest
  rw [inv.icmpRoom.longest (inv.ringFrozen ▸ inv.ringPos)] at size ⊢
  rw [inv.reassemblyData4]
  show min (max _ (c.mtu.val - 20) + 20) 65535 - 20 + 20 ≤ _
  omega

end IpLayerTop
