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

end IpLayerTop
