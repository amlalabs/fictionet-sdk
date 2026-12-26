import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Top.Routed.Inv
import IpLayer.Top.Runs.Limit4

/-! # The size that IP names when it refuses an IPv4 packet for its size

It is what the path carries (`RoutedInv.payload_limit4`): less than the packet has, and with the header no less than the floor
of a path, 552 octets or the MTU of the device (`RoutedInv.header_most4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}

/-- An IPv4 packet for `request` is longer than `most`, and `most` is no less than the floor of a path from a device of
`mtu`. -/
def Over4 (mtu : Nat) (request : fictionet_interface_datagrams.IpSend U32 Unit) (most : U32) : Prop :=
  (∃ to_, request.destination = .V4 to_) → most.val < request.payload.val ∧ min mtu 552 ≤ most.val + 20

/-- With the header, the most that IP sends to an IPv4 destination is the limit of its path. -/
theorem RoutedInv.payload_limit4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (aged : q.aged = ip.host.now.val)
    {destination : U32} : ∃ most, Host.payload_max4 mem ip.host destination = ok most ∧
      most.val + 20 = q.pmtu4.limit c.mtu.val destination.bv := by
  obtain ⟨entries, view, learned, floor, -⟩ := inv.pmtu4
  obtain ⟨most, read, value⟩ := IpLayerPmtu.payload_max4_native _ _ entries view destination
  have limit := IpLayerPmtu.ipv4CacheAt_limit entries ip.host.path_mtu_entries.1.val c.mtu.val ip.host.now
    ip.host.config.path_mtu_expiry_ms.1 destination
  rw [IpLayerPmtu.ipv4CacheAt, ← aged, ← learned, IpLayerPmtu.limit_estimates4] at limit
  have low := IpLayerPmtu.pathSlot4_floor entries ip.host.path_mtu_entries.1.val destination
    fun row here some_ => (floor row here some_).1
  have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
  refine ⟨most, read, ?_⟩
  rw [limit, value, inv.pmax.payload4]
  split
  · rename_i held
    have := low held.1
    omega
  · omega

theorem RoutedInv.header_most4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (aged : q.aged = ip.host.now.val)
    (floor : KeepsFloor4 c.mtu.val q.pmtu4) {request : fictionet_interface_datagrams.IpSend U32 Unit} {most : U32}
    (run : Host.header_for mem ip.host request = ok (.Never (.TooLarge most))) : Over4 c.mtu.val request most := by
  rintro ⟨to_, four⟩
  have over {destination : U32} {address}
      (header : Host.header4 mem ip.host request destination address = ok (.Never (.TooLarge most))) :
      most.val < request.payload.val ∧ min c.mtu.val 552 ≤ most.val + 20 := by
    obtain ⟨_, read, made⟩ := IpEffect.header4_run mem header
    obtain ⟨_, again, limit⟩ := inv.payload_limit4 aged (destination := destination)
    cases Library.ok_inj (again.symm.trans read)
    cases (IpEffect.header_to_effect _ _ _ _ _).mp made with
    | tooLarge more => exact ⟨more, limit ▸ floor.limit⟩
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | v6 there | v6Refused there => cases four.symm.trans there
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route => cases route with
    | routed _ _ _ _ _ header => exact over header
  | anyIp _ _ _ _ _ _ _ route =>
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp route with
    | routed _ _ _ _ _ header => exact over header

end IpLayerTop
