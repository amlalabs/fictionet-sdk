import IpLayer.Effect.Host.HeaderInside
import IpLayer.Top.Form.InHost
import IpLayer.Top.MaxSizes4
import IpLayer.Top.MaxSizes6
import IpLayer.Top.Routed.Inv

/-! # The longest datagram that the host sends to itself is the longest that it receives -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect IpLayerHost
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
  {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {tos : U8} {most : U32}

theorem RoutedInv.receives4_le (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) : receives4 (hostOf c e4 e6 g4 g6) q ≤ 65535 := by
  simp only [IpLayerTop.receives4, inv.reassemblyData4, Whole.emtu4Of]
  omega

/-- The host receives datagrams as long as its link carries, or as long as the floor of a path. -/
theorem RoutedInv.receives_floor (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    min c.mtu.val 552 ≤ IpLayerTop.receives4 (hostOf c e4 e6 g4 g6) q ∧
      min c.mtu.val 1280 ≤ IpLayerTop.receives6 (hostOf c e4 e6 g4 g6) q := by
  have link4 : (hostOf c e4 e6 g4 g6).mtu4 = c.mtu.val := rfl
  have link6 : (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := rfl
  simp only [IpLayerTop.receives4, IpLayerTop.receives6, inv.reassemblyData4, Whole.emtu4Of, link4, link6]
  omega

/-- A datagram as long as the host receives has a place in its reassembly buffers. -/
theorem RoutedInv.receives_room (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    IpLayerTop.receives4 (hostOf c e4 e6 g4 g6) q ≤ 40 + s.reasm.data_max.val ∧
      IpLayerTop.receives6 (hostOf c e4 e6 g4 g6) q ≤ 40 + s.reasm.data_max.val := by
  have link4 : (hostOf c e4 e6 g4 g6).mtu4 = c.mtu.val := rfl
  have link6 : (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := rfl
  have link : c.mtu.val ≤ s.reasm.data_max.val + 20 := (le_min (le_max_right _ _) inv.cfgOk.mtu_le).trans inv.dataRoom.1
  simp only [IpLayerTop.receives4, IpLayerTop.receives6, inv.reassemblyData4, Option.getD_some, Whole.emtu4Of, link4, link6]
  omega

theorem receives6_le (cfg : HostConfig) (q : Whole.State) : IpLayerTop.receives6 cfg q ≤ 40 + 65535 := by
  simp only [IpLayerTop.receives6]
  omega

/-- The host receives datagrams of the same length as long as its reassembly buffers stay. -/
theorem RoutedInv.receives_same {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q' : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (after : RoutedInv mem c e4 e6 r4 r6 g4 g6 s' q') (same : s'.reasm = s.reasm)
    (cfg : HostConfig) :
    IpLayerTop.receives4 cfg q' = IpLayerTop.receives4 cfg q ∧ IpLayerTop.receives6 cfg q' = IpLayerTop.receives6 cfg q := by
  have room : q'.reassembly_data4 = q.reassembly_data4 := by rw [inv.reassemblyData4, after.reassemblyData4, same]
  simp only [IpLayerTop.receives4, IpLayerTop.receives6, room, and_self]

/-- **The first of the sizes that `max_sizes4` names is what the host receives**, without the header. -/
theorem RoutedInv.max_sizes4_receives (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64) (query : U32 × U32 × U8) :
    ∃ sizes, Ip.max_sizes4 mem s now query = ok sizes ∧
      sizes.1.val + 20 = IpLayerTop.receives4 (hostOf c e4 e6 g4 g6) q := by
  obtain ⟨_, learned, _⟩ := inv.pmtu4
  obtain ⟨sizes, run, value, _⟩ := IpLayerPmtu.max_sizes4_native mem s now query _ learned
  refine ⟨sizes, run, ?_⟩
  have link : (hostOf c e4 e6 g4 g6).mtu4 = c.mtu.val := rfl
  rw [inv.pmax.payload4] at value
  simp only [IpLayerTop.receives4, inv.reassemblyData4, Whole.emtu4Of, link]
  omega

/-- So is the first of those of `max_sizes6`. -/
theorem RoutedInv.max_sizes6_receives (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (destination : U128) :
    ∃ sizes, Ip.max_sizes6 mem s destination = ok sizes ∧
      sizes.1.val + 40 = IpLayerTop.receives6 (hostOf c e4 e6 g4 g6) q := by
  obtain ⟨_, learned, _⟩ := inv.pmtu
  obtain ⟨sizes, run, value, _⟩ := IpLayerPmtu.max_sizes6_native mem s _ learned destination
  refine ⟨sizes, run, ?_⟩
  have link : (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := rfl
  have room : c.mtu.val ≤ s.reasm.data_max.val + 20 := (le_min (le_max_right _ _) inv.cfgOk.mtu_le).trans inv.dataRoom.1
  have least := inv.pmax.mtu6_le
  rw [inv.pmax.payload6] at value
  simp only [IpLayerTop.receives6, inv.reassemblyData4, Option.getD_some, link]
  omega

theorem RoutedInv.receives4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {d : Std.Array U8 4#usize}
    (inside : InsideMost mem s tos (.V4 d) most) : most.val + 20 = receives4 (hostOf c e4 e6 g4 g6) q := by
  cases inside with
  | v4 sizes =>
    obtain ⟨_, again, value⟩ := inv.max_sizes4_receives s.host.now (0#u32, _, tos)
    cases Library.ok_inj (sizes.symm.trans again)
    exact value

theorem RoutedInv.receives6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {d : Std.Array U8 16#usize}
    (inside : InsideMost mem s tos (.V6 d) most) : most.val + 40 = receives6 (hostOf c e4 e6 g4 g6) q := by
  cases inside with
  | v6 sizes =>
    obtain ⟨_, again, value⟩ := inv.max_sizes6_receives _
    cases Library.ok_inj (sizes.symm.trans again)
    exact value

end IpLayerTop
