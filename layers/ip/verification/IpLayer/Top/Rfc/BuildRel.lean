import IpLayer.Step.Build
import IpLayer.Top.Rfc.IpRelCore

/-! # `Ip.build`'s state is related ct to the empty logs

The start of `ip_meets_rfc` and of the driven theorem (`Top/Driven`): the
state `Ip.build` gives is `IpRelCore`-related, at the configuration's host,
to no events and no calls, its runs from a start with `Ip.build`'s arena
counts. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **`Ip.build`'s state is related to the empty logs.** -/
theorem ip_built_rel
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {config : Config}
    {addrs4 : Slice Cidr4} {addrs6 : Slice Cidr6} {groups4 : Slice U32} {groups6 : Slice U128}
    {s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {g4' : List U32} {g6' : List U128}
    {ct : Whole.State → Prop}
    (hb : IpBuilt mem config addrs4 addrs6 groups4 groups6 s₀ g4' g6')
    (hct : ∀ q₀, q₀.slots = s₀.reasm.count.val → q₀.ring = s₀.host.icmp.count.val → ct q₀) :
    IpRelCore mem config addrs4.val addrs6.val g4' g6' ct s₀ [] [] := by
  have hinv0 := hb.inv
  have hinv6_0 := hb.v6_inv
  have hnow0 := hb.now_zero
  have hicmp_pos := hb.icmp_pos
  have hslots_pos := hb.slots_pos
  refine ⟨initialWholeState s₀.reasm.count.val s₀.host.icmp.count.val s₀.host.path_mtu_entries.1.val s₀.host.path_mtu_entries.2.val (some s₀.reasm.data_max.val), { runs := .nil ⟨initialWholeState_initial hslots_pos hicmp_pos, hct _ rfl rfl⟩, inv := hinv0, v6_entries := hinv6_0, kept := ?_, now_eq := ?_, aged := by rw [hnow0]; rfl }⟩
  · exact
      { allowed := ⟨initialWholeState s₀.reasm.count.val s₀.host.icmp.count.val s₀.host.path_mtu_entries.1.val s₀.host.path_mtu_entries.2.val (some s₀.reasm.data_max.val),
          .nil (initialWholeState_initial hslots_pos hicmp_pos)⟩
        below := rfl
        above := rfl
        up := .nil
        down := .nil }
  · rw [hnow0]; rfl

end IpLayerTop
