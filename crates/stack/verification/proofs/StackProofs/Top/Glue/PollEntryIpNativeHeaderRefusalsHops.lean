import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsAux
import IpLayer.Top.Routed.PathsHop

/-! Operative and candidate provisional `FirstHop` and no-route witnesses for
pre-offer `.Never (.TooLarge _)` and `.Never .NoRoute` refusals across
arbitrary installed IPv4 and IPv6 static route tables. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderRefusalsHops

/-- Unconditional operative IPv6 `FirstHop` witness from `ConfiguredHop6 ... (some nh)`
for arbitrary installed static routes `r6`: returns either a direct `.normal`
`FirstHop` on `hostOf` (on-link, cached, or default gateway) or a `.routed`
`FirstHop` on `hostConfigWithStatic ... none (some gw)` (off-link, uncached,
static route matched). -/
theorem ipNative_firstHop6_of_configuredHop6_some
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {router : U32} {st : HostPaths}
    {now : U64} {src : List UInt8} {dst nh : U128} {tos : Nat}
    (valid : RoutedPaths c redir router st)
    (hConf : ConfiguredHop6 c e6 r6 now dst (some nh)) :
    let k : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
    (∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop) ∨
      ∃ gw, LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv now.val (some gw.bv) ∧
        FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gw)) st k
          (natBytes 16 gw.val) := by
  dsimp only
  set k : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  by_cases hdir : direct6 (hostOf c e4 e6 g4 g6) (natBytes 16 dst.val) = true
  · exact Or.inl ⟨k.destination, .onLink hdir⟩
  · have hremote : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = false :=
      Bool.eq_false_iff.mpr hdir
    cases hfound : st.route k with
    | some entry =>
      refine Or.inl ⟨entry.gateway, .cached entry hremote hfound (fun g own => ?_) ?_ rfl⟩
      · have key : entry.key = k := by simpa using List.find?_some hfound
        rw [(valid.entries6 entry (List.mem_of_find?_eq_some hfound) (by rw [key])).2.2] at own
        cases own
      intro hrep
      have hmem : entry.gateway ∈ st.failed := hrep.2.1
      rw [valid.failed] at hmem
      exact List.not_mem_nil hmem
    | none =>
      have hnotdir : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
          e6.networks.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
            (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := fun hd =>
        hdir ((direct6_iff c e4 e6 g4 g6 dst).mpr hd)
      unfold hop6Of at hhop
      simp only [hnotdir, ↓reduceIte] at hhop
      cases sg with
      | none =>
        simp only [Option.getD_none] at hhop
        by_cases hg0 : c.gateway6 = 0#u128
        · simp [hg0] at hhop
        · refine Or.inl ⟨natBytes 16 c.gateway6.val,
            .byDefault (natBytes 16 c.gateway6.val) hremote (fun _ h => by rw [hfound] at h; cases h)
              ?_ (fun hrep => by have hm := hrep.2.1; rw [valid.failed] at hm; exact List.not_mem_nil hm) rfl⟩
          simp [k, defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg0]
      | some gw =>
        simp only [Option.getD_some] at hhop
        refine Or.inr ⟨gw, hlpm,
          .byDefault (natBytes 16 gw.val) hremote (fun _ h => by rw [hfound] at h; cases h)
            (by simp [k, defaultGateways, hostConfigWithStatic])
            (fun hrep => by have hm := hrep.2.1; rw [valid.failed] at hm; exact List.not_mem_nil hm) rfl⟩

/-- Unconditional operative IPv6 no-route witness from `ConfiguredHop6 ... none`
for arbitrary installed static routes `r6`: since `routeMatches6` excludes zero
gateways, no static route can have matched, forcing `c.gateway6 = 0#u128` and
no `FirstHop` on unmodified `st`. -/
theorem ipNative_no_firstHop6_of_configuredHop6_none
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {router : U32} {st : HostPaths}
    {now : U64} {src : List UInt8} {dst : U128} {tos : Nat}
    (valid : RoutedPaths c redir router st)
    (hConf : ConfiguredHop6 c e6 r6 now dst none) :
    ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  obtain ⟨sg, hlpm, hhop⟩ := hConf
  have hnotdir : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.networks.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := by
    intro hd
    unfold hop6Of at hhop
    simp only [hd, ↓reduceIte] at hhop
    cases hhop
  have hzero : sg.getD c.gateway6 = 0#u128 := by
    unfold hop6Of at hhop
    simp only [hnotdir, ↓reduceIte] at hhop
    by_cases hz : sg.getD c.gateway6 = 0#u128
    · exact hz
    · simp only [hz, ↓reduceIte] at hhop
      cases hhop
  have hsgNone : sg = none := by
    cases sg with
    | none => rfl
    | some gw =>
      simp only [Option.getD_some] at hzero
      obtain ⟨r, _, hmatch, hgw, _⟩ := hlpm
      exact False.elim (hmatch.2.2.1 (by rw [hgw, hzero]; rfl))
  subst hsgNone
  have hhopNone : hop6Of c.gateway6 e6 dst = none := by
    simpa only [Option.getD_none] using hhop.symm
  have hfh6 := RoutedPaths.firstHop6_of c e4 e6 g4 g6 redir st valid src dst tos
  rw [hhopNone] at hfh6
  exact hfh6

end NativeHeaderRefusalsHops

#print axioms ipNative_firstHop6_of_configuredHop6_some
#print axioms ipNative_no_firstHop6_of_configuredHop6_none

end StackGlue.Poll
