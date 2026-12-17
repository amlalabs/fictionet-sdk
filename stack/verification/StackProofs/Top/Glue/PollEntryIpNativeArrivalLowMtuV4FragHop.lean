import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Lemmas.V4.EndSlot

/-! Native IPv4 static-route hop bridge (`firstHopWithStatic_of_configuredHop4_native`,
`not_firstHopWithStatic_of_configuredHop4_none_native`) and reassembly-filter
helper (`IpNativeEvolvedInv.with_reasm_filter4`) directly on `IpNativeEvolvedInv`
under `NoStaleRoute4` and `Routes4NoBcastTie`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeLowMtuV4FragHop

variable {R MB : Usize}

/-- Replace `s.reasm` and filter one key out of `q.reasm` inside `IpNativeEvolvedInv`. -/
theorem IpNativeEvolvedInv.with_reasm_filter4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {reasmCfg : HostConfig}
    (hto : ∀ k, timeout reasmCfg k = timeout (hostOf c e4 e6 g4 g6) k)
    {r1 : reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {k : Key}
    (hr1 : ReasmInv (ipMem R MB) reasmCfg r1 (q.reasm.filter (fun e => decide (e.1 ≠ k))))
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max)
    (hhold : r1.holding = r1.count) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } :=
  hinv.with_reasm_eq r1 (q.reasm.filter (fun e => decide (e.1 ≠ k))) (fun k _ _ => hto k) hr1 hcnt hdm
    (hhold.trans (hcnt.trans hinv.holdNone.symm))
    (fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1)
    (fun s0 d0 p0 i0 r0 hm => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm).1)

private def nativeFallbackHop4 (c : Config) (e4 : List Cidr4) (sg : Option U32) : Option U32 :=
  match sg with
  | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
  | some gw => gatewayHop4 e4 gw

private theorem native_hop4WithStatic_eq_fallback (c : Config) (e4 : List Cidr4)
    (redir : Option (U32 × U32 × U8 × U32)) (sg : Option U32) (src dst : U32) (tos : U8) :
    hop4WithStatic c e4 redir sg src dst tos =
      if direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then some dst
      else
        match redir with
        | some (rs, rd, rt, rg) =>
            if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 e4 rg else nativeFallbackHop4 c e4 sg
        | none => nativeFallbackHop4 c e4 sg := rfl

private theorem native_redirOf_bcast_false
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {rs rd : U32} {rt : U8} {rg : U32}
    (hred : redirOf s.host = some (rs, rd, rt, rg)) :
    s.host.redirect4_set = true ∧ bcastHop4 e4 rg = false := by
  unfold redirOf at hred
  split_ifs at hred with hs
  injection hred with hp
  have hrg : s.host.redirect4_gw = rg := congrArg (fun x => x.2.2.2) hp
  exact ⟨hs, hrg ▸ hinv.redirGateway hs⟩

private theorem native_hop4WithStatic_split_some
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {sg : Option U32} {src dst y : U32} {tos : U8}
    (hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (hhop : hop4WithStatic c e4 (redirOf s.host) sg src dst tos = some y) :
    (∃ rg, redirOf s.host = some (src, dst, tos, rg) ∧ y = rg) ∨
    ((∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) ∧
      nativeFallbackHop4 c e4 sg = some y) := by
  rw [native_hop4WithStatic_eq_fallback, hdir] at hhop
  simp only [Bool.false_eq_true, ↓reduceIte] at hhop
  cases hred : redirOf s.host with
  | none =>
    rw [hred] at hhop
    exact Or.inr ⟨(fun _ _ _ _ h => by cases h), hhop⟩
  | some qr =>
    rcases qr with ⟨rs, rd, rt, rg⟩
    rw [hred] at hhop
    by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
    · obtain ⟨rfl, rfl, rfl⟩ := hm
      have hnb := (native_redirOf_bcast_false hinv hred).2
      simp only [and_self, ↓reduceIte, gatewayHop4, hnb, Bool.false_eq_true, Option.some.injEq] at hhop
      exact Or.inl ⟨rg, rfl, hhop.symm⟩
    · simp only [hm, ↓reduceIte] at hhop
      refine Or.inr ⟨fun rs' rd' rt' rg' h' => ?_, hhop⟩
      injection h' with hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ : rs = rs' ∧ rd = rd' ∧ rt = rt' ∧ rg = rg' :=
        ⟨congrArg Prod.fst hp, congrArg (fun x => x.2.1) hp,
         congrArg (fun x => x.2.2.1) hp, congrArg (fun x => x.2.2.2) hp⟩
      exact hm

private theorem native_firstHopWithStatic_v4_nil_iff
    (cfg : HostConfig) (r6 : List routes.Route6) (paths : HostPaths) (now : Nat)
    (k : PathKey) (hk : k.ipv6 = false) (hop : List UInt8) :
    FirstHopWithStatic cfg [] r6 paths now k hop ↔ FirstHop cfg paths k hop := by
  constructor
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | static4 _ _ _ _ matched => simp [LongestPrefixRoute4] at matched
    | static6 _ hv6 => rw [hk] at hv6; cases hv6
    | byDefault _ remote noEntry _ listed usable legal => exact .byDefault hop remote noEntry listed usable legal
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | byDefault _ remote noEntry listed usable legal =>
      exact .byDefault hop remote noEntry (by simp [hk, LongestPrefixRoute4]) listed usable legal

/-- Convert a native `ConfiguredHop4 ... (some nh)` witness into RFC
`FirstHopWithStatic` under `NoStaleRoute4` (unconditional when `r4 = []`). -/
theorem firstHopWithStatic_of_configuredHop4_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {now : U64} {src dst nh : U32} {tos : U8}
    (hhop : ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst tos (some nh)) :
    FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 nh.val) := by
  rcases hns with rfl | hns_ok
  · rw [native_firstHopWithStatic_v4_nil_iff _ _ _ _ _ rfl]
    obtain ⟨sg, hlpm, heq⟩ := hhop
    have hsg : sg = none := by
      cases sg with
      | none => rfl
      | some gw => simp [staticRoutes4Of, LongestPrefixRoute4] at hlpm
    subst hsg
    exact (ConfiguredPaths.firstHop4_iff c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths src dst tos (natBytes 4 nh.val)).mpr
      ⟨nh, heq.symm, rfl⟩
  · obtain ⟨sg, hlpm, heq⟩ := hhop
    have hhop' : hop4WithStatic c e4 (redirOf s.host) sg src dst tos = some nh := heq.symm
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hnot_rep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) q.paths false g := by
      intro g hr; unfold Replaceable at hr; rw [hinv.paths.failed] at hr; simp at hr
    cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | true =>
      rw [native_hop4WithStatic_eq_fallback, hdir] at hhop'
      simp only [↓reduceIte, Option.some.injEq] at hhop'; subst hhop'
      exact .onLink (by rw [hdir_eq, hdir])
    | false =>
      have hrem : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
        rw [hdir_eq, hdir]
      rcases native_hop4WithStatic_split_some hinv hdir hhop' with ⟨rg, hred, hrg_eq⟩ | ⟨hmiss, hfb⟩
      · subst nh
        have hnb := (native_redirOf_bcast_false hinv hred).2
        have hfound := (hinv.paths.inForce src dst tos rg hred)
        exact .cached ⟨k, natBytes 4 rg.val⟩ hrem hfound (hnot_rep _)
          (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl rg hnb)
      · have hno_ent : ∀ e, q.paths.route k = some e → Replaceable (hostOf c e4 e6 g4 g6) q.paths false e.gateway := by
          intro e he; rw [route_none_of_noStaleRoute4 hns_ok src dst tos hmiss] at he; cases he
        cases sg with
        | some gw =>
          simp only [nativeFallbackHop4, gatewayHop4] at hfb
          by_cases hbc : bcastHop4 e4 gw = true
          · simp [hbc] at hfb
          · have hnb : bcastHop4 e4 gw = false := Bool.eq_false_iff.mpr hbc
            simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
            have hdst_a4 : addr4 k.destination = dst.bv := by dsimp only [k]; rw [addr4_natBytes dst]
            exact .static4 gw.bv rfl hrem hno_ent (by rw [hdst_a4]; exact hlpm)
              (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gw hnb)
        | none =>
          simp only [nativeFallbackHop4, gatewayHop4] at hfb
          by_cases h0 : c.gateway4 = 0#u32
          · simp [h0] at hfb
          · simp only [h0, ↓reduceIte] at hfb
            by_cases hbc : bcastHop4 e4 c.gateway4 = true
            · simp [hbc] at hfb
            · have hnb : bcastHop4 e4 c.gateway4 = false := Bool.eq_false_iff.mpr hbc
              simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
              have hdst_a4 : addr4 k.destination = dst.bv := by dsimp only [k]; rw [addr4_natBytes dst]
              have hlisted : natBytes 4 c.gateway4.val ∈ defaultGateways (hostOf c e4 e6 g4 g6) false := by
                simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, h0]
              exact .byDefault (natBytes 4 c.gateway4.val) hrem hno_ent
                (by dsimp only [k]; rw [hdst_a4]; exact hlpm) hlisted (hnot_rep _)
                (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl c.gateway4 hnb)

/-- When `ConfiguredHop4 ... none` holds, no RFC `FirstHopWithStatic` exists
(unconditional when `r4 = []`, and under `NoStaleRoute4` + `Routes4NoBcastTie`). -/
theorem not_firstHopWithStatic_of_configuredHop4_none_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (htie : Routes4NoBcastTie e4 r4)
    {now : U64} {src dst : U32} {tos : U8}
    (hno : ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst tos none) :
    ¬ ∃ hop, FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now.val
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  rintro ⟨hop, hfh⟩
  rcases hns with rfl | hns_ok
  · rw [native_firstHopWithStatic_v4_nil_iff _ _ _ _ _ rfl] at hfh
    obtain ⟨y, hy, _⟩ := (ConfiguredPaths.firstHop4_iff c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths src dst tos hop).mp hfh
    obtain ⟨sg, hlpm, heq⟩ := hno
    have hsg : sg = none := by
      cases sg with
      | none => rfl
      | some gw => simp [staticRoutes4Of, LongestPrefixRoute4] at hlpm
    subst hsg
    change hop4WithStatic c e4 (redirOf s.host) none src dst tos = some y at hy
    rw [← heq] at hy; cases hy
  · obtain ⟨sg, hlpm, heq⟩ := hno
    have hhop : hop4WithStatic c e4 (redirOf s.host) sg src dst tos = none := heq.symm
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      unfold direct; simp only [Bool.false_eq_true, ↓reduceIte]; exact direct4_indep c e4 e6 g4 g6 _ _
    have hdir_f : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      cases hd : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
      | false => rfl
      | true => rw [native_hop4WithStatic_eq_fallback, hd] at hhop; simp at hhop
    have hrem : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      rw [hdir_eq, hdir_f]
    have hmiss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos) := by
      intro rs rd rt rg hred ⟨rfl, rfl, rfl⟩
      have hnb := (native_redirOf_bcast_false hinv hred).2
      rw [native_hop4WithStatic_eq_fallback, hdir_f, hred] at hhop
      simp [gatewayHop4, hnb] at hhop
    have hfb_none : nativeFallbackHop4 c e4 sg = none := by
      rw [native_hop4WithStatic_eq_fallback, hdir_f] at hhop; simp only [Bool.false_eq_true, ↓reduceIte] at hhop
      cases hred : redirOf s.host with
      | none => rw [hred] at hhop; exact hhop
      | some qr =>
        rcases qr with ⟨rs, rd, rt, rg⟩; rw [hred] at hhop
        have hnm : ¬ (rs = src ∧ rd = dst ∧ rt = tos) := hmiss rs rd rt rg hred
        simp only [hnm, ↓reduceIte] at hhop; exact hhop
    have hdst_a4 : addr4 k.destination = dst.bv := by dsimp only [k]; rw [addr4_natBytes dst]
    cases hfh with
    | onLink here => rw [hrem] at here; cases here
    | cached e _ found _ _ => rw [route_none_of_noStaleRoute4 hns_ok src dst tos hmiss] at found; cases found
    | static6 _ hv6 => cases hv6
    | static4 gw' _ _ _ matched legal =>
      rw [hdst_a4] at matched
      cases sg with
      | none => exact lpm4_some_not_none matched hlpm
      | some gw =>
        have hbc_gw : bcastHop4 e4 gw = true := by
          simp only [nativeFallbackHop4, gatewayHop4] at hfb_none
          by_contra hnb; have hf : bcastHop4 e4 gw = false := Bool.eq_false_iff.mpr hnb
          simp [hf] at hfb_none
        let gw'U : U32 := UScalar.ofNat gw'.toNat (by have := gw'.isLt; change gw'.toNat ≤ 4294967295; omega)
        have hbc_gw' : bcastHop4 e4 gw'U = true := by
          have hte := htie dst.bv now.val gw.bv gw' hlpm matched
          have hgw_eq : UScalar.ofNat gw.bv.toNat (by have := gw.bv.isLt; change gw.bv.toNat ≤ 4294967295; omega) = gw :=
            UScalar.eq_of_val_eq (by simp)
          rw [hgw_eq, hbc_gw] at hte; exact hte.symm
        exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hrem gw'U hbc_gw' (by simpa [gw'U] using legal)
    | byDefault _ _ _ noStatic listed _ legal =>
      simp only [Bool.false_eq_true, ↓reduceIte] at noStatic
      rw [addr4_natBytes dst] at noStatic
      cases sg with
      | some gw => exact lpm4_some_not_none hlpm noStatic
      | none =>
        by_cases hgw0 : c.gateway4 = 0#u32
        · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] at listed
        · have hbc : bcastHop4 e4 c.gateway4 = true := by
            simp only [nativeFallbackHop4, hgw0, ↓reduceIte, gatewayHop4] at hfb_none
            by_contra hnb; have hf : bcastHop4 e4 c.gateway4 = false := Bool.eq_false_iff.mpr hnb
            simp [hf] at hfb_none
          have hg_eq : hop = natBytes 4 c.gateway4.val := by
            simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] using listed
          subst hg_eq
          exact illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hrem c.gateway4 hbc legal

end NativeLowMtuV4FragHop

#print axioms IpNativeEvolvedInv.with_reasm_filter4
#print axioms firstHopWithStatic_of_configuredHop4_native
#print axioms not_firstHopWithStatic_of_configuredHop4_none_native

end StackGlue.Poll
