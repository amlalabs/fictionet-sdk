import StackProofs.Top.Glue.PollEntryIpConfiguredPaths6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import StackProofs.Top.Glue.PollNativeOwedHop6
import IpLayer.Lemmas.V6.Send.V6Parameter

/-! Unconditional `v6.parameter` directly on `IpEvolvedInv` with arbitrary live
static routes `r4`/`r6`, emitting `Whole.Step (hostConfigWithStatic ... none sg6)`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6ParameterEvolved

variable {R MB : Usize}

/-- `v6.parameter` on `IpEvolvedInv` for a packet that the host `wide` accepts. The report goes from
an address held, whatever more `wide` counts as its own. -/
theorem v6_parameter_from
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) (err : Ipv6Error)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hnow_eq : now.val = s.host.now.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    {wide : HostConfig} (haddr : Addressed6 wide (wire p.val))
    (herr : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (hcode_le : problem.code.val ≤ 3)
    (hrep_eq : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (hgrp_iff : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    ∃ h',
      v6.parameter (StackEffect.Tx.ipMem R MB) s.host now cast p problem = ok h' ∧
      HostSameCore s.host h' ∧
      h'.routes4 = s.host.routes4 ∧ h'.routes6 = s.host.routes6 ∧ h'.last6_until = s.host.last6_until ∧
      ((∃ owe sg6 q',
          (∀ gw, sg6 = some gw → ∃ dst6,
            LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv)) ∧
          TakenStep wide (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
            (.reject6 now.val (wire p.val) (IpLayerV4.castOf cast != .unicast) err owe) q' ∧
          IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' ∧
          ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s.host) s.host.now.val sg6 f) ∨
        (h' = s.host ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
  let mem := StackEffect.Tx.ipMem R MB
  let a : Ipv6Arrival := ⟨wire p.val, IpLayerV4.castOf cast != .unicast, false, false⟩
  have hcast_eq : (IpLayerV4.castOf cast != .unicast) = true ↔ cast ≠ .Unicast := by
    cases cast <;> simp [IpLayerV4.castOf]
  have hmono_ms : s.host.limit.last.val ≤ now.val := by rw [hnow_eq]; exact hinv.limitLeNow
  have hmono : s.host.limit.last.val / 100 ≤ now.val / 100 := Nat.div_le_div_right hmono_ms
  obtain ⟨hdst_nl, hdst_nsc0⟩ := addressed6_static_dst_props wide (wire p.val) (by simpa [wire_length] using h40) haddr
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
  cases ofix with
  | none =>
    exfalso
    rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, hbv⟩
    · change (wire p.val).length < 40 at hlt; rw [wire_length] at hlt; change p.length < 40 at hlt; omega
    · exact hbv.2 hv6
  | some fixed =>
    have hfx := Ipv6FixedFields.of hfix_spec
    have hfpl := hfx.payload_length_eq; have hfnh := hfx.next_header_eq
    change fixed.payload_length.val = v6PayloadLength (wire p.val) at hfpl
    change fixed.next_header.val = v6NextHeader (wire p.val) at hfnh
    have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
    obtain ⟨pl, hpl_ok, hpl_val, hpl_mj_iff⟩ := ok_of_spec (packet_payload_len_spec p fixed.next_header fixed.payload_length h40 hfnh hfpl)
    have hinv_build : ∃ inv : Slice U8,
        (if fixed.payload_length = 0#u16 then
           if fixed.next_header = 0#u8 then
             if pl = 0#usize then ok p
             else do
               let end_ ← lift (core.num.Usize.saturating_add v6.HEADER pl)
               if end_ < Slice.len p then core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := end_ } else ok p
           else do
             let end_ ← lift (core.num.Usize.saturating_add v6.HEADER pl)
             if end_ < Slice.len p then core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := end_ } else ok p
         else do
           let end_ ← lift (core.num.Usize.saturating_add v6.HEADER pl)
           if end_ < Slice.len p then core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := end_ } else ok p) = ok inv ∧
        inv.val = p.val.take (v6ErrorInspectLength (wire p.val)) ∧
        inv.length = v6ErrorInspectLength (wire p.val) := by
      have hsat_branch :
          ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧ (v6ValidJumboField (wire p.val)).isNone = true) →
          ∃ inv : Slice U8,
            (do
              let end_ ← lift (core.num.Usize.saturating_add v6.HEADER pl)
              if end_ < Slice.len p then
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := end_ }
              else ok p) = ok inv ∧
            inv.val = p.val.take (v6ErrorInspectLength (wire p.val)) ∧
            inv.length = v6ErrorInspectLength (wire p.val) := by
        intro hnmj
        have hinsp_eq : v6ErrorInspectLength (wire p.val) = min p.length (40 + pl.val) := by
          unfold v6ErrorInspectLength; rw [v6_if_f hnmj, wire_length, hpl_val]
        set endU : Usize := core.num.Usize.saturating_add v6.HEADER pl
        have hendU_val : endU.val = min (40 + pl.val) (UScalar.max .Usize) := by
          dsimp only [endU]; rw [h40_hdr, core.num.Usize.saturating_add_val_eq, Nat.min_comm]; rfl
        have hplen_le_max : p.length ≤ UScalar.max .Usize := by scalar_tac
        by_cases hlt : endU < Slice.len p
        · have hlt_v : endU.val < p.length := by scalar_tac
          have hend_eq : endU.val = 40 + pl.val := by omega
          obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ :=
            ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := endU } p (le_of_lt hlt_v))
          dsimp only at hinv_v hinv_l
          have heq_m : endU.val = v6ErrorInspectLength (wire p.val) := by rw [hinsp_eq]; omega
          refine ⟨inv, by simp only [lift, bind_ok, hlt, ↓reduceIte]; exact hinv_ok,
            by rw [hinv_v, heq_m]; simp [List.slice], by rw [hinv_l, heq_m]⟩
        · have hge_v : p.length ≤ endU.val := by scalar_tac
          have heq_m : p.length = v6ErrorInspectLength (wire p.val) := by rw [hinsp_eq]; omega
          refine ⟨p, by simp only [lift, bind_ok, hlt, ↓reduceIte],
            by rw [← heq_m]; exact (List.take_of_length_le (le_refl _)).symm, heq_m⟩
      by_cases h1 : fixed.payload_length = 0#u16
      · by_cases h2 : fixed.next_header = 0#u8
        · by_cases h3 : pl = 0#usize
          · have hmj := hpl_mj_iff.mp ⟨h1, h2, h3⟩
            have hinsp_eq : v6ErrorInspectLength (wire p.val) = p.length := by
              unfold v6ErrorInspectLength; rw [v6_if_t hmj, wire_length]
            refine ⟨p, by simp only [h1, h2, h3, ↓reduceIte],
              by rw [hinsp_eq]; exact (List.take_of_length_le (le_refl _)).symm, hinsp_eq.symm⟩
          · obtain ⟨inv, hok', hv', hl'⟩ := hsat_branch (fun hm => h3 (hpl_mj_iff.mpr hm).2.2)
            exact ⟨inv, by simp only [h1, h2, h3, ↓reduceIte]; exact hok', hv', hl'⟩
        · obtain ⟨inv, hok', hv', hl'⟩ := hsat_branch (fun hm => h2 (hpl_mj_iff.mpr hm).2.1)
          exact ⟨inv, by simp only [h1, h2, ↓reduceIte]; exact hok', hv', hl'⟩
      · obtain ⟨inv, hok', hv', hl'⟩ := hsat_branch (fun hm => h1 (hpl_mj_iff.mpr hm).1)
        exact ⟨inv, by simp only [h1, ↓reduceIte]; exact hok', hv', hl'⟩
    obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ := hinv_build
    have hinv_w : wire inv.val = (wire p.val).take (v6ErrorInspectLength (wire p.val)) := by rw [hinv_v, wire_take]
    have hinsp_ge40 : 40 ≤ v6ErrorInspectLength (wire p.val) := by
      unfold v6ErrorInspectLength; split_ifs
      · rw [wire_length]; exact h40
      · rw [wire_length]; change 40 ≤ min p.length _; omega
    have hinv_40 : 40 ≤ inv.length := by omega
    have hfix := v6_fixed_header_prefix (wire p.val) (v6ErrorInspectLength (wire p.val)) hinsp_ge40
    have hinv_v6 := hfix.version; have hinv_src := hfix.source; have hinv_dst := hfix.destination
    rw [← hinv_w] at hinv_v6 hinv_src hinv_dst
    obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper_skipping_ah inv fixed.next_header v6.HEADER (inv.length + 1) (by omega))
    have hqu_eq : quotedUpperBy true (inv.length + 1) (wire inv.val) fixed.next_header.val v6.HEADER.val =
        chainUpperBy true (v6NextHeader (wire p.val)) 40 (slice (wire p.val) 40 (v6ErrorInspectLength (wire p.val) - 40)) := by
      rw [h40_hdr, show (40#usize : Usize).val = 40 from rfl, hfnh]
      have hwl : (wire inv.val).length = inv.length := wire_length inv.val
      rw [Ipv6Carries.quotedUpperBy_eq_chainUpperBy true (wire inv.val) (inv.length + 1) (v6NextHeader (wire p.val)) 40 (by omega) (by omega)]
      congr 1; rw [hinv_w]; unfold slice; rw [List.drop_take]
    have hqu_eq' : quotedUpperBy true (inv.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) inv.val)
        fixed.next_header.val v6.HEADER.val =
        chainUpperBy true (v6NextHeader (wire p.val)) 40 (slice (wire p.val) 40 (v6ErrorInspectLength (wire p.val) - 40)) := hqu_eq
    rw [hqu_eq'] at hou_eq
    have hex_eq : (Icmp6Cause.headerError err).multicastException = problem.group := by
      cases hg : problem.group
      · unfold Icmp6Cause.multicastException
        cases he : err with
        | optionUnrecognized pos act =>
          by_cases h2 : act = 2
          · subst h2; exfalso; have := hgrp_iff.mpr ⟨pos, he⟩; rw [hg] at this; cases this
          · simp [h2]
        | _ => rfl
      · obtain ⟨pos, rfl⟩ := hgrp_iff.mp hg; rfl
    have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
      intro t ht; simp only [List.mem_map] at ht; obtain ⟨x, hx, rfl⟩ := ht
      exact le_trans (hinv.limit.past_le_last x hx) hmono
    have hrl_past : Icmp6RateLimited 9 1 (q.errors6.map (· / 100)) := hinv.limit.rate_limited
    have hcode_bv : BitVec.ofNat 8 problem.code.val = problem.code.bv := BitVec.eq_of_toNat_eq (by simp)
    have hptr_bv : BitVec.ofNat 32 problem.pointer.val = problem.pointer.bv := BitVec.eq_of_toNat_eq (by simp)
    have hquote : Icmp6Quote (40 - 40) ((wire p.val).take (v6ErrorInspectLength (wire p.val))) ((wire inv.val).take 1232) := by
      unfold Icmp6Quote ipv6MinMtu; rw [hinv_w]; exact ⟨by omega, rfl⟩
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    let rep : v6.Report6 := { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group }
    have hnone_step : ∀ (h' : IpHostV6 R MB) (sg6 : Option U128)
        (hroute : ∀ gw, sg6 = some gw → ∃ dst6, LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv))
        (hpar : v6.parameter mem s.host now cast p problem = ok h')
        (hcore' : HostSameCore s.host h')
        (hr4' : h'.routes4 = s.host.routes4) (hr6' : h'.routes6 = s.host.routes6)
        (hl6u' : h'.last6_until = s.host.last6_until)
        (hlast : h'.limit.last.val ≤ max s.host.limit.last.val now.val)
        (howes' : Owes mem h'.icmp q.owed) (hcnt' : h'.icmp.count = s.host.icmp.count)
        (hsz' : h'.icmp.size = s.host.icmp.size) (hlim' : LimitInv h'.limit q.errors6),
        (err.AllowedReport (v6IsMulticast (v6Dst (wire p.val))) .silent ∨
         Icmp6ErrorForbidden a (Icmp6Cause.headerError err).multicastException ∨
         ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∨
         e6 = [] ∨
         (∃ f, Reject6From wide (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices now.val q.errors6 (wire p.val) (IpLayerV4.castOf cast != .unicast) err (some f) ∧
           ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) q.paths (Whole.key6 f.bytes) hop)) →
        ∃ h'_, v6.parameter mem s.host now cast p problem = ok h'_ ∧ HostSameCore s.host h'_ ∧
          h'_.routes4 = s.host.routes4 ∧ h'_.routes6 = s.host.routes6 ∧ h'_.last6_until = s.host.last6_until ∧
          ((∃ owe sg6' q',
              (∀ gw, sg6' = some gw → ∃ dst6, LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv)) ∧
              TakenStep wide (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6') ipChoices q
                (.reject6 now.val (wire p.val) (IpLayerV4.castOf cast != .unicast) err owe) q' ∧
              IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h'_ } q' ∧
              ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s.host) s.host.now.val sg6' f) ∨
            (h'_ = s.host ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
      intro h' sg6 hroute hpar hcore' hr4' hr6' hl6u' hlast howes' hcnt' hsz' hlim' hwhy
      have herr' : Ipv6HasError (protocolConfig6 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6)) (wire p.val) err := herr
      have hlg' : (⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6).anycast6 (source6 (wire p.val)), false⟩ : Ipv6Arrival) = a := by
        simp [a, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf]
      have hstep : TakenStep wide (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
          (.reject6 now.val (wire p.val) (IpLayerV4.castOf cast != .unicast) err none) q := by
        refine ⟨?_, by cases q; simp [Whole.State.owe]⟩
        rcases hwhy with hopt | hforb | hrl | he6nil | hnoroute
        · left; refine ⟨haddr, none, ⟨herr', by decide, by decide, hpast_le, hrl_past, ?_⟩, trivial⟩
          rw [hlg']; exact Or.inl (not_not.mpr hopt)
        · left; refine ⟨haddr, none, ⟨herr', by decide, by decide, hpast_le, hrl_past, ?_⟩, trivial⟩
          rw [hlg']; exact Or.inr (Or.inl hforb)
        · left; refine ⟨haddr, none, ⟨herr', by decide, by decide, hpast_le, hrl_past, ?_⟩, trivial⟩
          rw [hlg']; exact Or.inr (Or.inr (by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl))
        · right; refine ⟨rfl, haddr, Or.inl ?_⟩
          rintro ⟨addr, hown⟩; simp only [nodeAddresses, hostConfigWithStatic] at hown; rw [hostOf_own6, he6nil] at hown; cases hown
        · right; exact ⟨rfl, haddr, Or.inr hnoroute⟩
      have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
      have hinv' := ipEvolvedInv_of_hostSameCore hinv h' hcore' hr4' hr6' hl6u' rfl howes' hcnt' hsz' hinv.owedWire hlim' hlimNow'
      exact ⟨h', hpar, hcore', hr4', hr6', hl6u', Or.inl ⟨none, sg6, q, hroute, hstep, hinv', nofun⟩⟩
    have hcall_report : ¬ carriesIcmp6ErrorOrRedirect a →
        v6.parameter mem s.host now cast p problem =
          v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep →
        ∃ h', v6.parameter mem s.host now cast p problem = ok h' ∧ HostSameCore s.host h' ∧
          h'.routes4 = s.host.routes4 ∧ h'.routes6 = s.host.routes6 ∧ h'.last6_until = s.host.last6_until ∧
          ((∃ owe sg6 q',
              (∀ gw, sg6 = some gw → ∃ dst6, LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv)) ∧
              TakenStep wide (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
                (.reject6 now.val (wire p.val) (IpLayerV4.castOf cast != .unicast) err owe) q' ∧
              IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' ∧
              ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s.host) s.host.now.val sg6 f) ∨
            (h' = s.host ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
      intro hncar hpar_eq
      obtain ⟨h', owe, hrep_ok, hcore', hr4', hr6', hl6u', hlast, howes', hcnt', hsz', hlim', hroute, hpost⟩ :=
        v6_report_evolved s q now cast hinv hmono inv hinv_40 (hinv_v6.trans hv6)
          (by rw [hinv_dst]; exact hdst_nl) rep (Or.inr (Or.inr ⟨problem.code, problem.pointer, hcode_le, rfl⟩))
      rw [← hpar_eq] at hrep_ok
      let srcU : U128 := ⟨BitVec.ofNat 128 (v6Src (wire inv.val))⟩
      have hsrcU_p : (⟨BitVec.ofNat 128 (v6Src (wire p.val))⟩ : U128) = srcU := by simp [srcU, hinv_src]
      let sg6 := selectRoute6 r6 srcU s.host.now
      let c' := { c with gateway6 := sg6.getD c.gateway6 }
      have hcfg_eq : hostOf c' e4 e6 g4 g6 = hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6 :=
        hostConfigWithStatic_v6_eq c e4 e6 g4 g6 sg6 (fun gw hgw => (hroute gw hgw).1)
      have hnforb_of_allow :
          v6Src (wire p.val) ≠ 0 → v6Src (wire p.val) ≠ 1 → v6IsMulticast (v6Src (wire p.val)) = false →
          ((v6IsMulticast (v6Dst (wire p.val)) = false ∧ cast = .Unicast) ∨ problem.group = true) →
          ¬ Icmp6ErrorForbidden a (decide (problem.code.bv.toNat = 2 ∧ optionAction (byteAt a.packet problem.pointer.bv.toNat) = 2)) := by
        intro hs_nz hs_nl hs_nm hallow
        unfold Icmp6ErrorForbidden
        rintro (hcar | hsc0 | ⟨hfl, hm_or_lg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
        · exact hncar hcar
        · exact hdst_nsc0 hsc0
        · rcases hallow with ⟨hnm, huni⟩ | hgt
          · rcases hm_or_lg with hm | hlg
            · rw [hnm] at hm; cases hm
            · simp [a, huni, IpLayerV4.castOf] at hlg
          · obtain ⟨pos, rfl⟩ := hgrp_iff.mp hgt
            simp only [Ipv6Error.report, show (2 : Nat) ≥ 2 by omega, ↓reduceIte, ErrorReport.parameterProblem.injEq] at hrep_eq
            obtain ⟨hc2, hp_eq⟩ := hrep_eq
            have hact2 := ipv6HasError_optionUnrec_action _ (wire p.val) pos 2 herr
            have hcode_eq : problem.code.bv.toNat = problem.code.val := rfl
            have hptr_eq : problem.pointer.bv.toNat = problem.pointer.val := rfl
            rw [hcode_eq, hptr_eq, ← hc2, ← hp_eq] at hfl
            change decide (2 = 2 ∧ optionAction (byteAt (wire p.val) pos) = 2) = false at hfl
            rw [hact2] at hfl; simp at hfl
        · exact hs_nz hs0
        · rw [hs_nm] at hsm; cases hsm
        · simp [a] at hany
        · exact hs_nl hs1
      have herr_for' : Icmp6ErrorFor (protocolConfig6 (hostOf c' e4 e6 g4 g6)) (wire p.val) (.headerError err)
          (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) := by
        refine ⟨herr, ?_⟩; rw [hrep_eq]; exact ⟨(wire inv.val).take 1232, by rw [hcode_bv, hptr_bv]⟩
      cases owe with
      | none =>
        rw [hinv_src, hinv_dst] at hpost
        rcases hpost with hs0 | hs1 | hsmc | hgrp | ⟨he6n, _⟩ |
          ⟨src_, hsrc_v, hnh_n, _, hs_nz, hs_nl, hs_nm, hallow, from_, ⟨ef, hef_m, hef_e⟩, hfrom_uni⟩ |
          ⟨hfull, hheq⟩ | hnot_rl
        · exact hnone_step h' none (fun _ h => by cases h) hrep_ok hcore' hr4' hr6' hl6u' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hs0))))))
        · exact hnone_step h' none (fun _ h => by cases h) hrep_ok hcore' hr4' hr6' hl6u' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs1⟩))))))))
        · exact hnone_step h' none (fun _ h => by cases h) hrep_ok hcore' hr4' hr6' hl6u' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsmc)))))))
        · have hgr' : (Icmp6Cause.headerError err).multicastException = false := by rw [hex_eq]; exact hgrp.2
          exact hnone_step h' none (fun _ h => by cases h) hrep_ok hcore' hr4' hr6' hl6u' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hgr', hgrp.1.imp id (fun h => hcast_eq.mpr h)⟩)))))
        · exact hnone_step h' none (fun _ h => by cases h) hrep_ok hcore' hr4' hr6' hl6u' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inr (Or.inr (Or.inl he6n))))
        · by_cases hrl : Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
          · let pay := inv.val.take 1232
            have hpay_w : wire pay = (wire inv.val).take 1232 := by simp [pay, wire_take]
            obtain ⟨out_w, pk_w, hbuilt⟩ :=
              v6_build_icmp6_witness c'.hop_limit src_ from_ (.V6ParameterProblem problem.code problem.pointer)
                (.parameterProblem problem.code.bv problem.pointer.bv (wire pay)) pay (by simp [pay]) ⟨hcode_le, rfl⟩
            have hlen_w := hbuilt.length_eq; have hsrc_w := hbuilt.source; have hdst_w := hbuilt.destination
            have htc_w := hbuilt.traffic_class; have henc_w := hbuilt.encodes
            have hpsrc_w := hbuilt.pk_source; have hpdst_w := hbuilt.pk_destination
            have hptail_w := hbuilt.pk_tail; have hi_w := hbuilt.icmp_encodes
            rw [hpay_w] at hi_w
            obtain ⟨_, hf_nm, hf_nz, hf_nl⟩ := hinv.cfgOk.addrs6_ok ef hef_m
            rw [hef_e] at hf_nm hf_nz hf_nl
            have hown_from : (nodeAddresses (hostOf c' e4 e6 g4 g6)).ownUnicast from_.bv := by
              show (hostOf c' e4 e6 g4 g6).own6 (natBytes 16 from_.val) = true
              rw [hostOf_own6]; simp only [List.any_eq_true, beq_iff_eq]; exact ⟨ef, hef_m, by rw [hef_e]⟩
            have hsrc_bv : BitVec.ofNat 128 (v6Src out_w) = from_.bv := by rw [hsrc_w]; exact BitVec.eq_of_toNat_eq (by simp)
            have hsrc_addr : Icmp6SourceAddress (nodeAddresses (hostOf c' e4 e6 g4 g6))
                (BitVec.ofNat 128 (v6Dst (wire p.val))) (BitVec.ofNat 128 (v6Src out_w)) := by
              rw [hsrc_bv]
              refine ⟨hf_nz, by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm,
                fun hu => BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_ofNat, show v6Dst (wire p.val) % 2 ^ 128 = v6Dst (wire p.val) from Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 24 16)]
                  rw [hsrcU_p] at hfrom_uni
                  exact hfrom_uni hu),
                fun _ => ⟨hown_from, by simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf]⟩⟩
            have hmay_w : Ipv6NodeMaySend (nodeAddresses (hostOf c' e4 e6 g4 g6)) true pk_w.header := by
              unfold Ipv6NodeMaySend; dsimp only; rw [hpsrc_w, hpdst_w]
              refine ⟨Or.inl hown_from,
                (by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm),
                (by rw [show src_.bv.toNat = src_.val from rfl, hsrc_v]; exact hs_nz),
                (by rintro ⟨hm, _⟩; rw [show src_.bv.toNat = src_.val from rfl, hsrc_v, hs_nm] at hm; cases hm),
                fun _ => ⟨hf_nl, by rw [show src_.bv.toNat = src_.val from rfl, hsrc_v]; exact hs_nl⟩⟩
            have hdst_bv_w : BitVec.ofNat 128 (v6Dst out_w) = src_.bv := by rw [hdst_w]; exact BitVec.eq_of_toNat_eq (by simp)
            have hresp_w : Icmp6ErrorResponse (protocolConfig6 (hostOf c' e4 e6 g4 g6))
                (nodeAddresses (hostOf c' e4 e6 g4 g6)) a (.headerError err) out_w
                (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) :=
              ⟨by simpa [a, wire_length] using h40, hv6, hnforb_of_allow hs_nz hs_nl hs_nm hallow, (fun h => by cases h),
                herr_for', ⟨pk_w, 40, henc_w _, hmay_w, hptail_w, by rw [hsrc_bv, hdst_bv_w]; exact hi_w, hquote⟩,
                by rw [hdst_w, hsrc_v], hsrc_addr⟩
            let f_w : StackBoundary.Frame := ⟨[], out_w, 0⟩
            have hrej_w : Reject6From wide (hostOf c' e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val) (IpLayerV4.castOf cast != .unicast) err (some f_w) := by
              refine ⟨haddr, some (out_w, .parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)),
                ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, rfl, by rw [htc_w]⟩
              have hlg' : (⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostOf c' e4 e6 g4 g6).anycast6 (source6 (wire p.val)), false⟩ : Ipv6Arrival) = a := rfl
              rw [hlg']; exact ⟨by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl, hresp_w⟩
            have hnfh : ¬ ∃ hop, FirstHop (hostOf c' e4 e6 g4 g6) q.paths (Whole.key6 f_w.bytes) hop := by
              rw [hsrcU_p] at hnh_n
              have hsg_none : sg6 = none := by
                cases hsg : sg6 with
                | none => rfl
                | some gw =>
                  have hne := (hroute gw hsg).1
                  have hhop_g : hop6Of gw e6 src_ = none := by
                    have hsg' : selectRoute6 r6 srcU s.host.now = some gw := hsg
                    simpa only [c', hsg', Option.getD_some] using hnh_n
                  unfold hop6Of at hhop_g; split_ifs at hhop_g
              have hc'_eq : c' = c := by simp [c', hsg_none]
              have hkey_w : Whole.key6 out_w = ⟨true, natBytes 16 from_.val, natBytes 16 src_.val, 0⟩ := by
                unfold Whole.key6; rw [source6_eq out_w (by omega), destination6_eq out_w (by omega), hsrc_w, hdst_w, htc_w]
              change ¬ ∃ hop, FirstHop _ _ (Whole.key6 out_w) hop
              rw [hkey_w]
              have hpaths' : ConfiguredPaths c' (redirOf s.host) q.paths := hc'_eq ▸ hinv.paths
              have hfh := hpaths'.firstHop6 e4 e6 g4 g6 (natBytes 16 from_.val) src_ 0
              change hop6Of c'.gateway6 e6 src_ = none at hnh_n
              rw [hnh_n] at hfh; exact hfh
            exact hnone_step h' sg6 (fun gw hgw => ⟨srcU.bv, (hroute gw hgw).2⟩) hrep_ok hcore' hr4' hr6' hl6u' hlast
              (by simpa using howes') hcnt' hsz' (by simpa using hlim')
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨f_w, by rw [← hcfg_eq]; exact hrej_w, by rw [← hcfg_eq]; exact hnfh⟩))))
          · exact hnone_step h' none (fun _ h => by cases h) hrep_ok hcore' hr4' hr6' hl6u' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
              (Or.inr (Or.inr (Or.inl hrl)))
        · exact ⟨h', hrep_ok, hcore', hr4', hr6', hl6u', Or.inr ⟨hheq, hfull⟩⟩
        · exact hnone_step h' none (fun _ h => by cases h) hrep_ok hcore' hr4' hr6' hl6u' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inr (Or.inl hnot_rl)))
      | some f =>
        obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', _, hflen, hftos, hftc, hfdst_f, howed, hsrc_a,
          pk, x, hx_eq, henc, hmay, _, htail, hi_enc⟩ := hpost
        have hrouted : RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s.host) s.host.now.val sg6 f :=
          .of_encodes hinv (henc Ipv6Walk.C (fun _ => rfl)) (hfdst_f.trans
            (Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)).symm) howed
        rw [hinv_src] at hs_nz hs_nl hs_nm hfdst_f
        rw [hinv_dst] at hallow hsrc_a
        dsimp only [rep] at hx_eq hallow; subst hx_eq
        have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c' e4 e6 g4 g6)) (nodeAddresses (hostOf c' e4 e6 g4 g6))
            a (.headerError err) f.bytes (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) :=
          ⟨by simpa [a, wire_length] using h40, hv6, hnforb_of_allow hs_nz hs_nl hs_nm hallow, (fun h => by cases h),
            herr_for', ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail, hi_enc, hquote⟩, hfdst_f, hsrc_a⟩
        have hrej : Reject6From wide (hostOf c' e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val) (IpLayerV4.castOf cast != .unicast) err (some f) := by
          refine ⟨haddr, some (f.bytes, .parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)),
            ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, rfl, by rw [hftos, hftc]⟩
          have hlg' : (⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostOf c' e4 e6 g4 g6).anycast6 (source6 (wire p.val)), false⟩ : Ipv6Arrival) = a := rfl
          rw [hlg']; exact ⟨by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩
        let q' : Whole.State := { q.owe q.paths (some f) with errors6 := q.errors6 ++ [now.val] }
        have hstep : TakenStep wide (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
            (.reject6 now.val (wire p.val) (IpLayerV4.castOf cast != .unicast) err (some f)) q' := by rw [← hcfg_eq]; exact ⟨Or.inl hrej, rfl⟩
        have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
        have hinv' := ipEvolvedInv_of_hostSameCore (q' := q') hinv h' hcore' hr4' hr6' hl6u' rfl
          (by simpa [q', Whole.State.owe] using howes') hcnt' hsz'
          (fun g hg => by
            simp only [q', Whole.State.owe, Option.toList, List.mem_append, List.mem_singleton] at hg
            rcases hg with hg | rfl
            · exact hinv.owedWire g hg
            · exact ⟨hflen, hftos⟩)
          (by simpa [q', Whole.State.owe] using hlim') hlimNow'
        exact ⟨h', hrep_ok, hcore', hr4', hr6', hl6u', Or.inl ⟨some f, sg6, q',
          fun gw hgw => ⟨srcU.bv, (hroute gw hgw).2⟩, hstep, hinv', fun _ same => by cases same; exact hrouted⟩⟩
    have hpar_eval_fn : ∀ (o : Option (U8 × Usize)),
        fictionet_proto_ip.ipv6.upper_skipping_ah inv fixed.next_header v6.HEADER = ok o →
        v6.parameter mem s.host now cast p problem =
        match o with
        | none => v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
        | some (pr_u, up_u) =>
          if pr_u = 58#u8 then
            if up_u < Slice.len inv then
              do let b_up ← Slice.index_usize inv up_u
                 if (b_up < 128#u8) || (b_up = 137#u8) then ok s.host
                 else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
            else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
          else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep := by
      intro o ho_ok
      unfold v6.parameter
      rw [hfix_ok, bind_ok]; dsimp only
      rw [hpl_ok, bind_ok, hinv_ok, bind_ok, ho_ok, bind_ok]
      cases o with
      | none => simp [lift, bind_ok, emp, rep]
      | some pr_up =>
        rcases pr_up with ⟨pr_u, up_u⟩
        dsimp only
        by_cases h58 : pr_u = 58#u8
        · subst h58; rw [v6_if_t rfl]
          change (if up_u < Slice.len inv then do
              let i4 ← inv.index_usize up_u
              if (decide (i4 < 128#u8) || decide (i4 = 137#u8)) = true then ok s.host
              else do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                      v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep
            else do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                    v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep) = _
          by_cases hlt_up : up_u < Slice.len inv
          · rw [v6_if_t hlt_up, v6_if_t hlt_up]; congr 1; funext b_up
            by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true <;> simp [lift, emp, rep]
          · rw [v6_if_f hlt_up, v6_if_f hlt_up]; simp [lift, bind_ok, emp, rep]
        · rw [v6_if_f h58]
          change (match pr_u with
            | UScalar.mk (58#8) => _
            | _ => do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                      v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep) = _
          split
          · exact absurd rfl h58
          · simp [lift, emp, rep]
    have hpar_eval := hpar_eval_fn ou hou_ok
    cases ou with
    | none =>
      exact hcall_report (fun ⟨off, hcu, _⟩ => by rw [hcu] at hou_eq; cases hou_eq) hpar_eval
    | some pr_up =>
      rcases pr_up with ⟨pr_u, up_u⟩
      dsimp only at hpar_eval
      by_cases h58 : pr_u = 58#u8
      · subst h58; rw [v6_if_t rfl] at hpar_eval
        by_cases hlt_up : up_u < Slice.len inv
        · rw [v6_if_t hlt_up] at hpar_eval
          have hlt_v : up_u.val < inv.length := by scalar_tac
          obtain ⟨b_up, hb_ok, hb_v⟩ := ok_of_spec (Slice.index_usize_spec inv up_u hlt_v)
          rw [hb_ok, bind_ok] at hpar_eval
          have hb_byte : b_up.val = byteAt (wire p.val) up_u.val := by
            have h1 : (wire inv.val)[up_u.val]? = some (UInt8.ofBitVec b_up.bv) := by
              unfold wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt_v), ← hb_v]; rfl
            have h2 : byteAt (wire inv.val) up_u.val = b_up.val := by unfold byteAt; rw [h1]; rfl
            rw [← h2, hinv_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
          by_cases hcond_i : ((b_up < 128#u8) || (b_up = 137#u8)) = true
          · have hinv_le_all : inv.length ≤ v6ErrorInspectLength (wire p.val) ∧ inv.length ≤ p.length := by
              have h1 := congrArg List.length hinv_w
              rw [wire_length, List.length_take, wire_length] at h1
              change inv.val.length = min (v6ErrorInspectLength (wire p.val)) p.val.length at h1
              change inv.val.length ≤ _ ∧ inv.val.length ≤ p.val.length; omega
            have hcar : carriesIcmp6ErrorOrRedirect a := by
              refine ⟨up_u.val, hou_eq.symm, Nat.lt_of_lt_of_le hlt_v hinv_le_all.1,
                by change up_u.val < (wire p.val).length; rw [wire_length]; exact Nat.lt_of_lt_of_le hlt_v hinv_le_all.2, ?_⟩
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond_i
              rw [← hb_byte]
              rcases hcond_i with hlt128 | h137
              · exact Or.inl (by scalar_tac)
              · exact Or.inr (by rw [h137]; rfl)
            rw [v6_if_t hcond_i] at hpar_eval
            exact hnone_step s.host none (fun _ h => by cases h) hpar_eval (hostSameCore_refl s.host)
              rfl rfl rfl (le_max_left _ _) hinv.owed rfl rfl hinv.limit (Or.inr (Or.inl (Or.inl hcar)))
          · have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
              rintro ⟨off, hcu, _, _, hb_bad⟩
              rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
              obtain ⟨_, rfl⟩ := hcu; rw [← hb_byte] at hb_bad
              apply hcond_i; simp only [Bool.or_eq_true, decide_eq_true_eq]
              rcases hb_bad with h1 | h2
              · exact Or.inl (by scalar_tac)
              · exact Or.inr (UScalar.eq_of_val_eq h2)
            rw [v6_if_f hcond_i] at hpar_eval
            exact hcall_report hncar hpar_eval
        · have hge_v : inv.length ≤ up_u.val := by scalar_tac
          have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
            rintro ⟨off, hcu, hlt_off, _, _⟩
            rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
            obtain ⟨_, rfl⟩ := hcu; change up_u.val < v6ErrorInspectLength (wire p.val) at hlt_off; omega
          rw [v6_if_f hlt_up] at hpar_eval
          exact hcall_report hncar hpar_eval
      · have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
          rintro ⟨off, hcu, _, _, _⟩
          rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
          exact h58 (UScalar.eq_of_val_eq hcu.1)
        rw [v6_if_f h58] at hpar_eval
        exact hcall_report hncar hpar_eval

/-- `v6.parameter` for a packet to an address held or a group joined. -/
theorem v6_parameter_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) (err : Ipv6Error)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hnow_eq : now.val = s.host.now.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (herr : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (hcode_le : problem.code.val ≤ 3)
    (hrep_eq : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (hgrp_iff : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    ∃ h',
      v6.parameter (StackEffect.Tx.ipMem R MB) s.host now cast p problem = ok h' ∧
      HostSameCore s.host h' ∧
      h'.routes4 = s.host.routes4 ∧ h'.routes6 = s.host.routes6 ∧ h'.last6_until = s.host.last6_until ∧
      ((∃ owe sg6 q',
          (∀ gw, sg6 = some gw → ∃ dst6,
            LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv)) ∧
          Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
            (.reject6 now.val (wire p.val) (IpLayerV4.castOf cast != .unicast) err owe) q' ∧
          IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' ∧
          ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s.host) s.host.now.val sg6 f) ∨
        (h' = s.host ∧ s.host.icmp.len.val = s.host.icmp.count.val)) :=
  v6_parameter_from s q now cast p problem err hinv hnow_eq h40 hv6 haddr herr hcode_le hrep_eq hgrp_iff

end V6ParameterEvolved

#print axioms v6_parameter_from
#print axioms v6_parameter_evolved

end StackGlue.Poll
