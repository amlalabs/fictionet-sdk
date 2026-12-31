import Ipv6Upper
import IpLayer.Lemmas.V6.Field.DecodeFragmentProps
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3

/-! # What `v6.parameter` calls

It reports about the octets of the packet the rules quote, or it leaves the host as it is, for a packet that carries
an ICMPv6 error or Redirect. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem v6_parameter_call (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (problem : v6.Problem) (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (group anycast : Bool) :
    let a : Ipv6Arrival := ⟨wire p.val, group, anycast, false⟩
    (carriesIcmp6ErrorOrRedirect a ∧ v6.parameter mem host now cast p problem = ok host) ∨
    (¬ carriesIcmp6ErrorOrRedirect a ∧ ∃ inv : Slice U8, 40 ≤ inv.length ∧
      wire inv.val = (wire p.val).take (v6ErrorInspectLength (wire p.val)) ∧
      v6.parameter mem host now cast p problem = v6.report mem host now cast
        (Array.make 3#usize [inv, Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8)])
        { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group, timeout := false }) := by
  intro a
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
  cases ofix with
  | none =>
    exfalso
    rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, hbv⟩
    · change (wire p.val).length < 40 at hlt; rw [wire_length] at hlt; change p.length < 40 at hlt; omega
    · exact hbv.2 hv6
  | some fixed =>
    have hfx := Ipv6FixedFields.of hfix_spec
    have hfpl := hfx.payload_length_eq; have hfnh := hfx.next_header_eq; have hfsrc := hfx.source_eq
    have hfdst := hfx.destination_eq
    change fixed.payload_length.val = v6PayloadLength (wire p.val) at hfpl
    change fixed.next_header.val = v6NextHeader (wire p.val) at hfnh
    change fixed.source.val = v6Src (wire p.val) at hfsrc
    change fixed.destination.val = v6Dst (wire p.val) at hfdst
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
    have hinsp_le : v6ErrorInspectLength (wire p.val) ≤ p.length := by
      unfold v6ErrorInspectLength; split_ifs
      · rw [wire_length]
      · rw [wire_length]; exact Nat.min_le_left _ _
    have hinv_40 : 40 ≤ inv.length := by omega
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
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    let rep : v6.Report6 := { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group, timeout := false }
    have hpar_eval_fn : ∀ (o : Option (U8 × Usize)),
        fictionet_proto_ip.ipv6.upper_skipping_ah inv fixed.next_header v6.HEADER = ok o →
        v6.parameter mem host now cast p problem =
        match o with
        | none => v6.report mem host now cast (Array.make 3#usize [inv, emp, emp]) rep
        | some (pr_u, up_u) =>
          if pr_u = 58#u8 then
            if up_u < Slice.len inv then
              do let b_up ← Slice.index_usize inv up_u
                 if (b_up < 128#u8) || (b_up = 137#u8) then ok host
                 else v6.report mem host now cast (Array.make 3#usize [inv, emp, emp]) rep
            else v6.report mem host now cast (Array.make 3#usize [inv, emp, emp]) rep
          else v6.report mem host now cast (Array.make 3#usize [inv, emp, emp]) rep := by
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
              if (decide (i4 < 128#u8) || decide (i4 = 137#u8)) = true then ok host
              else do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                      v6.report mem host now cast (Array.make 3#usize [inv, s_1, s1]) rep
            else do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                    v6.report mem host now cast (Array.make 3#usize [inv, s_1, s1]) rep) = _
          by_cases hlt_up : up_u < Slice.len inv
          · rw [v6_if_t hlt_up, v6_if_t hlt_up]; congr 1; funext b_up
            by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true <;> simp [lift, emp, rep]
          · rw [v6_if_f hlt_up, v6_if_f hlt_up]; simp [lift, bind_ok, emp, rep]
        · rw [v6_if_f h58]
          change (match pr_u with
            | UScalar.mk (58#8) => _
            | _ => do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                      v6.report mem host now cast (Array.make 3#usize [inv, s_1, s1]) rep) = _
          split
          · exact absurd rfl h58
          · simp [lift, emp, rep]
    have hpar_eval := hpar_eval_fn ou hou_ok
    cases ou with
    | none =>
      have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by rintro ⟨off, hcu, _⟩; rw [hcu] at hou_eq; cases hou_eq
      exact .inr ⟨hncar, inv, hinv_40, hinv_w, hpar_eval⟩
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
              rw [wire_length, List.length_take, wire_length] at h1; omega
            have hcar : carriesIcmp6ErrorOrRedirect a := by
              refine ⟨up_u.val, hou_eq.symm, Nat.lt_of_lt_of_le hlt_v hinv_le_all.1,
                by change up_u.val < (wire p.val).length; rw [wire_length]; exact Nat.lt_of_lt_of_le hlt_v hinv_le_all.2, ?_⟩
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond_i
              rw [← hb_byte]
              rcases hcond_i with hlt128 | h137
              · exact Or.inl (by scalar_tac)
              · exact Or.inr (by rw [h137]; rfl)
            rw [v6_if_t hcond_i] at hpar_eval
            exact .inl ⟨hcar, hpar_eval⟩
          · have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
              rintro ⟨off, hcu, _, _, hb_bad⟩
              rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
              obtain ⟨_, rfl⟩ := hcu; rw [← hb_byte] at hb_bad
              apply hcond_i; simp only [Bool.or_eq_true, decide_eq_true_eq]
              rcases hb_bad with h1 | h2
              · exact Or.inl (by scalar_tac)
              · exact Or.inr (UScalar.eq_of_val_eq h2)
            rw [v6_if_f hcond_i] at hpar_eval
            exact .inr ⟨hncar, inv, hinv_40, hinv_w, hpar_eval⟩
        · have hge_v : inv.length ≤ up_u.val := by scalar_tac
          have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
            rintro ⟨off, hcu, hlt_off, _, _⟩
            rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
            obtain ⟨_, rfl⟩ := hcu; change up_u.val < v6ErrorInspectLength (wire p.val) at hlt_off; omega
          rw [v6_if_f hlt_up] at hpar_eval
          exact .inr ⟨hncar, inv, hinv_40, hinv_w, hpar_eval⟩
      · have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
          rintro ⟨off, hcu, _, _, _⟩
          rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
          exact h58 (UScalar.eq_of_val_eq hcu.1)
        rw [v6_if_f h58] at hpar_eval
        exact .inr ⟨hncar, inv, hinv_40, hinv_w, hpar_eval⟩

end IpLayerV6
