import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Lemmas.V6.Send.V6ReportFrom

/-! # IPv6 ICMPv6 errors (`v6.report`)

This file: `v6_report_spec_3`, `v6_report_spec`, `v6_fixed_header_prefix`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- `v6.report` once the source of the packet and its groups have passed. -/
private theorem report_chosen6 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {now : U64} (clock : s.host.now = now) (inv0 inv1 inv2 : Slice U8) (source destination : U128)
    (hsrc_nz : source ≠ 0#u128) (hsrc_nl : source ≠ 1#u128) (hsrc_nm : multicast6 (natBytes 16 source.val) = false)
    (hdst_nl : destination ≠ 1#u128) (rep : v6.Report6)
    (place : rep.timeout = true → s.host.icmp.len.val < s.host.icmp.count.val) (hrep_msg : IsError6 rep.error) :
    ∃ h' ring left drops,
      (do
        let own ← v6.Host.own6 mem s.host destination
        if own then reportFrom6 mem s.host now inv0 inv1 inv2 rep source destination
        else if s.host.v6_len > 0#usize then do
          let held ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6
          let first ← Slice.index_usize held 0#usize
          reportFrom6 mem s.host now inv0 inv1 inv2 rep source first.address
        else ok s.host) = ok h' ∧
      ((∃ owe, ReportLeft6 mem (hostOf c e4 e6 g4 g6) s.host q now now.val rep.timeout h' owe ring left drops ∧
        Told6From mem (hostOf c e4 e6 g4 g6) e6 (router6 c r6 source now) q.errors6 now rep (wire (inv0.val ++ inv1.val ++ inv2.val))
          source destination s.host h' ring owe) ∨
      (e6.held ≠ [] ∧ hop6Of (router6 c r6 source now) e6 source ≠ none ∧ ∃ no, MessageLost mem (hostOf c e4 e6 g4 g6) s.host q now
        now.val rep.timeout (48 + min (inv0.length + inv1.length + inv2.length) 1232) h' no ring left drops)) := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := inv.addr6
  obtain ⟨b_own, hown_ok, hown_val⟩ := ok_of_spec (own6_spec mem s.host s6 hs6 hs6le destination)
  rw [hs6eq] at hown_val
  have from_step (from_ : U128) (held : ∃ e ∈ e6.held, e.address = from_) uni :=
    (report_from6 inv clock inv0 inv1 inv2 source destination hsrc_nz hsrc_nl hsrc_nm rep place hrep_msg from_ held uni).imp
      fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ => And.imp_right (Or.imp_right fun lost =>
        And.intro (show e6.held ≠ [] from fun none_ => by obtain ⟨_, inside, _⟩ := held; rw [none_] at inside; cases inside) lost)
  by_cases hown : b_own = true
  · have hmem_dst : ∃ e ∈ e6.held, e.address = destination := by
      rw [hown] at hown_val
      obtain ⟨e, he, hd⟩ := List.any_eq_true.mp hown_val.symm
      exact ⟨e, he, by simpa using hd⟩
    obtain ⟨h', ring, left, drops, hbody, hrest⟩ := from_step destination hmem_dst (fun _ => rfl)
    exact ⟨h', ring, left, drops, v6_step_bind hown_ok (by rw [hown, v6_if_t rfl]; exact hbody), hrest⟩
  · have hown_f : b_own = false := Bool.eq_false_iff.mpr hown
    have hnot_own : ¬ (nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst destination.bv := by
      intro ⟨hu, _, _, _⟩
      rcases hu with h1 | hlb
      · simp only [nodeAddresses] at h1; rw [hostOf_own6] at h1
        simp only [List.any_eq_true, beq_iff_eq] at h1
        obtain ⟨e, he, heq⟩ := h1
        have heq' : e.address = destination :=
          UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) heq).symm
        rw [hown_f] at hown_val
        have := List.any_eq_false.mp hown_val.symm e he
        simp [heq'] at this
      · exact hdst_nl (UScalar.eq_of_val_eq hlb)
    by_cases hv6_pos : s.host.v6_len > 0#usize
    · have h0lt_v6 : 0 < s.host.v6_len.val := hv6_pos
      have hs6_0 : 0 < s6.length := by omega
      obtain ⟨c0, hc0_ok, hc0_v⟩ := ok_of_spec (Slice.index_usize_spec s6 0#usize hs6_0)
      have hc0_mem : c0 ∈ e6.held := by
        rw [← hs6eq]
        have h0s : 0 < s6.val.length := hs6_0
        have : (s6.val.take s.host.v6_len.val)[0]'(by simp [h0lt_v6, h0s]) = c0 := by rw [List.getElem_take, hc0_v]; rfl
        rw [← this]; exact List.getElem_mem _
      obtain ⟨h', ring, left, drops, hbody, hrest⟩ := from_step c0.address ⟨c0, hc0_mem, rfl⟩ (fun hu => absurd hu hnot_own)
      refine ⟨h', ring, left, drops, ?_, hrest⟩
      exact v6_step_bind hown_ok (by
        rw [hown_f, v6_if_f (by decide), v6_if_t hv6_pos]
        exact v6_step_bind hs6 (v6_step_bind hc0_ok hbody))
    · have hv6_0 : s.host.v6_len.val = 0 := by
        have : ¬ (0 : Nat) < s.host.v6_len.val := hv6_pos
        omega
      have he6_nil : e6.held = [] := by rw [← hs6eq, hv6_0]; rfl
      refine ⟨s.host, _, q, [], ?_, .inl ⟨none, .unneeded inv, .inl ⟨he6_nil, rfl⟩⟩⟩
      exact v6_step_bind hown_ok (by rw [hown_f, v6_if_f (by decide), v6_if_f hv6_pos])

/-- What `v6.report` leaves, called about the packet `quoted` of `octets` octets that came in a frame `cast`: a message or the reason
for none, or the loss of one that may go. -/
def ReportEnds6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig) (e6 : Addresses6) (gw : U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (rep : v6.Report6) (quoted : Bytes) (source destination octets : Nat) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop :=
  (∃ owe, ReportLeft6 mem cfg host q now now.val rep.timeout h' owe ring left drops ∧
    Reported6 mem cfg e6 gw q.errors6 now cast rep quoted source destination host h' ring owe) ∨
  (Tells6 e6 gw cast rep source destination ∧ ∃ no,
    MessageLost mem cfg host q now now.val rep.timeout (48 + min octets 1232) h' no ring left drops)

/-- Full specification of `v6.report` over all `LinkCast` values and a 3-piece invoking packet `[inv0, inv1, inv2]`. -/
theorem v6_report_spec_3 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {now : U64} (clock : s.host.now = now) (cast : fictionet_interface_packets.LinkCast)
    (inv0 inv1 inv2 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (rep : v6.Report6) (place : rep.timeout = true → s.host.icmp.len.val < s.host.icmp.count.val) (hrep_msg : IsError6 rep.error) :
    ∃ h' ring left drops, v6.report mem s.host now cast (Array.make 3#usize [inv0, inv1, inv2]) rep = ok h' ∧
      ReportEnds6 mem (hostOf c e4 e6 g4 g6) e6 (router6 c r6 ⟨BitVec.ofNat 128 (v6Src (wire inv0.val))⟩ now) s.host q now cast rep
        (wire (inv0.val ++ inv1.val ++ inv2.val)) (v6Src (wire inv0.val)) (v6Dst (wire inv0.val))
        (inv0.length + inv1.length + inv2.length) h' ring left drops := by
  let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, inv1, inv2]
  have hi0 : Array.index_usize invoking 0#usize = ok inv0 := rfl
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
  cases ofix with
  | none =>
    exfalso
    rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, hbv⟩
    · change (wire inv0.val).length < 40 at hlt; rw [wire_length] at hlt; change inv0.length < 40 at hlt; omega
    · exact hbv.2 hv6
  | some fixed =>
    have hfx := Ipv6FixedFields.of hfix_spec
    have hsrc := hfx.source_eq; have hdst := hfx.destination_eq
    change fixed.source.val = v6Src (wire inv0.val) at hsrc
    change fixed.destination.val = v6Dst (wire inv0.val) at hdst
    obtain ⟨bm_s, hbm_s, hbm_sv⟩ := ok_of_spec (multicast_spec fixed.source)
    have hmc_s_iff : bm_s = v6IsMulticast (v6Src (wire inv0.val)) := by
      rw [hbm_sv, multicast6_natBytes fixed.source.val (u128_lt _), hsrc]; rfl
    by_cases hbad_s : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || bm_s) = true
    · have hbad_prop : v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_s
        rcases hbad_s with (h0 | h1) | hm
        · exact Or.inl (by rw [← hsrc, h0]; rfl)
        · exact Or.inr (Or.inl (by rw [← hsrc, h1]; rfl))
        · exact Or.inr (Or.inr (by rw [← hmc_s_iff]; exact hm))
      refine ⟨s.host, _, q, [], ?_, .inl ⟨none, .unneeded inv, ?_⟩⟩
      · unfold v6.report
        exact v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (v6_if_t hbad_s)))
      · rcases hbad_prop with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · have hs_nz : fixed.source ≠ 0#u128 := by
        intro h; apply hbad_s; simp [h]
      have hs_nl : fixed.source ≠ 1#u128 := by
        intro h; apply hbad_s; simp [h]
      have hs_nm_b : bm_s = false := by
        cases h : bm_s
        · rfl
        · exact absurd (by simp [h]) hbad_s
      have hs_nm : multicast6 (natBytes 16 fixed.source.val) = false := by rw [← hbm_sv]; exact hs_nm_b
      have hvs_nz : v6Src (wire inv0.val) ≠ 0 := fun h => hs_nz (UScalar.eq_of_val_eq (by rw [hsrc, h]; rfl))
      have hvs_nl : v6Src (wire inv0.val) ≠ 1 := fun h => hs_nl (UScalar.eq_of_val_eq (by rw [hsrc, h]; rfl))
      have hvs_nm : v6IsMulticast (v6Src (wire inv0.val)) = false := by rw [← hmc_s_iff]; exact hs_nm_b
      obtain ⟨bm_d, hbm_d, hbm_dv⟩ := ok_of_spec (multicast_spec fixed.destination)
      have hmc_d_iff : bm_d = v6IsMulticast (v6Dst (wire inv0.val)) := by
        rw [hbm_dv, multicast6_natBytes fixed.destination.val (u128_lt _), hdst]; rfl
      have hdst_nl_u : fixed.destination ≠ 1#u128 := fun h => hdst_nl (by rw [← hdst, h]; rfl)
      have hdst_bv : fixed.destination.bv = BitVec.ofNat 128 (v6Dst (wire inv0.val)) := by
        rw [← hdst]; exact BitVec.eq_of_toNat_eq (by simp)
      have hsrc_u : fixed.source = ⟨BitVec.ofNat 128 (v6Src (wire inv0.val))⟩ := by
        rw [← hsrc]; exact UScalar.eq_of_val_eq (by simp)
      have hsrc_n := hsrc_u ▸ hsrc
      have hcond_eq : ∀ (isUni : Bool),
          (((bm_d || !isUni) && !rep.group) = true ↔
            ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ isUni = false) ∧ rep.group = false)) := by
        intro isUni; rw [← hmc_d_iff]; cases bm_d <;> cases isUni <;> cases rep.group <;> simp
      have hrun_inner : ∀ (isUni : Bool),
          (isUni = true ↔ cast = .Unicast) →
          (if (bm_d || !isUni) && !rep.group then ok s.host
           else do
            let own ← v6.Host.own6 mem s.host fixed.destination
            if own then reportFrom6 mem s.host now inv0 inv1 inv2 rep fixed.source fixed.destination
            else if s.host.v6_len > 0#usize then do
              let held ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6
              let first ← Slice.index_usize held 0#usize
              reportFrom6 mem s.host now inv0 inv1 inv2 rep fixed.source first.address
            else ok s.host) = v6.report mem s.host now cast invoking rep →
          ∃ h' ring left drops, v6.report mem s.host now cast invoking rep = ok h' ∧
            ReportEnds6 mem (hostOf c e4 e6 g4 g6) e6 (router6 c r6 ⟨BitVec.ofNat 128 (v6Src (wire inv0.val))⟩ now) s.host q now cast rep
              (wire (inv0.val ++ inv1.val ++ inv2.val)) (v6Src (wire inv0.val)) (v6Dst (wire inv0.val))
              (inv0.length + inv1.length + inv2.length) h' ring left drops := by
        intro isUni hisUni hrep_eq
        by_cases hgrp : ((bm_d || !isUni) && !rep.group) = true
        · rw [v6_if_t hgrp] at hrep_eq
          obtain ⟨hmc_or, hrgf⟩ := (hcond_eq isUni).mp hgrp
          have hgrp_c : (v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false :=
            ⟨hmc_or.imp id (fun h hf => by rw [hisUni.mpr hf] at h; cases h), hrgf⟩
          exact ⟨s.host, _, q, [], hrep_eq.symm, .inl ⟨none, .unneeded inv, .inr (.inr (.inr (.inl hgrp_c)))⟩⟩
        · rw [v6_if_f hgrp] at hrep_eq
          have hallow : (v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true := by
            by_cases hrg : rep.group = true
            · exact Or.inr hrg
            · have hrgf : rep.group = false := Bool.eq_false_iff.mpr hrg
              have hnf := mt (hcond_eq isUni).mpr hgrp
              cases hmd : v6IsMulticast (v6Dst (wire inv0.val))
              · cases hi : isUni
                · exfalso; exact hnf ⟨Or.inr hi, hrgf⟩
                · exact Or.inl ⟨rfl, hisUni.mp hi⟩
              · exfalso; exact hnf ⟨Or.inl hmd, hrgf⟩
          obtain ⟨h', ring, left, drops, hinner, ends⟩ := report_chosen6 inv clock inv0 inv1 inv2 fixed.source fixed.destination
            hs_nz hs_nl hs_nm hdst_nl_u rep place hrep_msg
          rw [hsrc_u] at ends
          refine ⟨h', ring, left, drops, hrep_eq.symm.trans hinner, ?_⟩
          obtain ⟨owe, reported, hpost⟩ | ⟨held, hop, lost⟩ := ends
          swap
          · exact .inr ⟨⟨hvs_nz, hvs_nl, hvs_nm, hallow, held, _, hsrc_n, hop⟩, lost⟩
          refine .inl ⟨owe, reported, ?_⟩
          cases owe with
          | none =>
            rcases hpost with h1 | ⟨h2, hheq, from_, hfe, hfu⟩ | h3 | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨_, hsrc_n, h2, hheq, hvs_nz, hvs_nl, hvs_nm, hallow, from_, hfe, fun hu => ?_⟩)))))
              rw [← hdst_bv] at hu; rw [hfu hu, hdst]
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))))
          | some f =>
            obtain ⟨limited, short, fits, goes, rest⟩ := hpost
            rw [hdst_bv] at rest
            exact ⟨hvs_nz, hvs_nl, hvs_nm, hallow, limited, short, fits, ⟨_, hsrc_n, goes⟩, rest⟩
      cases cast with
      | Unicast =>
        refine hrun_inner true (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm
      | Multicast =>
        refine hrun_inner false (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm
      | Broadcast =>
        refine hrun_inner false (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm

/-- Single-slice corollary of `v6_report_spec_3`. -/
theorem v6_report_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {now : U64} (clock : s.host.now = now) (cast : fictionet_interface_packets.LinkCast)
    (inv0 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6) (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (rep : v6.Report6) (place : rep.timeout = true → s.host.icmp.len.val < s.host.icmp.count.val) (hrep_msg : IsError6 rep.error) :
    ∃ h' ring left drops, v6.report mem s.host now cast
        (Array.make 3#usize [inv0, Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8)]) rep = ok h' ∧
      ReportEnds6 mem (hostOf c e4 e6 g4 g6) e6 (router6 c r6 ⟨BitVec.ofNat 128 (v6Src (wire inv0.val))⟩ now) s.host q now cast rep
        (wire inv0.val) (v6Src (wire inv0.val)) (v6Dst (wire inv0.val)) inv0.length h' ring left drops := by
  have value : (Array.to_slice (Std.Array.empty U8)).val = [] := rfl
  have length : (Array.to_slice (Std.Array.empty U8)).length = 0 := rfl
  simpa only [value, length, List.append_nil, Nat.add_zero] using
    v6_report_spec_3 inv clock cast inv0 (Array.to_slice (Std.Array.empty U8)) (Array.to_slice (Std.Array.empty U8)) h40 hv6 hdst_nl
      rep place hrep_msg

/-! ## `v6.parameter` (100% unconditional Parameter Problem refinement) -/

/-- The fixed IPv6 header fields of the first `n` octets of `b` are those of `b`. -/
structure FixedHeaderPrefix (b : Bytes) (n : Nat) : Prop where
  version : v6Version (b.take n) = v6Version b
  source : v6Src (b.take n) = v6Src b
  destination : v6Dst (b.take n) = v6Dst b
  next_header : v6NextHeader (b.take n) = v6NextHeader b
  payload_length : v6PayloadLength (b.take n) = v6PayloadLength b

theorem v6_fixed_header_prefix (b : Bytes) (n : Nat) (h40 : 40 ≤ n) :
    FixedHeaderPrefix b n := by
  have hb : ∀ i < 40, byteAt (b.take n) i = byteAt b i := fun i hi => by
    unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
  have hbe : ∀ off len, off + len ≤ 40 → beNat (b.take n) off len = beNat b off len := fun off len h => by
    unfold beNat; apply List.foldl_ext; intro acc k hk
    have hk' := List.mem_range.mp hk; rw [hb (off + k) (by omega)]
  exact
    { version := by unfold v6Version; rw [hb 0 (by omega)]
      source := by unfold v6Src; exact hbe 8 16 (by omega)
      destination := by unfold v6Dst; exact hbe 24 16 (by omega)
      next_header := by unfold v6NextHeader; rw [hb 6 (by omega)]
      payload_length := by unfold v6PayloadLength be16; exact hbe 4 2 (by omega) }

end IpLayerV6
