import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtu

/-! Core low-MTU (`68..575`) IPv6 arrival primitives directly on
`IpNativeEvolvedInv` and `IpNativeEvolvedAt`:
- `addressed6_multicast_of_lt_1280` proves every accepted IPv6 packet under
  `c.mtu.val < 1280` targets a multicast destination (since `e6 = []`);
- `v6_for_us6_of_lt_1280`, `v6_parameter_eq_host_of_v6_len_zero`,
  `v6_parameter_step_of_e6_nil`, and `v6_timed_out_eq_host_of_v6_len_zero`
  establish that `v6.parameter` and `v6.timed_out` are silent no-ops when
  `v6_len = 0#usize`;
- `IpNativeEvolvedInv.with_reasm_eq`, `ipNativeEvolved_close_le`,
  `controlOnly_of_nativeEvolvedAt`, and `native_leftOwed_of_set_now` provide
  clock-closing and reassembly-update utilities on `IpNativeEvolvedAt`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

abbrev IpHostLowV6 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

abbrev IpReasmLowV6 (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section NativeArrivalLowMtuV6Core

variable {R MB : Usize}

theorem v6_low_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Section 1: Multicast destination and silent low-MTU ICMPv6 error paths -/

/-- Whenever `c.mtu.val < 1280` (forcing `e6 = []`), every packet accepted by
`Addressed6 (hostOf c e4 e6 g4 g6)` targets a multicast IPv6 address. -/
theorem addressed6_multicast_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (hOk : NativeConfigOk c e4 e6 g4 g6) (hlt : c.mtu.val < 1280)
    {p : Bytes} (_h40 : 40 ≤ p.length)
    (hAddr : Addressed6 (hostOf c e4 e6 g4 g6) p) :
    multicast6 (destination6 p) = true := by
  have he6 : e6 = [] := hOk.e6_nil_of_lt_1280 hlt
  have hownF : (hostOf c e4 e6 g4 g6).own6 (destination6 p) = false := by
    rw [hostOf_own6, he6]; rfl
  have h2 := hAddr.2.1
  rw [hownF, Bool.false_or, Bool.and_eq_true] at h2
  exact h2.1

/-- Exact `v6.Host.for_us6` specification on `IpNativeEvolvedInv` when `c.mtu.val < 1280`. -/
theorem v6_for_us6_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 1280) (d : U128) :
    v6.Host.for_us6 (ipMem R MB) s.host d ⦃ b =>
      b = ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) ||
           (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val)) ⦄ := by
  let mem := ipMem R MB
  obtain ⟨he6, hv6z⟩ := hinv.e6_nil_and_v6_len_zero_of_lt_1280 hlt
  obtain ⟨s6, hs6, _, _⟩ := hinv.addr6
  unfold v6.Host.for_us6
  have hall1 : (d = v6.ALL_NODES_1) ↔ natBytes 16 d.val = allNodes1 := by
    have hnb : natBytes 16 338958331222012082418099330867817086977 = allNodes1 := by decide
    rw [← hnb]
    have hc1 : v6.ALL_NODES_1.val = 338958331222012082418099330867817086977 := by unfold v6.ALL_NODES_1; rfl
    exact ⟨fun e => by rw [e, hc1], fun e => UScalar.eq_of_val_eq (by
      rw [hc1]; exact natBytes16_inj _ _ (u128_lt d) (by norm_num) e)⟩
  have hall2 : (d = v6.ALL_NODES_2) ↔ natBytes 16 d.val = allNodes2 := by
    have hnb : natBytes 16 338963523518870617245727861364146307073 = allNodes2 := by decide
    rw [← hnb]
    have hc2 : v6.ALL_NODES_2.val = 338963523518870617245727861364146307073 := by unfold v6.ALL_NODES_2; rfl
    exact ⟨fun e => by rw [e, hc2], fun e => UScalar.eq_of_val_eq (by
      rw [hc2]; exact natBytes16_inj _ _ (u128_lt d) (by norm_num) e)⟩
  by_cases ha : ((d = v6.ALL_NODES_1) || (d = v6.ALL_NODES_2)) = true
  · simp only [ha, ↓reduceIte, WP.spec_ok, hostOf_own6, hostOf_groups6]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2] at ha
    rcases ha with h1 | h2
    · simp [h1]
    · simp [h2]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    change (do
      let addresses ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6
      v6.Host.for_us6_loop mem s.host.config s.host.v4 s.host.v4_len s.host.v6 s.host.v6_len
        s.host.last4 s.host.last6 s.host.limit s.host.limit4 s.host.icmp s.host.payload_max
        s.host.routes4_len s.host.routes6_len s.host.now s.host.last4_until s.host.last6_until
        s.host.routes4 s.host.routes6 s.host.want_wake s.host.redirect4_src s.host.redirect4_dst
        s.host.redirect4_tos s.host.redirect4_set s.host.redirect4_gw s.host.groups4_len s.host.groups6_len
        s.host.groups4 s.host.groups6 s.host.pmtu6 s.host.path_mtu_entries s.host.has_pmtu4 s.host.has_pmtu6
        s.host.ident4 s.host.ident4_wake s.host.link_mtu6 s.host.six s.host.acquiring4 s.host.pmtu4
        s.host.address_limits s.host.route_limits d addresses 0#usize) ⦃ _ ⦄
    have hlt0 : ¬ ((0#usize : Usize) < s.host.v6_len) := by rw [hv6z]; decide
    rw [hs6, bind_ok, v6.Host.for_us6_loop]
    simp only [hlt0, ↓reduceIte]
    have hna : natBytes 16 d.val ≠ allNodes1 ∧ natBytes 16 d.val ≠ allNodes2 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2, not_or] at ha; exact ha
    have hany : s.host.config.any_ip = false := by rw [hinv.cfgEq]; exact hinv.anyIpOff
    step as ⟨sh, hsh, _⟩
    have hshv : sh.val = d.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
    by_cases h255 : sh = 255#u128
    · simp only [h255, ↓reduceIte]
      obtain ⟨b2, hb2_ok, hb2⟩ := ok_of_spec (host_has_group6_spec mem s.host d hinv.groups6Len)
      change (do let b2 ← Host.has_group6 mem s.host d; if b2 then ok true else if s.host.config.any_ip then v6.Host.any_ip_ours6 mem s.host d else ok false) ⦃ _ ⦄
      rw [hb2_ok, bind_ok]
      have hg6 : (s.host.groups6.val.take s.host.groups6_len.val) = g6 := hinv.groups6Take
      rw [hg6] at hb2
      have hgrp : (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val) = g6.any (fun g => decide (g = d)) := by
        rw [hostOf_groups6, he6]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_nil, Bool.false_eq_true, or_false,
          hna.1, hna.2, false_or, List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨g, hg, heqd⟩
          exact ⟨g, hg, UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt g) (u128_lt d) heqd.symm)⟩
        · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
      have hown : (hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) = false := by rw [hostOf_own6, he6]; rfl
      cases hb2t : b2 with
      | true =>
        simp only [↓reduceIte, WP.spec_ok, hown, Bool.false_or, hgrp]
        rw [← hb2, hb2t]
      | false =>
        simp only [Bool.false_eq_true, hany, ↓reduceIte, WP.spec_ok, hown, Bool.false_or, hgrp]
        rw [← hb2, hb2t]
    · simp only [h255, hany, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hne255 : d.val / 2 ^ 120 ≠ 255 := fun e => h255 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl))
      have hown : (hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) = false := by rw [hostOf_own6, he6]; rfl
      have hgrp : (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val) = false := by
        rw [hostOf_groups6, he6]
        apply Bool.eq_false_iff.mpr
        intro hmem
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_nil, Bool.false_eq_true, or_false,
          hna.1, hna.2, false_or, List.any_eq_true] at hmem
        obtain ⟨g, hg, heqd⟩ := hmem
        have hgd : g = d := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt g) (u128_lt d) heqd.symm)
        subst hgd
        exact hne255 (hinv.cfgOk.groups6_ok g hg).1
      rw [hown, hgrp]; rfl

private theorem match_u8_58 {α : Type} (x : U8) (a b : α) :
    (match x with | UScalar.mk 58#8 => a | _ => b) = if x = 58#u8 then a else b := by
  cases x with | mk bv =>
    by_cases h : bv = 58#8
    · subst h; rfl
    · have hne : UScalar.mk (ty := .U8) bv ≠ 58#u8 := fun e => h (by injection e)
      simp [h, hne]

/-- Whenever `host.v6_len = 0#usize`, `v6.parameter` always returns `ok host`
unchanged without queueing any ICMPv6 error or touching `host.limit`. -/
theorem v6_parameter_eq_host_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (problem : v6.Problem)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize) :
    v6.parameter mem host now cast p problem = ok host := by
  unfold v6.parameter
  obtain ⟨ofix, hfix, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
  refine v6_low_bind hfix ?_
  cases ofix with
  | none => rfl
  | some fixed =>
    dsimp only
    have hfx := Ipv6FixedFields.of hfix_spec
    have h40p : 40 ≤ p.length := by simpa [wire_length] using hfx.len_ge_40
    obtain ⟨pl, hpl_ok, _, _⟩ := ok_of_spec
      (packet_payload_len_spec p fixed.next_header fixed.payload_length h40p hfx.next_header_eq hfx.payload_length_eq)
    refine v6_low_bind hpl_ok ?_
    have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
    have hsat : ∃ inv : Slice U8,
        (do
          let «end» ← lift (core.num.Usize.saturating_add v6.HEADER pl)
          if «end» < Slice.len p then
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» }
          else ok p) = ok inv ∧ 40 ≤ inv.length := by
      set endU : Usize := core.num.Usize.saturating_add v6.HEADER pl
      have hend_ge : 40 ≤ endU.val := by
        dsimp only [endU]; rw [h40_hdr, core.num.Usize.saturating_add_val_eq]
        have h40v : (40#usize : Usize).val = 40 := rfl
        have hmax : 40 ≤ UScalar.max UScalarTy.Usize := by scalar_tac
        rw [h40v]; exact le_min hmax (by omega)
      by_cases hlt : endU < Slice.len p
      · have hlt_v : endU.val < p.length := by scalar_tac
        obtain ⟨inv, hinv_ok, _, hinv_l⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := endU } p (le_of_lt hlt_v))
        dsimp only at hinv_l
        exact ⟨inv, by simp only [lift, bind_ok, hlt, ↓reduceIte]; exact hinv_ok, by omega⟩
      · exact ⟨p, by simp only [lift, bind_ok, hlt, ↓reduceIte], h40p⟩
    obtain ⟨inv, hinv_ok, hinv_40⟩ : ∃ inv : Slice U8,
        (if fixed.payload_length = 0#u16 then
           if fixed.next_header = 0#u8 then
             if pl = 0#usize then ok p
             else do
               let «end» ← lift (core.num.Usize.saturating_add v6.HEADER pl)
               if «end» < Slice.len p then
                 core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» }
               else ok p
           else do
             let «end» ← lift (core.num.Usize.saturating_add v6.HEADER pl)
             if «end» < Slice.len p then
               core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» }
             else ok p
         else do
           let «end» ← lift (core.num.Usize.saturating_add v6.HEADER pl)
           if «end» < Slice.len p then
             core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» }
           else ok p) = ok inv ∧ 40 ≤ inv.length := by
      split_ifs
      · exact ⟨p, rfl, h40p⟩
      · exact hsat
      · exact hsat
      · exact hsat
    refine v6_low_bind hinv_ok ?_
    obtain ⟨ou, hou_ok, _⟩ := ok_of_spec (Ipv6Upper.ipv6_upper inv fixed.next_header v6.HEADER (inv.length + 1) (by omega))
    refine v6_low_bind hou_ok ?_
    have hrep := fun inv0 => v6_report_eq_host_of_v6_len_zero mem host s6 now cast inv0
      { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group } has6 hZero
    cases ou with
    | none =>
      simp only [lift, bind_ok]; exact hrep _
    | some p1 =>
      rcases p1 with ⟨i, upper⟩
      refine (match_u8_58 i _ _).trans ?_
      by_cases h58 : i = 58#u8
      · simp only [h58, ↓reduceIte]
        by_cases hlt : upper < Slice.len inv
        · simp only [hlt, ↓reduceIte]
          have hlt_v : upper.val < inv.length := by scalar_tac
          obtain ⟨b, hb_ok, _⟩ := ok_of_spec (Slice.index_usize_spec inv upper hlt_v)
          refine v6_low_bind hb_ok ?_
          split_ifs
          · rfl
          · simp only [lift, bind_ok]; exact hrep _
        · simp only [hlt, ↓reduceIte, lift, bind_ok]; exact hrep _
      · simp only [h58, ↓reduceIte, lift, bind_ok]; exact hrep _

/-- When `e6 = []`, the RFC `Whole.Step` for `.reject6 ... err none` holds
immediately for any addressed packet without changing state. -/
theorem v6_parameter_step_of_e6_nil
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (he6 : e6 = []) (q : Whole.State) (t : Nat) (p : Bytes) (group : Bool) (err : Ipv6Error)
    (hAddr : Addressed6 (hostOf c e4 e6 g4 g6) p) :
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.reject6 t p group err none) q := by
  refine ⟨Or.inr ⟨rfl, hAddr, Or.inl ?_⟩, by cases q; simp [Whole.State.owe]⟩
  rintro ⟨addr, hown⟩
  simp only [nodeAddresses] at hown
  rw [hostOf_own6, he6] at hown
  cases hown

/-- Whenever `host.v6_len = 0#usize`, `v6.timed_out` on a gathering IPv6 slot
always returns `ok host` unchanged. -/
theorem v6_timed_out_eq_host_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (atIdx : Usize) (now : U64)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize)
    (hwf : ReasmWf mem gathered) (hat : atIdx.val < gathered.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering) :
    v6.timed_out mem host gathered atIdx now = ok host := by
  let sl := ss.val[atIdx.val]'hvl
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem gathered atIdx hwf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl_s = sl := rfl
  rw [hsl_eq] at hslot_ok
  have hnf : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl_u, unit, hunit_post⟩ := reasm_unit_spec mem gathered atIdx hwf hat hnf ss bs hss hbs
  have hsl_u : ss.val[atIdx.val]'hvl_u = sl := rfl
  have hunit_ok := hunit_post.ok_eq
  have hunit_len := hunit_post.len_eq
  rw [hsl_u] at hunit_len
  obtain ⟨w1, w0, hss', hbs', _, _, hswfs, _, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss'; subst hss'
  rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
  have hswf := hswfs atIdx.val hat
  have hne_free : sl.phase ≠ .Free := by rw [hgath]; intro hc; cases hc
  have hhz_le : sl.head.val + sl.zero.val ≤ unit.length := by
    have hz_le_reach : sl.zero.val ≤ sl.reach.val := hswf.zeroBound hne_free
    have htb : sl.total = reasm.UNKNOWN ∨ (sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ gathered.data_max.val) :=
      hswf.totalBound hne_free
    rcases htb with hu | ⟨hge, _⟩
    · rw [hu] at hunit_len; simp only [↓reduceIte] at hunit_len; omega
    · by_cases hu : sl.total = reasm.UNKNOWN
      · rw [hu] at hunit_len; simp only [↓reduceIte] at hunit_len; omega
      · rw [ite_eq_right hu] at hunit_len; omega
  have hhead_le : sl.head.val ≤ unit.length := by omega
  obtain ⟨inv, hinv_ok, _, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit hhead_le)
  have hu_max : unit.length ≤ Usize.max := by scalar_tac
  obtain ⟨iSum, hiSum_ok, hiSum_v⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := sl.zero) (by omega))
  obtain ⟨tail, htail_ok, _, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sl.head, «end» := iSum } unit
      (by show sl.head.val ≤ iSum.val; rw [hiSum_v]; omega) (by rw [hiSum_v]; exact hhz_le))
  obtain ⟨ou, hou_ok, _⟩ := ok_of_spec (Ipv6Upper.ipv6_upper tail sl.next 0#usize (tail.length + 1) (by omega))
  have hrep := v6_report_eq_host_of_v6_len_zero mem host s6 now sl.cast
    (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail])
    { error := .V6TimeExceeded 1#u8, group := false } has6 hZero
  unfold v6.timed_out
  refine v6_low_bind hslot_ok (v6_low_bind hunit_ok (v6_low_bind hinv_ok (v6_low_bind hiSum_ok
    (v6_low_bind htail_ok (v6_low_bind hou_ok ?_)))))
  cases ou with
  | none => simp only [lift, bind_ok]; exact hrep
  | some p1 =>
    rcases p1 with ⟨i1, upper⟩
    refine (match_u8_58 i1 _ _).trans ?_
    by_cases h58 : i1 = 58#u8
    · simp only [h58, ↓reduceIte]
      by_cases hlt : upper < Slice.len tail
      · simp only [hlt, ↓reduceIte]
        have hlt_v : upper.val < tail.length := by scalar_tac
        obtain ⟨b, hb_ok, _⟩ := ok_of_spec (Slice.index_usize_spec tail upper hlt_v)
        refine v6_low_bind hb_ok ?_
        split_ifs
        · rfl
        · simp only [lift, bind_ok]; exact hrep
      · simp only [hlt, ↓reduceIte, lift, bind_ok]; exact hrep
    · simp only [h58, ↓reduceIte, lift, bind_ok]; exact hrep

/-! ## Section 2: `IpNativeEvolvedInv` & `IpNativeEvolvedAt` utilities -/

/-- Update `s.reasm` and `q.reasm` inside `IpNativeEvolvedInv` when `count`,
`data_max`, and `holding` are preserved and every surviving entry keeps `sound`
and `v4Live`. -/
theorem IpNativeEvolvedInv.with_reasm_eq
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig}
    (hto : ∀ k, timeout rCfg k = timeout (hostOf c e4 e6 g4 g6) k)
    (r1 : IpReasmLowV6 R MB) (qr1 : List (Key × Reassembly))
    (hrinv : ReasmInv (ipMem R MB) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max)
    (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } where
  memLaws := hinv.memLaws; cfgEq := hinv.cfgEq; cfgOk := hinv.cfgOk; pmax := hinv.pmax.frame rfl rfl rfl
  addr4 := hinv.addr4; addr6 := hinv.addr6
  groups4Len := hinv.groups4Len; groups4Take := hinv.groups4Take
  groups6Len := hinv.groups6Len; groups6Take := hinv.groups6Take
  last4 := hinv.last4; last4Redir := hinv.last4Redir; redirGateway := hinv.redirGateway
  routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
  reasm := ⟨rCfg, hto, hrinv⟩
  owed := hinv.owed; icmpCountHalf := hinv.icmpCountHalf
  icmpSizeMtu := hinv.icmpSizeMtu; icmpSizeMax := hinv.icmpSizeMax
  owedWire := hinv.owedWire; limit := hinv.limit; limit4 := hinv.limit4
  limitLeNow := hinv.limitLeNow; nowBelowMax := hinv.nowBelowMax
  paths := hinv.paths; ident4Valid := hinv.ident4Valid; ident4Clock := hinv.ident4Clock
  ident4Deadline := hinv.ident4Deadline; sent4Ids := hinv.sent4Ids; heldNone := hinv.heldNone
  anyIpOff := hinv.anyIpOff; routes4Len := hinv.routes4Len; routes4Take := hinv.routes4Take
  routes6Len := hinv.routes6Len; routes6Take := hinv.routes6Take
  expiry6Min := hinv.expiry6Min; expiry4Min := hinv.expiry4Min; agedLe := hinv.agedLe
  slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
  ringFrozen := hinv.ringFrozen
  dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20; rw [hdm]; exact hinv.dataRoom
  reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
  sound := hsound; v4Live := hv4; pmtu := hinv.pmtu; pmtu4 := hinv.pmtu4
  acquiring4 := hinv.acquiring4; sixLen := hinv.sixLen; six := hinv.six; sixValid := hinv.sixValid
  holdNone := by show r1.holding = r1.count; rw [hhold, hcnt]; exact hinv.holdNone

/-- Lift a `Whole.Step` run over non-reconfiguring events into `IpNativeEvolvedStep`
via `.normal`. -/
theorem runs_normal_of_whole_native
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {st : IpEvolvedState} {q' : Whole.State} {evs : List Whole.Ev}
    (hHostCfg : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hNr : ∀ ev ∈ evs, ¬ ev.Reconfig)
    (hRuns : Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) evs q') :
    Machines.Rfc.Runs (· = st) (IpNativeEvolvedStep c₀) (evs.map .normal) { st with q := q' } := by
  induction hRuns with
  | nil h0 => subst h0; exact .nil rfl
  | snoc hpre hstep ih =>
    rename_i es q1 q2 e
    have hnr_pre : ∀ ev ∈ es, ¬ ev.Reconfig := fun ev hm => hNr ev (List.mem_append_left _ hm)
    have hnr_e : ¬ e.Reconfig := hNr e (List.mem_append_right _ (List.mem_singleton_self _))
    rw [List.map_append, List.map_singleton]
    refine .snoc (ih hnr_pre) ⟨q2, (Whole.hostStep_iff hnr_e).2 ?_, rfl⟩
    have hhc : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
      have h6 : q1.six = st.q.six := by
        clear hNr ih hstep hnr_e hnr_pre
        induction hpre with
        | nil h0 => subst h0; rfl
        | snoc _ hst' ih' => exact (Whole.step_six hst').trans ih'
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts at hHostCfg ⊢
      simpa only [h6] using hHostCfg
    change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 e q2
    rw [hhc]; exact hstep

/-- Append a relative `IpNativeEvolvedStep` run onto a rooted run. -/
theorem ipNativeEvolved_runs_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {l es : List IpEvolvedEv} {st st' : IpEvolvedState}
    (h1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st)
    (h2 : Machines.Rfc.Runs (· = st) (IpNativeEvolvedStep c₀) es st') :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ es) st' := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih => rw [← List.append_assoc]; exact .snoc ih hstep

/-- Close a native evolved arrival trace at clock `t`, optionally appending one
silent `.normal (.age t k4 k6)` event to synchronize `q.aged` and `r.latest`. -/
theorem ipNativeEvolved_close_le
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s' : StackDriven.IpState R MB} {l es : List IpEvolvedEv} {h xs : List IpEv}
    {st0 st' : IpEvolvedState} {t : Nat}
    (hrun0 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (hsound0 : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hcfgBase : c = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := c.gateway6 })
    (haddrs4 : st'.addrs4 = e4) (hroutes4 : st'.routes4 = r4) (hroutes6 : st'.routes6 = r6)
    (hruns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ es) st')
    (hinv' : IpNativeEvolvedInv c e4 e6 r4 r6 st'.groups4 st'.groups6 s' st'.q)
    (hinv6' : ReasmV6Inv (hostOf c e4 e6 st'.groups4 st'.groups6) st'.q.reasm)
    (hkept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
    (hnow_le : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ s'.host.now.val)
    (hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (hsync : (st'.q.aged = s'.host.now.val ∧ s'.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = t) :
    ∃ es' st'',
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es') (h ++ xs) st'' ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es' ∧
      Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es' t t ∧
      st''.groups4 = st'.groups4 ∧ st''.groups6 = st'.groups6 := by
  have hMtu : c.mtu = c₀.mtu := by rw [hcfgBase]
  have hrunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hruns'
  rcases hsync with ⟨haged, hnow_eq⟩ | hnow_t
  · exact ⟨es, st', {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6
      runs := hruns', inv := hinv', v6_entries := hinv6', kept := hkept'
      now_eq := hnow_eq, aged := haged },
      hAt, ipNativeEvolved_onTime_of_runs hrun0 hsound0 hrunInit' hinv'.heldNone
        (fun f hf => by rw [← hMtu]; exact hinv'.owedWire f hf) hAt, rfl, rfl⟩
  · obtain ⟨k4, k6, qa, hStep, hInvQa, hShape⟩ := hinv'.age_step s'.host.now.val hinv'.agedLe (le_refl _)
    have hhc : st'.hostConfig c₀ = hostOf c e4 e6 st'.groups4 st'.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [haddrs4]; exact hostsOfConfig_now hcfgBase hinv'.six
    let evA : IpEvolvedEv := .normal (.age s'.host.now.val k4 k6)
    have hrunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
        (l ++ (es ++ [evA])) { st' with q := qa } := by
      rw [← List.append_assoc]
      exact .snoc hruns' ⟨qa, (Whole.hostStep_iff (by intro hr; cases hr)).2 (by
        change Whole.Step (st'.hostConfig c₀) ipChoices st'.q (.age s'.host.now.val k4 k6) qa
        rw [hhc]; exact hStep), rfl⟩
    have hrunInitA : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (es ++ [evA])) { st' with q := qa } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrunsA
    have hAtA : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [evA]) := by
      intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hAt x hx tx htx
      · change some s'.host.now.val = some tx at htx; injection htx with htx; omega
    have hkeptA : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ (es ++ [evA])) (h ++ xs) := by
      rw [← List.append_assoc] at hrunInitA ⊢
      exact ⟨⟨_, hrunInitA⟩,
        by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedBelow, evA, Whole.whole] using hkept'.below,
        by simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedAbove, evA, Whole.whole] using hkept'.above,
        by simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedUp, evA, Whole.whole] using hkept'.up,
        by simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append, ipEvolvedDown, evA, Whole.whole] using hkept'.down⟩
    have hnowA : s'.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [evA])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some _ _ s'.host.now.val rfl]; omega
    exact ⟨es ++ [evA], { st' with q := qa }, {
      cfgBase := hcfgBase, addrs4Eq := haddrs4, routes4Eq := hroutes4, routes6Eq := hroutes6
      runs := hrunsA, inv := hInvQa, v6_entries := by rw [hShape]; exact hinv6'
      kept := hkeptA, now_eq := hnowA, aged := by rw [hShape] },
      hAtA, ipNativeEvolved_onTime_of_runs hrun0 hsound0 hrunInitA hInvQa.heldNone
        (fun f hf => by rw [← hMtu]; exact hInvQa.owedWire f hf) hAtA, rfl, rfl⟩

/-- Control-only witness on `ipNativeEvolvedRfc`: since `IpNativeEvolvedRuns`
is deterministic, `Whole.controlOnly (hostOf c e4 e6 g4 g6) [] b` at the
current state lifts directly to `(ipNativeEvolvedRfc ...).controlOnly l b`. -/
theorem controlOnly_of_nativeEvolvedAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {b : Whole.Below} (hCtrl : Whole.controlOnly (hostOf c e4 e6 st.groups4 st.groups6) [] b) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).controlOnly l b := by
  intro st' hRun'
  rw [ipNativeEvolvedRuns_hostConfig_det hRun' atSt.runsInit, atSt.hostConfig_eq]; exact hCtrl

/-- Preserve `LeftOwed` backward across a monotone `Host.set_now`. -/
theorem native_leftOwed_of_set_now
    {h0 h1 : IpHostLowV6 R MB} {now1 : U64}
    (hset : Host.set_now (ipMem R MB) h0 now1 = ok h1)
    (hle : h0.now.val ≤ now1.val) (hlt : now1.val < U64.max)
    (hlo : LeftOwed (ipMem R MB) h1 now1) :
    LeftOwed (ipMem R MB) h0 now1 := by
  have hct : callNow now1 = now1 := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
  unfold Host.set_now at hset; rw [call_time_eq, bind_ok, hct] at hset
  have hfields : h1.pmtu6 = h0.pmtu6 ∧ h1.path_mtu_entries = h0.path_mtu_entries ∧ h1.has_pmtu6 = h0.has_pmtu6 ∧
      h1.icmp = h0.icmp ∧ h1.payload_max = h0.payload_max ∧ h1.config = h0.config ∧ h1.now = now1 := by
    split_ifs at hset <;> (simp only [bind_ok] at hset; have := Result.ok_injective hset; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨e, act, o, ic, h1e, h2e, h3e, h4e⟩ := hlo
  have hmax_eq : core.cmp.impls.OrdU64.max now1 h1.now = core.cmp.impls.OrdU64.max now1 h0.now := by
    apply UScalar.eq_of_val_eq; rw [hfields.2.2.2.2.2.2]; unfold core.cmp.impls.OrdU64.max
    split_ifs with hlt1 hlt2 <;> scalar_tac
  refine ⟨e, act, o, ic, by rw [← hfields.1]; exact h1e, ?_, ?_, h4e⟩
  · have : IpLayerPmtu.owedCount h1 = IpLayerPmtu.owedCount h0 := by
      unfold IpLayerPmtu.owedCount; rw [hfields.2.1, hfields.2.2.1]
    rw [← this]; exact h2e
  · rw [← hfields.2.2.2.1, ← hfields.2.2.2.2.1, ← hfields.2.2.2.2.2.1, ← hmax_eq]; exact h3e

/-- `Answer6` for `.toUpperLayer pr x` with empty owed frames and unchanged
paths is independent of `c.mtu` under `ipChoices`. -/
theorem answer6_toUpperLayer_of_with_mtu
    (c : Config) (m : Usize) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (now : Nat) (st : HostPaths)
    (sent6 : List (List UInt8 × List UInt8))
    (sent6Frag : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes))
    (p : Bytes) (pos pr : Nat) (x : Icmp6Message) (frag : Bool)
    (h : Answer6 (q.cfg6 (hostOf { c with mtu := m } e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag
      p pos (.toUpperLayer pr x) [] sent6Frag st frag q.pmtu6Slots) :
    Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag
      p pos (.toUpperLayer pr x) [] sent6Frag st frag q.pmtu6Slots := by
  refine ⟨fun hno => ?_, h.2⟩
  obtain ⟨x', refused, hmean, href, hact, hrest⟩ := h.1 hno
  refine ⟨x', refused, hmean, href, ?_, ?_⟩
  · have hpc : protocolConfig6 (q.cfg6 (hostOf c e4 e6 g4 g6)) =
        protocolConfig6 (q.cfg6 (hostOf { c with mtu := m } e4 e6 g4 g6)) := rfl
    have hna : nodeAddresses (q.cfg6 (hostOf c e4 e6 g4 g6)) =
        nodeAddresses (q.cfg6 (hostOf { c with mtu := m } e4 e6 g4 g6)) := rfl
    rw [hpc, hna]; exact hact
  · cases x <;> simp [ipChoices, RfcFormIpReading.ipHostChoices]

private theorem options_congr {cfg1 cfg2 : HostConfig}
    (hko : cfg1.knownOption6 = cfg2.knownOption6)
    (p : Bytes) (mc hbh : Bool) :
    ∀ fuel pos fin, options cfg1 p mc hbh fuel pos fin = options cfg2 p mc hbh fuel pos fin
  | 0, _, _ => rfl
  | fuel + 1, pos, fin => by
    unfold options
    have ih := fun a => options_congr hko p mc hbh fuel a fin
    simp only [hko, ih]

private theorem walk_congr {cfg1 cfg2 : HostConfig}
    (hko : cfg1.knownOption6 = cfg2.knownOption6)
    (hu6 : cfg1.upper6 = cfg2.upper6)
    (p : Bytes) (lim : Nat) (mc : Bool) :
    ∀ fuel nh pos field first,
      walk cfg1 p lim mc fuel nh pos field first = walk cfg2 p lim mc fuel nh pos field first
  | 0, _, _, _, _ => rfl
  | fuel + 1, nh, pos, field, first => by
    unfold walk
    have ih := fun a b c d => walk_congr hko hu6 p lim mc fuel a b c d
    simp only [hu6, options_congr hko, ih]

/-- `Accepted6` is independent of `c.mtu`. -/
theorem accepted6_with_mtu_iff
    (c : Config) (m : Usize) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (pr pos : Nat) :
    Accepted6 (hostOf { c with mtu := m } e4 e6 g4 g6) p pr pos ↔
      Accepted6 (hostOf c e4 e6 g4 g6) p pr pos := by
  unfold Accepted6 walkFrom
  rw [hostOf_with_mtu_addressed6,
    walk_congr (cfg1 := hostOf { c with mtu := m } e4 e6 g4 g6) (cfg2 := hostOf c e4 e6 g4 g6) rfl rfl]

/-- `Recv6` is independent of `c.mtu`. -/
theorem recv6_with_mtu_iff
    (c : Config) (m : Usize) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (lg : Bool) (out : FictionetSpec.Ip.Host.Upward) :
    Recv6 (hostOf { c with mtu := m } e4 e6 g4 g6) p lg out ↔
      Recv6 (hostOf c e4 e6 g4 g6) p lg out := by
  cases out with
  | none =>
    unfold Recv6
    constructor <;> intro h ⟨pr, pos, ha, h58, h50, h51, hu⟩
    · exact h ⟨pr, pos, (accepted6_with_mtu_iff c m e4 e6 g4 g6 p pr pos).mpr ha, h58, h50, h51, hu⟩
    · exact h ⟨pr, pos, (accepted6_with_mtu_iff c m e4 e6 g4 g6 p pr pos).mp ha, h58, h50, h51, hu⟩
  | error _ _ => rfl
  | transport pr d =>
    unfold Recv6 SpecDest InterfaceAddresses received6 mayReport6
    constructor <;> rintro ⟨pos, ha, h58, h50, h51, hu, spec, ifaces, hsp, hif, hd⟩
    · exact ⟨pos, (accepted6_with_mtu_iff c m e4 e6 g4 g6 p pr pos).mp ha, h58, h50, h51, hu, spec, ifaces, hsp, hif, hd⟩
    · exact ⟨pos, (accepted6_with_mtu_iff c m e4 e6 g4 g6 p pr pos).mpr ha, h58, h50, h51, hu, spec, ifaces, hsp, hif, hd⟩

/-- `RecvIcmp6` is independent of `c.mtu`. -/
theorem recvIcmp6_with_mtu_iff
    (c : Config) (m : Usize) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (out : FictionetSpec.Ip.Host.Upward) (frag : Bool) :
    RecvIcmp6 (hostOf { c with mtu := m } e4 e6 g4 g6) p out frag ↔
      RecvIcmp6 (hostOf c e4 e6 g4 g6) p out frag := by
  cases out with
  | transport _ _ => rfl
  | error pr e =>
    unfold RecvIcmp6 SpecDest
    constructor <;> rintro ⟨pos, ha, hrest⟩
    · exact ⟨pos, (accepted6_with_mtu_iff c m e4 e6 g4 g6 p 58 pos).mp ha, hrest⟩
    · exact ⟨pos, (accepted6_with_mtu_iff c m e4 e6 g4 g6 p 58 pos).mpr ha, hrest⟩
  | none =>
    unfold RecvIcmp6
    constructor <;> intro h ⟨pos, q, pr, up, ha, hrest⟩
    · exact h ⟨pos, q, pr, up, (accepted6_with_mtu_iff c m e4 e6 g4 g6 p 58 pos).mpr ha, hrest⟩
    · exact h ⟨pos, q, pr, up, (accepted6_with_mtu_iff c m e4 e6 g4 g6 p 58 pos).mp ha, hrest⟩

end NativeArrivalLowMtuV6Core

#print axioms addressed6_multicast_of_lt_1280
#print axioms v6_for_us6_of_lt_1280
#print axioms v6_parameter_eq_host_of_v6_len_zero
#print axioms v6_parameter_step_of_e6_nil
#print axioms v6_timed_out_eq_host_of_v6_len_zero
#print axioms IpNativeEvolvedInv.with_reasm_eq
#print axioms runs_normal_of_whole_native
#print axioms ipNativeEvolved_runs_append
#print axioms ipNativeEvolved_close_le
#print axioms controlOnly_of_nativeEvolvedAt
#print axioms native_leftOwed_of_set_now
#print axioms answer6_toUpperLayer_of_with_mtu

end StackGlue.Poll
