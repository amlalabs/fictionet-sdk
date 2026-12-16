import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse

/-! Low-MTU (`68..575`) exact native packet drops, explicit framing of the
remaining low-MTU packet-body arrival seams, and unified `68..65535` arrival
and `IpNativeAdmittedOperations` assembly:
- `ipNativeEvolvedAt_arrive_v4_malformed`,
  `ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576`, and
  `ipNativeEvolvedAt_arrive_v6_unaddressed_of_lt_576` prove exact native packet
  drops, histories, and timing across `68..575`;
- `IpNativeLowMtuPacketObligation` frames only the two remaining low-MTU
  packet-body seams (addressed IPv4 / `acquiring4` and multicast-accepted IPv6);
- `ipNativeEvolvedRel_arrive_full_range` and
  `ipNativeAdmittedOperations_full_range_empty_routes` unify high-MTU
  (`576..65535`), full-range link notices, and low-MTU (`68..575`) paths across
  the full `68..65535` native device MTU range. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtu

variable {R MB : Usize}

private theorem low_arr_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Section 1: Exact native packet drops across low-MTU `68..575` -/

/-- Malformed IPv4 packet (`taken_ingress p = ok none`) across the entire native
`68..65535` range and arbitrary live routes: returns `ok (.Done, s)` with a
single untimed `.recv4 ... .none` step. -/
theorem ipNativeEvolvedAt_arrive_v4_malformed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hNone : v4.taken_ingress p = ok none) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  have hotEq : ot = none := Result.ok_injective (hot.symm.trans hNone)
  subst hotEq
  have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.recv4 (wire p.val) (castOf link) .none) st.q := by
    by_cases allowed : SourceRouteAllowed4 ipChoices (wire p.val)
    · exact ⟨Or.inl ⟨allowed,
        ⟨fun hc => htaken ⟨hc.left.left, hc.left.right.right.right, allowed⟩,
         fun hc => htaken ⟨hc.left.left, hc.left.right.left, allowed⟩⟩,
        fun hc => htaken ⟨hc.right.left, hc.right.right.right.right, allowed⟩,
        fun hf => absurd ⟨hf.left, hf.right.left, allowed⟩ htaken⟩, rfl⟩
    · exact ⟨Or.inr ⟨allowed, rfl⟩, rfl⟩
  let ev : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) .none)
  have hRuns' := atSt.snoc_normal hstep (by intro hr; cases hr)
  have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) :=
    kept_native_evolved_append hRunInit' atSt.kept
      (by simp [ipEvolvedBelow, ev, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [ipEvolvedAbove, ev, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ipEvolvedUp, ev, ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ipEvolvedDown, ev, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht' => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht'
  have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]; dsimp only; unfold v4.arrive; rw [hNone, bind_ok]
  exact ⟨.Done, s, harr, trivial, Or.inl ⟨[ev], fun _ => ⟨c, e4, e6, r4, r6, st, { atSt with
    runs := hRuns', kept := hKept'
    now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩,
    hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit'
      atSt.inv.heldNone (fun f hf => by rw [← hMtu]; exact atSt.inv.owedWire f hf) hAt,
    ⟨(fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩⟩

/-- Unaddressed IPv4 packet (`¬ Addressed4`) when `s.host.acquiring4 = .No`
across low-MTU `68..575` states and arbitrary live routes: uses
`NativeConfigOk.liftConfigOk_576` without modifying `ConfigOk`. -/
theorem ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (hNoAcq : s.host.acquiring4 = .No)
    (hUnaddr : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link)) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none => exact ipNativeEvolvedAt_arrive_v4_malformed now p link atSt hot
  | some hdr =>
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have hCfg576 := atSt.inv.cfgOk.liftConfigOk_576 (by rw [hMtu]; exact hlt)
    obtain ⟨s4, hs4, hs4le, hs4eq⟩ := atSt.inv.addr4
    obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, _, _, hsrc, hdst⟩ := htaken.left
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec (ipMem R MB) { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 hCfg576 s.host s4 hs4 hs4le hs4eq
        atSt.inv.groups4Len atSt.inv.groups4Take (by rw [atSt.inv.cfgEq]; exact atSt.inv.anyIpOff)
        (by rw [atSt.inv.cfgEq]) hdr.source hdr.destination link)
    have haddr_iff := addressed4_iff_spec { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 hCfg576
      (wire p.val) hwf.1 hdr.source hdr.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    have hac_not : ac = .Not := by
      by_contra hne
      exact hUnaddr ((hostOf_with_mtu_addressed4 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)).mp
        (haddr_iff.1.mp hne))
    obtain ⟨a, out, hun⟩ := unaddressed4_arrive_spec (ipMem R MB) s hdr st.q c e4 e6 st.groups4 st.groups6
      s4 hs4 hs4le hs4eq (by rw [atSt.inv.cfgEq]) atSt.inv.acquiring4 (callNow now) link p hot (hac_not ▸ hac) hUnaddr
    have hacqF : st.q.acquiring4 = false := by rw [atSt.inv.acquiring4, hNoAcq]
    have hDoneOut : a = .Done ∧ out = .none := by
      rcases hun.outcome with ⟨rfl, rfl⟩ | ⟨up, rfl, hread, _⟩
      · exact ⟨rfl, rfl⟩
      · exfalso
        have hst := hun.step
        cases out with
        | none =>
          cases up with | Upward rec => cases rec <;> exact False.elim hread | _ => exact False.elim hread
        | transport pr d =>
          rcases hst.1 with ⟨_, hcond⟩ | ⟨_, hne⟩
          · rcases hcond with hrec | ⟨⟨hacc, _⟩, _⟩
            · exact hUnaddr hrec.1.2.2.1
            · obtain ⟨_, _, d0, _, htak⟩ := hacc
              rw [hacqF] at htak
              simp [Ipv4AcquiringTakes] at htak
          · cases hne
        | error pr er =>
          rcases hst.1 with ⟨_, hcond, _, _⟩ | ⟨_, hne⟩
          · simp [Recv4WithAcquiring] at hcond
          · cases hne
    have haDone : a = .Done := hDoneOut.1
    have houtNone : out = .none := hDoneOut.2
    have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.recv4 (wire p.val) (castOf link) .none) st.q :=
      houtNone ▸ hun.step
    have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s) := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]; dsimp only; rw [← haDone]; exact hun.run
    let ev : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) .none)
    have hRuns' := atSt.snoc_normal hstep (by intro hr; cases hr)
    have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
    have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev])
        (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) :=
      kept_native_evolved_append hRunInit' atSt.kept
        (by simp [ipEvolvedBelow, ev, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
        (by simp [ipEvolvedAbove, ev, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedUp, ev, ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedDown, ev, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
    have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht' => by
      simp only [List.mem_singleton] at hx; subst hx; cases ht'
    exact ⟨.Done, s, harr, trivial, Or.inl ⟨[ev], fun _ => ⟨c, e4, e6, r4, r6, st, { atSt with
      runs := hRuns', kept := hKept'
      now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩,
      hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit'
        atSt.inv.heldNone (fun f hf => by rw [← hMtu]; exact atSt.inv.owedWire f hf) hAt,
      ⟨(fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩⟩

private theorem for_us6_of_v6_len_zero_spec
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

/-- Unaddressed IPv6 packet (`¬ Addressed6`) across low-MTU `68..575` states
(covering every unicast IPv6 packet and every bad-source or truncated packet,
since `e6 = []`), preserving exact native `Host.set_now` clock semantics when
`r6 ≠ []` under `s.host.now.val ≤ (callNow now).val`. -/
theorem ipNativeEvolvedAt_arrive_v6_unaddressed_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (hUnaddr : ¬ Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let mem := ipMem R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hltC : c.mtu.val < 576 := by rw [hMtu]; exact hlt
  have hCfg576 := atSt.inv.cfgOk.liftConfigOk_576 hltC
  have hpre : ∃ (s1 : StackDriven.IpState R MB) (q1 : Whole.State) (pre : List IpEvolvedEv),
      (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host) = ok s1.host ∧
      s1 = { s with host := s1.host } ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 ∧
      q1.reasm = st.q.reasm ∧ q1.six = st.q.six ∧
      (pre = [] ∧ s1 = s ∧ q1 = st.q ∨
       ∃ k4 k6, pre = [.normal (.age (callNow now).val k4 k6)] ∧
         s1.host.now = callNow now ∧ q1.aged = (callNow now).val ∧
         s.host.now.val ≤ (callNow now).val ∧
         Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.age (callNow now).val k4 k6) q1) := by
    by_cases hr6z : s.host.routes6_len = 0#usize
    · refine ⟨s, st.q, [], by simp [hr6z], rfl, atSt.inv, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · have hr6ne : r6 ≠ [] := by
        intro hnil
        have hlen : (liveRoutes6 s).length = s.host.routes6_len.val := by
          unfold liveRoutes6; rw [List.length_take]; have : s.host.routes6.val.length = 8 := by simp
          have := atSt.inv.routes6Len; omega
        rw [atSt.inv.routes6Take, hnil] at hlen
        exact hr6z (UScalar.eq_of_val_eq (by simpa using hlen.symm))
      have hle : s.host.now.val ≤ (callNow now).val := hMono.resolve_left hr6ne
      have hcn_id : callNow (callNow now) = callNow now :=
        UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
      obtain ⟨h0, hset, h0Now, _, _, hinv0⟩ := atSt.inv.with_set_now (callNow now) (by rw [hcn_id]; exact hle)
      have h0Now' : h0.now = callNow now := h0Now.trans hcn_id
      obtain ⟨k4, k6, q1, hStepA, hInvA, hShapeA⟩ :=
        hinv0.age_step (callNow now).val (by rw [atSt.aged]; exact hle) (by rw [h0Now'])
      have hb : (s.host.routes6_len != 0#usize) = true := by simpa using hr6z
      refine ⟨{ s with host := h0 }, q1, [.normal (.age (callNow now).val k4 k6)],
        by simp only [hb, ↓reduceIte]; exact hset, rfl, hInvA, by rw [hShapeA], by rw [hShapeA],
        Or.inr ⟨k4, k6, rfl, h0Now', by rw [hShapeA], hle, hStepA⟩⟩
  obtain ⟨s1, q1, pre, hsetOk, hs1Eq, hinv1, hq1Reasm, _, hpreCase⟩ := hpre
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  have hv6Done : v6.arrive mem s1 (callNow now) lc p = ok (.Done, s1) := by
    unfold v6.arrive
    obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
    refine low_arr_bind hdec_ok ?_
    cases dec with
    | Err refusal =>
      obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
      have hends : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
        unfold v6.ends; exact low_arr_bind hfix_ok (by cases ofix <;> rfl)
      refine low_arr_bind hends ?_
      cases ofix with
      | none => rfl
      | some f =>
        dsimp only
        obtain ⟨hsok, hsok_ok, hsok_iff⟩ := ok_of_spec (source_ok_spec f.source)
        refine low_arr_bind hsok_ok ?_
        by_cases hst : hsok = true
        · simp only [hst, ↓reduceIte]
          obtain ⟨fus, hfus_ok, hfus_val⟩ := ok_of_spec (for_us6_of_v6_len_zero_spec hinv1 (by omega) f.destination)
          refine low_arr_bind hfus_ok ?_
          have hfusF : fus = false := by
            by_contra ht
            have hft : fus = true := by cases fus <;> simp at ht ⊢
            rw [hft] at hfus_val
            have h40 : 40 ≤ (wire p.val).length := hfix_spec.1
            have ha576 : Addressed6 (hostOf { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6) (wire p.val) := by
              rw [addressed6_iff { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 hCfg576 (wire p.val)]
              have hsw : source6 (wire p.val) = natBytes 16 f.source.val := by
                rw [source6_eq _ h40]; exact congrArg (natBytes 16) hfix_spec.2.2.2.2.2.1.symm
              have hdw : destination6 (wire p.val) = natBytes 16 f.destination.val := by
                rw [destination6_eq _ h40]; exact congrArg (natBytes 16) hfix_spec.2.2.2.2.2.2.symm
              rw [hsw, hdw]; exact ⟨hsok_iff.mp hst, hfus_val.symm⟩
            exact hUnaddr ((hostOf_with_mtu_addressed6 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val)).mp ha576)
          simp only [hfusF, Bool.false_eq_true, ↓reduceIte]
        · simp only [hst]; rfl
    | Ok hdr =>
      obtain ⟨m, hmean, _, _, hsrc_eq, hdst_eq⟩ := hdec_spec
      refine low_arr_bind (a := some (hdr.source, hdr.destination)) rfl ?_
      dsimp only
      obtain ⟨hsok, hsok_ok, hsok_iff⟩ := ok_of_spec (source_ok_spec hdr.source)
      refine low_arr_bind hsok_ok ?_
      by_cases hst : hsok = true
      · simp only [hst, ↓reduceIte]
        obtain ⟨fus, hfus_ok, hfus_val⟩ := ok_of_spec (for_us6_of_v6_len_zero_spec hinv1 (by omega) hdr.destination)
        refine low_arr_bind hfus_ok ?_
        have hfusF : fus = false := by
          by_contra ht
          have hft : fus = true := by cases fus <;> simp at ht ⊢
          rw [hft] at hfus_val
          have h40 : 40 ≤ (wire p.val).length := by
            unfold ipv6Meaning at hmean; by_contra hc
            have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
                (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                  40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
                v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := fun h => hc h.1
            rw [ite_eq_right hneg] at hmean; cases hmean
          have ha576 : Addressed6 (hostOf { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6) (wire p.val) := by
            rw [addressed6_iff { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 hCfg576 (wire p.val)]
            have hsw : source6 (wire p.val) = natBytes 16 hdr.source.val := by
              rw [source6_eq _ h40]; exact congrArg (natBytes 16) hsrc_eq.symm
            have hdw : destination6 (wire p.val) = natBytes 16 hdr.destination.val := by
              rw [destination6_eq _ h40]; exact congrArg (natBytes 16) hdst_eq.symm
            rw [hsw, hdw]; exact ⟨hsok_iff.mp hst, hfus_val.symm⟩
          exact hUnaddr ((hostOf_with_mtu_addressed6 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val)).mp ha576)
        simp only [hfusF, Bool.false_eq_true, ↓reduceIte]
      · simp only [hst]; rfl
  have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Done, s1) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let h0 ← (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host)
               let c0 ← cast6 mc
               v6.arrive mem { s with host := h0 } (callNow now) c0 p) = _
    rw [hsetOk, bind_tc_ok, hcast6, bind_tc_ok, ← hs1Eq]; exact hv6Done
  have hstep6 : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 (.recv6 (wire p.val) mc .none) q1 :=
    ⟨Or.inl ⟨fun ⟨_, _, ha, _⟩ => hUnaddr ha.2.1, fun ⟨_, ha⟩ => hUnaddr ha.2.1⟩, rfl⟩
  let ev6 : IpEvolvedEv := .normal (.recv6 (wire p.val) mc .none)
  have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six
  have hRuns1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ (pre ++ [ev6])) { st with q := q1 } := by
    rcases hpreCase with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, _, hStepA⟩
    · simpa [ev6] using atSt.snoc_normal hstep6 (by intro hr; cases hr)
    · rw [show l ++ ([.normal (.age (callNow now).val k4 k6)] ++ [ev6]) =
          (l ++ [.normal (.age (callNow now).val k4 k6)]) ++ [ev6] by simp]
      exact .snoc (atSt.snoc_normal hStepA (by intro hr; cases hr))
        ⟨q1, (Whole.hostStep_iff (by intro hr; cases hr)).2 (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q1
          rw [hHost1]; exact hstep6), rfl⟩
  have hRunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [ev6])) { st with q := q1 } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns1
  have hKept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev6]))
      (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) := by
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;>
      exact kept_native_evolved_append hRunInit1 atSt.kept
        (by simp [ipEvolvedBelow, ev6, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
        (by simp [ipEvolvedAbove, ev6, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedUp, ev6, ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedDown, ev6, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  have hAt1 : r.At (r.clock l now) (pre ++ [ev6]) := by
    intro x hx tx htx
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, hle, _⟩
    · simp only [List.nil_append, List.mem_singleton] at hx; subst hx; cases htx
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change some (callNow now).val = some tx at htx; injection htx with htx
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
        rw [hclk, ← callNow_val]; omega
      · cases htx
  have hNowAged : s1.host.now.val = r.latest (l ++ (pre ++ [ev6])) ∧ q1.aged = s1.host.now.val := by
    rcases hpreCase with ⟨rfl, rfl, rfl⟩ | ⟨k4, k6, rfl, hs1n, hq1ag, hle, _⟩
    · exact ⟨by rw [List.nil_append, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero], atSt.aged⟩
    · refine ⟨?_, by rw [hq1ag, hs1n]⟩
      rw [show l ++ ([.normal (.age (callNow now).val k4 k6)] ++ [ev6]) =
        (l ++ [.normal (.age (callNow now).val k4 k6)]) ++ [ev6] by simp,
        IpLayerTop.latest_append, IpLayerTop.latest_append,
        latest_singleton_some _ _ (callNow now).val rfl, latest_singleton_none _ _ rfl,
        Nat.max_zero, ← atSt.now_eq, hs1n]
      omega
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨pre ++ [ev6], fun _ => ⟨c, e4, e6, r4, r6, { st with q := q1 }, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := hRuns1, inv := hinv1, v6_entries := by rw [hq1Reasm]; exact atSt.v6_entries
    kept := hKept1, now_eq := hNowAged.1, aged := hNowAged.2 }⟩,
    hAt1, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit1
      hinv1.heldNone (fun f hf => by rw [← hMtu]; exact hinv1.owedWire f hf) hAt1,
    ⟨(fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩⟩

/-! ## Section 2: Explicit low-MTU seam framing and unified `68..65535` arrival -/

/-- Exact remaining low-MTU (`68 ≤ c₀.mtu.val < 576`) packet-body arrival
obligations on `IpNativeEvolvedAt`. All four link notices (`Failure`,
`Unreachable`, `Parameters`, `Address`), all high-MTU (`576..65535`) arrivals,
low-MTU IPv6 refusals, malformed/unaddressed IPv4 drops, and unaddressed/unicast
IPv6 drops are already proved directly; only these two low-MTU packet-body seams
remain:
1. `v4Addressed`: addressed IPv4 packet delivery/echo/redirect/fragmentation/
   reassembly/held/refusal (or `acquiring4` unaddressed IPv4 delivery) when
   `c₀.mtu.val < 576` (noting `556 ≤ data_max` already holds on
   `IpNativeEvolvedInv`, `v4.echo` truncates to `c.mtu - 28`, and sub-96
   oversize-quote `v4.report` drops match `HandBack4 ... []`);
2. `v6MulticastAccepted`: multicast-addressed IPv6 packet delivery/fragmentation/
   reassembly/held when `c₀.mtu.val < 576` (necessarily multicast since `e6 = []`,
   and `v6.report`/`v6.refused` are already proved silent). -/
structure IpNativeLowMtuPacketObligation (R MB : Usize)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) : Prop where
  v4Addressed : ∀ {c e4 e6 r4 r6 s l h st} (now : U64) (p : Slice U8)
      (link : fictionet_interface_packets.LinkCast),
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    c₀.mtu.val < 576 →
    IpEvolvedArriveReady c e4 r4 r6 s st now →
    (Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) ∨ s.host.acquiring4 ≠ .No) →
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link))
  v6MulticastAccepted : ∀ {c e4 e6 r4 r6 s l h st} (now : U64) (p : Slice U8) (mc : Bool),
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    c₀.mtu.val < 576 →
    IpEvolvedArriveReady c e4 r4 r6 s st now →
    Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) →
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc))

/-- Unified full-range (`68..65535`) native IP arrival theorem over every
`fictionet_interface_packets.ToIp (Slice U8)` on `IpNativeEvolvedAt`:
- `576..65535`: discharged directly by `ipNativeEvolvedRel_arrive_of_ge_576`
  (preserving `IpEvolvedArriveReady`, zero low-MTU obligation invoked);
- `68..575`: all four link notices (`Failure`, `Unreachable`, `Parameters`,
  `Address`), malformed/unaddressed IPv4 drops, and unaddressed/unicast IPv6
  drops are proved directly; only addressed IPv4 and multicast-accepted IPv6
  are routed to `IpNativeLowMtuPacketObligation`. -/
theorem ipNativeEvolvedRel_arrive_full_range
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (hFit : (match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True))
    (lowOb : c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  by_cases h576 : 576 ≤ c₀.mtu.val
  · exact ipNativeEvolvedRel_arrive_of_ge_576 now b atSt h576 ready hFit
  · have hlt : c₀.mtu.val < 576 := by omega
    cases b with
    | Packet pkt =>
      cases pkt with
      | Failure f => exact ipNativeEvolvedRel_notice_failure now f ⟨c, e4, e6, r4, r6, st, atSt⟩
      | Ipv4 p link =>
        by_cases hcase : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) ∨ s.host.acquiring4 ≠ .No
        · exact (lowOb hlt).v4Addressed now p link atSt hlt ready hcase
        · have h1 : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) := fun ha => hcase (Or.inl ha)
          have h2 : s.host.acquiring4 = .No := Classical.byContradiction fun hne => hcase (Or.inr hne)
          exact ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576 now p link atSt hlt h2 h1
      | Ipv6 p mc =>
        by_cases haddr : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)
        · exact (lowOb hlt).v6MulticastAccepted now p mc atSt hlt ready haddr
        · have hMono6 : r6 = [] ∨ s.host.now.val ≤ (callNow now).val := by
            rcases ready.monoRoutes with ⟨_, h6⟩ | hle
            · exact Or.inl h6
            · exact Or.inr hle
          exact ipNativeEvolvedAt_arrive_v6_unaddressed_of_lt_576 now p mc atSt hlt hMono6 haddr
    | Unreachable u_ => exact ipNativeEvolvedRel_notice_unreachable now u_ ⟨c, e4, e6, r4, r6, st, atSt⟩
    | Parameters p_ => exact ipNativeEvolvedRel_notice_parameters now p_ (fun _ => hFit) ⟨c, e4, e6, r4, r6, st, atSt⟩
    | Address r_ => exact ipNativeEvolvedRel_notice_address now r_ hFit ⟨c, e4, e6, r4, r6, st, atSt⟩

/-- Unified full-range (`68..65535`) empty-route assembly of
`IpNativeAdmittedOperations`: discharges `576..65535` with zero low-MTU
obligations, and for `68..575` delegates only `IpNativeLowMtuPacketObligation`
while wiring native `header` and `prepare` across the entire `68..65535` range. -/
theorem ipNativeAdmittedOperations_full_range_empty_routes
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (hEmpty : ∀ {s l h}, IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      liveRoutes4 s = [] ∧ liveRoutes6 s = [] ∧ SixFitBounds s)
    (lowOb : c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeAdmittedOperations R MB c₀ e4₀ g4 g6 six₀ ctor where
  arrive := fun {s l h} now b rel _ => by
    obtain ⟨h4, h6, hFitAll⟩ := hEmpty rel
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hr4 : r4 = [] := atSt.inv.routes4Take.symm.trans h4
    have hr6 : r6 = [] := atSt.inv.routes6Take.symm.trans h6
    subst hr4; subst hr6
    have hFit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
      cases b with
      | Parameters _ | Address _ => exact hFitAll
      | Packet _ | Unreachable _ => trivial
    exact ipNativeEvolvedRel_arrive_full_range now b atSt IpEvolvedArriveReady.of_empty_routes hFit lowOb
  header := fun rq rel => by
    obtain ⟨h4, h6, _⟩ := hEmpty rel
    exact ipNativeEvolvedRel_header_of_empty_routes rq rel h4 h6
  prepare := fun {s l h} now rel hClk => by
    obtain ⟨h4, _, _⟩ := hEmpty rel
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hr4Len : s.host.routes4_len = 0#usize := (liveRoutes4_eq_nil_iff_len_zero atSt.inv).1 h4
    exact ipNativeEvolvedRel_prepare_spec_of_routes4_empty now ⟨c, e4, e6, r4, r6, st, atSt⟩ hClk hr4Len

end NativeArrivalLowMtu

#print axioms ipNativeEvolvedAt_arrive_v4_malformed
#print axioms ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576
#print axioms ipNativeEvolvedAt_arrive_v6_unaddressed_of_lt_576
#print axioms ipNativeEvolvedRel_arrive_full_range
#print axioms ipNativeAdmittedOperations_full_range_empty_routes

end StackGlue.Poll
