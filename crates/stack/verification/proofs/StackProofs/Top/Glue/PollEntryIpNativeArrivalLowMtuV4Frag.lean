import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import IpLayer.Top.Form.Stays
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragGather
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeld
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedArriveV4

/-! Top-level low-MTU (`68..575`) native IPv4 fragmented-packet arrival refinement
directly on `IpNativeEvolvedAt` against `ipNativeEvolvedRfc` and
`RfcFormIpReading.ipReading`:
- `ipNativeEvolvedAt_arrive_v4_fragment_of_lt_576` discharges every addressed
  fragmented IPv4 packet (`Addressed4 ... ∧ ¬ Whole4 (wire p.val)`) across
  `68..575` under only `IpEvolvedArriveReady` (with no extra clock premise),
  preserving exact parse, fragment, gather, expiry, reassembled-delivery,
  `HeldThen`, and refusal behavior;
- `ipNativeEvolvedAt_arrive_v4_addressed_of_lt_576_of_whole` combines fragmented
  arrival with any whole-datagram delivery theorem to assemble the full low-MTU
  addressed IPv4 clause. -/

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

section NativeLowMtuV4FragTop

variable {R MB : Usize}

private theorem frag_arr_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

private theorem runs_init_native_frag
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st) :
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_any_start h

private theorem native_latest_le_of_at
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l es : List IpEvolvedEv} {t : Nat}
    (hl : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l ≤ t)
    (hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ t := by
  rw [IpLayerTop.latest_append]
  refine Nat.max_le.mpr ⟨hl, ?_⟩
  induction es with
  | nil => simp [Machines.Rfc.latest]
  | cons x xs ih =>
    simp only [Machines.Rfc.latest]
    have hx : ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time x).getD 0 ≤ t := by
      cases htx : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time x with
      | none => simp
      | some tx =>
        have heq := hAt x List.mem_cons_self tx htx
        simp [heq]
    have hxs : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest xs ≤ t :=
      ih (fun y hy => hAt y (List.mem_cons_of_mem _ hy))
    omega

/-- Exact low-MTU (`68..575`) native IPv4 fragmented-packet arrival refinement
directly on `IpNativeEvolvedAt` against `ipNativeEvolvedRfc` and
`RfcFormIpReading.ipReading`, requiring only `IpEvolvedArriveReady` (with no
extra clock premise). -/
theorem ipNativeEvolvedAt_arrive_v4_fragment_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (fragmented : ¬ Whole4 (wire p.val)) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none => exact ipNativeEvolvedAt_arrive_v4_malformed now p link atSt hot
  | some hdr =>
    obtain ⟨sE, qE, preE, hsetOk, hsEEq, atE, hAtE, hclkE, hroutesE, hredirE, hredir4E⟩ :=
      ipNativeEvolvedAt_v4_enter_at now atSt
    set r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    set m := ipTakes R MB
    set t := r.clock l now
    have hclk : t = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [t, r, Machines.Rfc.clock, Machines.callTime, atSt.now_eq]
    have ht : t = max (callNow now).val sE.host.now.val := by
      have hcE : r.clock (l ++ preE) now = max (min now.val (U64.max - 1)) sE.host.now.val := by
        simp only [r, Machines.Rfc.clock, Machines.callTime, atE.now_eq]
      rw [← hclkE, hcE, callNow_val]
    have ht_lt : t < U64.max := by rw [ht]; have := atE.inv.nowBelowMax; rw [callNow_val]; omega
    have hmtu0 : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have hok1280 : ConfigOk { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 := atE.inv.cfgOk.at1280
    obtain ⟨hwf, hclean, _, _, hhl, htl, htos, hid, _, hmf, hfo, _, hpr, hsrc, hdst⟩ := htaken.1
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_none_taken (ipMem R MB) rfl hok1280 sE.host rfl atE.inv.cfgEq atE.inv.routes4Take ready.plain4 atE.inv.addr4 atE.inv.addr6
        atE.inv.groups4Len atE.inv.groups4Take
        hdr.source hdr.destination link)
    have haddr_iff := addressed4_iff_spec { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 hok1280
      (wire p.val) hwf.1 hdr.source hdr.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    have haddr1280 : Addressed4 (hostOf { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) :=
      (hostOf_with_mtu_addressed4 c 1280#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)).mpr addressed
    have hne_not : ac ≠ .Not := haddr_iff.1.mpr haddr1280
    have his_frag : (hdr.more_fragments || (hdr.fragment_offset != 0#u16)) = true := by
      by_contra hnf
      have hfalse : (hdr.more_fragments || (hdr.fragment_offset != 0#u16)) = false := Bool.eq_false_iff.mpr hnf
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfalse
      apply fragmented
      exact ⟨hmf.symm.trans hfalse.1, by rw [← hfo, hfalse.2]; rfl⟩
    have hunf : ∀ e ∈ qE.reasm, ¬ ∃ n z, Finished e.2 n z := fun e he ⟨n, z, hf⟩ => by
      have hrunInit : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ preE) { st with q := qE } :=
        runs_any_start atE.runs
      have := (ipNativeEvolvedRuns_specInv hrunInit).2 e.1 e.2 n z he hf
      rw [atE.inv.heldNone] at this; simp at this
    have hns : r4 = [] ∨ NoStaleRoute4 (redirOf sE.host) qE.paths := by
      rcases ready.noStale4 with h4 | hns
      · exact Or.inl h4
      · exact Or.inr (by unfold NoStaleRoute4 at hns ⊢; rw [hroutesE, hredirE]; exact hns)
    have hredir4 : r4 = [] ∨ sE.host.redirect4_set = false := by
      rcases ready.noRedir4 with h4 | hr
      · exact Or.inl h4
      · exact Or.inr (hredir4E.trans hr)
    obtain ⟨a, s', hfp⟩ := v4_fragment_native (st := { st with q := qE }) (plain4 := ready.plain4) (small := by rw [hmtu0]; omega)
      atE.hostConfig_eq atE.routes4Eq atE.routes6Eq atE.inv atE.v6_entries hunf hmtu0
      hns hredir4 ready.noBcastTie4 (callNow now) t ht ht_lt link p hdr
      hot hwf hclean addressed fragmented hhl htl htos hid hfo hmf hpr hsrc hdst
    have harr : m.arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') := by
      change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        (ipMem R MB) s now (.Packet (.Ipv4 p link)) = ok (a, s')
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]; dsimp only
      rw [hsetOk, bind_ok, ← hsEEq]
      unfold v4.arrive
      rw [hot, bind_ok]; dsimp only
      rw [hac, bind_ok]
      refine frag_arr_bind (match_cast_not ac hne_not) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, his_frag, bind_ok]
      exact hfp.run
    have places : IpPlaces six₀ s' := atSt.places.kept (by keeps_places)
    have hhands : Hands RfcFormIpReading.ipBack (.Packet (.Ipv4 p link)) a := by
      cases a with
      | Refused _ => exact False.elim hfp.not_refused
      | _ => trivial
    refine ⟨a, s', harr, hhands, Or.inl ?_⟩
    obtain ⟨s1, q0, pre2, hpre, hinv1, hinv6_1, _, _, _, hbody⟩ := hfp.after_pre
    replace hpre := hpre.run
    let st0 : IpEvolvedState := { st with q := q0 }
    have hrun0 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (preE ++ pre2)) st0 ∧
        Kept r RfcFormIpReading.ipReading (l ++ (preE ++ pre2)) h ∧
        r.At t (preE ++ pre2) ∧ s1.host.now.val = r.latest (l ++ (preE ++ pre2)) ∧
        ((q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ (preE ++ pre2))) ∨ s1.host.now.val = t) := by
      simp only [← List.append_assoc]
      have hrunP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
          (l ++ preE ++ pre2) st0 := runs_then atE.runs hpre.runs
      obtain ⟨hkeptP, hAtP, hlatP⟩ := SilentRun.log (r := r) hpre rfl rfl rfl rfl rfl
        ⟨_, runs_init_native_frag hrunP⟩ atE.kept (by rw [← atE.now_eq, ht]; exact Nat.le_max_right _ _)
      have hnowP : s1.host.now.val = r.latest (l ++ preE ++ pre2) := by
        by_cases none_ : pre2 = []
        · rw [(hpre.none_ended none_).1, none_, List.append_nil]; exact atE.now_eq
        · rw [hpre.now_eq none_, hlatP none_]
      refine ⟨hrunP, hkeptP, fun x hx => (List.mem_append.mp hx).elim (hAtE x) (hAtP x), hnowP, ?_⟩
      by_cases none_ : pre2 = []
      · exact .inl ⟨by rw [(hpre.none_ended none_).1, (hpre.none_ended none_).2]; exact atE.aged, hnowP⟩
      · exact .inr (hpre.now_eq none_)
    generalize preE ++ pre2 = pre at hrun0
    obtain ⟨hrunPre, hkeptPre, hAtPre, hnowPre, hsyncPre⟩ := hrun0
    have hhc0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six (hinv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hinv1.loopback hinv1.timeout4
    rcases hbody with ⟨rfl, hs1_eq, hstep_d⟩ | ⟨rfl, hnow_t, q1, hstep1, hrest⟩ |
        ⟨rfl, hnow_t, q1, hstep1, ⟨hhd⟩, hinv6_q1, _, _, _, _⟩ |
        ⟨rfl, hnow_t, ev1, q', hev1, hstep_ov, hinv', hinv6', _, _, _, _⟩
    · -- Subcase 1: Dropped fragment (`.recv4 ... .none`)
      let evD : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) .none)
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [evD])) st0 := by
        rw [← List.append_assoc]
        exact .snoc hrunPre (IpEvolvedStep.normal id q0 (by intro hr; cases hr)
          (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep_d))
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evD]))
          (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
        rw [← List.append_assoc] at hrun1 ⊢
        exact kept_native_evolved_append (runs_init_native_frag hrun1) hkeptPre
          (by simp [ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps, evD, tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evD, tookAbove, answer])
          (by simp [ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps, evD, ups, answer])
          (by simp [ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps, evD, downs, answer])
      have hAt1 : r.At t (pre ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAtPre x hx tx htx
        · have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; cases htx
      have hnow1 : s1.host.now.val = r.latest (l ++ (pre ++ [evD])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_none r evD rfl, Nat.max_zero, hnowPre]
      have hsync1 : (q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ (pre ++ [evD]))) ∨ s1.host.now.val = t := by
        rcases hsyncPre with ⟨hag, _⟩ | hst_t
        · exact Or.inl ⟨hag, hnow1⟩
        · exact Or.inr hst_t
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := s1) (places := hs1_eq ▸ places) (st' := st0)
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv1 hinv6_1 hkept1 (le_of_eq hnow1.symm) hAt1 hsync1
      exact ⟨es', (fun _ => by rw [hs1_eq]; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Subcase 2: Placed fragment (`.frag4` + optional `V4FragPostStepNative`)
      obtain ⟨ev1, hev1⟩ : ∃ ev1 : Whole.Ev, ev1 = .frag4 t (wire p.val) (castOf link) := ⟨_, rfl⟩
      rw [← hev1] at hstep1
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inl hev1)
      have hrun1a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
          ((l ++ pre) ++ [.normal ev1]) { st0 with q := q1 } :=
        .snoc hrunPre (IpEvolvedStep.normal_stays hns1 q1 hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep1)
          (stays := IpEvolvedState.after_of_below c₀ hbel1))
      have hkept1a : Kept r RfcFormIpReading.ipReading ((l ++ pre) ++ [.normal ev1])
          (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) :=
        kept_native_evolved_append (runs_init_native_frag hrun1a) hkeptPre
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]
              simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove, answer])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; simp [ups, answer])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; simp [downs, answer])
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      have hnow1a : s'.host.now.val = r.latest ((l ++ pre) ++ [.normal ev1]) := by
        rw [IpLayerTop.latest_append, latest_singleton_some r (.normal ev1) t htm1', ← hnowPre, hnow_t]
        have : s1.host.now.val ≤ t := by
          rw [hnowPre]; exact native_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        omega
      have hAt1a : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      rcases hrest with ⟨hinv', hinv6', _, _, _, _⟩ | ⟨ev2, sg4, q2, hsil, _, _, _⟩
      · have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            (l ++ (pre ++ [.normal ev1])) { st0 with q := q1 } := by
          simpa [List.append_assoc] using hrun1a
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := s') (st' := { st0 with q := q1 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv' hinv6'
          (by simpa [List.append_assoc] using hkept1a) (by simpa [List.append_assoc] using le_of_eq hnow1a.symm) hAt1a (Or.inr hnow_t)
        exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      · let ev2E : IpEvolvedEv := match (generalizing := false) sg4 with | none => .normal ev2 | some _ => .routed ev2 t sg4 none
        have hev2_form : ev2E = .normal ev2 ∨ ∃ t' s4' s6', ev2E = .routed ev2 t' s4' s6' := by
          cases sg4 with | none => exact Or.inl rfl | some gw => exact Or.inr ⟨t, some gw, none, rfl⟩
        have hhc1 : ({ st0 with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
          have h6 := Whole.step_six hstep1
          have hn := Whole.step_now (H := st0.hosts c₀) hstep1 (Whole.not_setsHost_of_above_nil habv1)
          rw [← hhc0]; show (({ st0 with q := q1 } : IpEvolvedState).hosts c₀).now q1 = (st0.hosts c₀).now st0.q
          rw [← hn]; simp only [IpEvolvedState.hosts, h6]; rfl
        have hstep2E : IpEvolvedStep c₀ { st0 with q := q1 } ev2E { st0 with q := q2 } := by
          cases hsg : sg4 with
          | none =>
            dsimp only [ev2E]; rw [hsg]
            refine (IpEvolvedStep.normal_stays (Whole.not_setsHost_of_above_nil hsil.above_nil) q2 hsil.not_reconfig ?_ (Whole.readsIds4_of_silent hsil.above_nil hsil.down_nil)
              (IpEvolvedState.after_of_below c₀ hsil.below_nil))
            change Whole.Step ({ st0 with q := q1 }.hostConfig c₀) ipChoices q1 ev2 q2
            rw [hhc1]; simpa [hsg, hostConfigWithStatic] using hsil.step
          | some gw =>
            dsimp only [ev2E]; rw [hsg]
            have htm2 : (Whole.wholeAnyIds4 (hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩ 0) ipChoices).time ev2 = some t := by
              change ipEvolvedTime c₀ (.normal ev2) = some t
              rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]
              rcases hsil.time_ok with ⟨_, hnone⟩ | hts
              · rw [hsg] at hnone; cases hnone
              · exact hts
            refine ⟨(Whole.not_setsHost_of_above_nil hsil.above_nil), hsil.not_reconfig, Or.inr htm2, fun gw' hgw' => ?_, (fun _ hc => by cases hc), q2, .quiet ?_ (Whole.readsIds4_of_silent hsil.above_nil hsil.down_nil), 
              by rw [IpEvolvedState.after_of_below c₀ hsil.below_nil]⟩
            · exact (hsil.route_ok gw' (by rw [hsg]; exact hgw')).imp fun _ best => longest4_set (atSt.routes4Eq ▸ best)
            · rw [hhc1]; simpa [hsg] using hsil.step
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            (((l ++ pre) ++ [.normal ev1]) ++ [ev2E]) { st0 with q := q2 } := .snoc hrun1a hstep2E
        have hbel2 : ipEvolvedBelow c₀ ev2E = [] := by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.below_nil
        have habv2 : ipEvolvedAbove c₀ ev2E = [] := by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.above_nil
        have hup2 : ipEvolvedUp c₀ ev2E = [] := by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.up_nil
        have hdwn2 : ipEvolvedDown c₀ ev2E = [] := by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.down_nil
        have htm2_opt : ipEvolvedTime c₀ ev2E = none ∨ ipEvolvedTime c₀ ev2E = some t := by
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]
          exact hsil.time_ok.imp (·.1) id
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [.normal ev1, ev2E]))
            (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
          have := kept_native_evolved_append (xs := []) (runs_init_native_frag hrun2a) hkept1a
            (by simp [tookBelow, hbel2]) (by simp [tookAbove, habv2])
            (by simp [ups, hup2]) (by simp [downs, hdwn2])
          simpa [List.append_assoc] using this
        have hAt2 : r.At t (pre ++ [.normal ev1, ev2E]) := by
          intro x hx tx htx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | rfl | rfl
          · exact hAtPre x hx tx htx
          · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
          · change ipEvolvedTime c₀ ev2E = some tx at htx
            rcases htm2_opt with htn | hts
            · rw [htn] at htx; cases htx
            · rw [hts] at htx; injection htx with htx; exact htx.symm
        have hnow2 : r.latest (l ++ (pre ++ [.normal ev1, ev2E])) ≤ s'.host.now.val := by
          rw [show l ++ (pre ++ [.normal ev1, ev2E]) = ((l ++ pre) ++ [.normal ev1]) ++ [ev2E] by simp [List.append_assoc],
              IpLayerTop.latest_append, ← hnow1a]
          rcases htm2_opt with htn | hts
          · rw [latest_singleton_none r ev2E htn, Nat.max_zero]
          · rw [latest_singleton_some r ev2E t hts, hnow_t, Nat.max_self]
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := s') (st' := { st0 with q := q2 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
          (by simpa [List.append_assoc] using hrun2a) hsil.inv hsil.v6_entries hkept2 hnow2 hAt2 (Or.inr hnow_t)
        exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Subcase 3: Completed IPv4 reassembly (`a = .Held`)
      obtain ⟨ev1, hev1⟩ : ∃ ev1 : Whole.Ev, ev1 = .frag4 t (wire p.val) (castOf link) := ⟨_, rfl⟩
      rw [← hev1] at hstep1
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inl hev1)
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
          (l ++ (pre ++ [.normal ev1])) { st0 with q := q1 } := by
        rw [← List.append_assoc]
        exact .snoc hrunPre (IpEvolvedStep.normal_stays hns1 q1 hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep1)
          (stays := IpEvolvedState.after_of_below c₀ hbel1))
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [.normal ev1])) (h ++ [.below (.Packet (.Ipv4 p link))]) := by
        rw [← List.append_assoc] at hrun1 ⊢
        exact kept_native_evolved_append (runs_init_native_frag hrun1) hkeptPre
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]
              simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; simp [ups])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; simp [downs])
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      have hAt1 : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [.normal ev1])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some r (.normal ev1) t htm1', ← hnowPre, hnow_t]
        have : s1.host.now.val ≤ t := by
          rw [hnowPre]; exact native_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        omega
      let qRel : Whole.State := { q1 with reasm := q1.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none }
      obtain ⟨evC, hstepC, hbelC, habvC, silent, htmC⟩ : ∃ evC : Whole.Ev,
          Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 evC qRel ∧
          ipEvolvedBelow c₀ (.normal evC) = [] ∧ ipEvolvedAbove c₀ (.normal evC) = [] ∧ evC.readsIds4 = false ∧
          (ipEvolvedTime c₀ (.normal evC) = none ∨ ipEvolvedTime c₀ (.normal evC) = some t) := by
        rcases hhd.outcome with ⟨hpne, _, hrecv, pr, d, rfl, _⟩ | ⟨hp1, hia, _, hri, ⟨pr, e, rfl, _⟩, hans⟩
        · exact ⟨.completeReasm4 hhd.k (wire hhd.unit.val) (castOf hhd.cast) (.transport pr d),
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV4, hhd.finished, hhd.fitLimit, hhd.reasmBody,
              hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, (fun h => hpne h.1), by simp [qRel, hhd.heldEq]⟩,
            rfl, rfl, rfl, Or.inl rfl⟩
        · obtain ⟨act, ha⟩ := hans t q1.paths
          exact ⟨.completeReasmIcmp4 t hhd.k (wire hhd.unit.val) (castOf hhd.cast) (.error pr e) act [],
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV4, hhd.finished, hhd.fitLimit, hhd.reasmBody,
              hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hp1, hia.1, hri, q1.paths, q1.owed, ha, IpLayerRedirect.rerouted_refl _ _ _,
              by simp [qRel, hhd.heldEq, RfcFormIpReading.ipHostChoices]⟩,
            rfl, rfl, rfl, Or.inr rfl⟩
      let evD : IpEvolvedEv := .normal evC
      have hhc1 : ({ st0 with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
        have h6 := Whole.step_six hstep1
        have hn := Whole.step_now (H := st0.hosts c₀) hstep1 (Whole.not_setsHost_of_above_nil habv1)
        rw [← hhc0]; show (({ st0 with q := q1 } : IpEvolvedState).hosts c₀).now q1 = (st0.hosts c₀).now st0.q
        rw [← hn]; simp only [IpEvolvedState.hosts, h6]; rfl
      have hnrC : ¬ evC.Reconfig := Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩ 0) (ch := ipChoices) hbelC habvC
      have hrunD : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ((pre ++ [.normal ev1]) ++ [evD])) { st0 with q := qRel } := by
        rw [← List.append_assoc]
        exact .snoc (runs_init_native_frag hrun1) (IpEvolvedStep.normal_stays (Whole.not_setsHost_of_above_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩ 0) (ch := ipChoices) habvC) qRel hnrC
          (by change Whole.Step ({ st0 with q := q1 }.hostConfig c₀) _ _ _ _; rw [hhc1]; exact hstepC)
          (stays := IpEvolvedState.after_of_below c₀ hbelC))
      obtain ⟨r', hrel_post⟩ := reasm_release_spec (ipMem R MB) hhd.rCfg s'.reasm
        (q1.reasm.filter (fun e => decide (e.1 ≠ hhd.k))) hhd.idx hhd.k hhd.heldInv
      have hinvRel := hhd.invAfterRelease r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count
      have howedRel : ∀ f ∈ qRel.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 := hinvRel.owedFits hmtu0
      have hAtEvD : r.At t [evD] := fun x hx tx htx => by
        have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; change ipEvolvedTime c₀ evD = some tx at htx
        rcases htmC with htn | hts
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
      have hAtD : r.At t ((pre ++ [.normal ev1]) ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAt1 x hx tx htx
        · exact hAtEvD x hx tx htx
      have hOn1 : OnTime r l (pre ++ [.normal ev1]) t t :=
        ipNativeEvolved_onTime_of_own_drop (evD := evD) ⟨hbelC, habvC⟩ hAtEvD
          (ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hrunD rfl howedRel hAtD)
      refine ⟨pre ++ [.normal ev1], (fun h0 => absurd rfl h0), hAt1, hOn1, fun _ => ?_, (fun _ h0 => by cases h0)⟩
      exact ipNativeEvolvedRel_heldThen_v4_of_lt_576 (plain4 := ready.plain4) (st := { st0 with q := q1 }) now low
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv6_q1 hkept1 hnow1
        (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd
    · -- Subcase 4: Dropped for an overlap (`.discardOverlap4`)
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inr hev1)
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
          (l ++ (pre ++ [.normal ev1])) { st0 with q := q' } := by
        rw [← List.append_assoc]
        exact .snoc hrunPre (IpEvolvedStep.normal_stays hns1 q' hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep_ov)
          (stays := IpEvolvedState.after_of_below c₀ hbel1))
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [.normal ev1]))
          (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
        rw [← List.append_assoc] at hrun1 ⊢
        exact kept_native_evolved_append (runs_init_native_frag hrun1) hkeptPre
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove, answer])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; simp [ups, answer])
          (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; simp [downs, answer])
      have hAt1 : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      have hnow1 : r.latest (l ++ (pre ++ [.normal ev1])) ≤ s'.host.now.val := by
        rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some r (.normal ev1) t htm1', ← hnowPre, hnow_t]
        have : s1.host.now.val ≤ t := by
          rw [hnowPre]; exact native_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        omega
      obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipNativeEvolved_close_le (s' := s') (st' := { st0 with q := q' })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv' hinv6' hkept1 hnow1 hAt1 (Or.inr hnow_t)
      exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩

/-- Additive bridge combining low-MTU (`68..575`) addressed IPv4 fragmentation
with any whole-datagram addressed IPv4 arrival theorem. -/
theorem ipNativeEvolvedAt_arrive_v4_addressed_of_lt_576_of_whole
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (wholeArrival : Whole4 (wire p.val) →
      IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link))) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  by_cases hWhole : Whole4 (wire p.val)
  · exact wholeArrival hWhole
  · exact ipNativeEvolvedAt_arrive_v4_fragment_of_lt_576 now p link atSt low ready addressed hWhole

end NativeLowMtuV4FragTop

end StackGlue.Poll
