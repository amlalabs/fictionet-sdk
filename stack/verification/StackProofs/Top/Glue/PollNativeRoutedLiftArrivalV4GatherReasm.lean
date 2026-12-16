import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4GatherHeld
import StackProofs.Top.Glue.PollNativeRoutedLiftV4Echo
import StackProofs.Top.Glue.PollNativeRoutedV4Redirect
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps
import StackProofs.Top.Glue.PollNativeRoutedReassembledV4Redirect
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedArriveV4
import IpLayer.Lemmas.V4.Reasm.V4Reassembled
import IpLayer.Lemmas.Redirect

/-! Native completion of an IPv4 reassembly on the routed native IP invariant:
the datagram is held for the transport layer, or one silent routed event
closes it. Echo replies and Redirects use the live static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Silent completion step emitted by `v4.reassembled` when `v4.held = none`. -/
structure V4ReassembledWholeRouted
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s s' : StackDriven.IpState R MB) (q : Whole.State) (t : Nat) (k : Key)
    (ev : Whole.Ev) (sg4 : Option U32) (q' : Whole.State) : Prop where
  not_reconfig : ¬ ev.Reconfig
  route_ok : ∀ gw, sg4 = some gw →
    ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)
  step : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices { q with held := some k } ev q'
  below_nil : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = []
  above_nil : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = []
  up_nil : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
  down_nil : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = []
  time_ok : ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ sg4 = none) ∨
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q'
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q'.paths
  sent4_eq : q'.sent4 = q.sent4
  errors6_eq : q'.errors6 = q.errors6
  reasm_eq : q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ k))
  paths_eq : q'.paths = q.paths

/-- One silent routed event that closes a gathered IPv4 reassembly, from the
exact specification state `q` before it to `q'` after it. -/
structure V4SilentRouted
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s s' : StackDriven.IpState R MB) (q q' : Whole.State) (t : Nat) (ev : IpNativeRoutedEv) : Prop where
  step : ∀ st : IpEvolvedState, st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6 →
    st.routes4 = r4 → st.routes6 = r6 → st.q = q → IpNativeRoutedStep c₀ g4 g6 st ev { st with q := q' }
  below_nil : ipNativeRoutedBelow c₀ ev = []
  above_nil : ipNativeRoutedAbove c₀ ev = []
  up_nil : ipNativeRoutedUp c₀ ev = []
  down_nil : ipNativeRoutedDown c₀ ev = []
  time_ok : ipNativeRoutedTime c₀ ev = none ∨ ipNativeRoutedTime c₀ ev = some t
  keepsSix : ev.PreservesSix
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q'
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q'.paths
  routes6 : ∀ e ∈ q'.paths.routes, e.key.ipv6 = true → e ∈ q.paths.routes
  sent4_eq : q'.sent4 = q.sent4
  errors6_eq : q'.errors6 = q.errors6

/-- A whole-datagram completion event, with its optional static IPv4 gateway,
is one silent routed event. -/
theorem V4ReassembledWholeRouted.silent {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : StackDriven.IpState R MB} {q q' : Whole.State} {t : Nat} {k : Key} {ev : Whole.Ev} {sg4 : Option U32}
    (atTime : s.host.now.val = t)
    (post : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s s' q t k ev sg4 q') :
    ∃ evR, V4SilentRouted c₀ c e4 e6 r4 r6 g4 g6 s s' { q with held := some k } q' t evR := by
  let evE : IpEvolvedEv := match (generalizing := false) sg4 with | none => .normal ev | some _ => .routed ev t sg4 none
  have form : evE = .normal ev ∨ ∃ t' a b, evE = .routed ev t' a b := by
    cases sg4 with | none => exact Or.inl rfl | some gw => exact Or.inr ⟨t, some gw, none, rfl⟩
  let H : Whole.Hosts := .fixed (hostOf c e4 e6 g4 g6)
  refine ⟨.evolved evE, {
    step := fun st host routes4 routes6 start => ?_
    below_nil := (ipEvolvedBelow_eq_whole c₀ H ev _ form).trans post.below_nil
    above_nil := (ipEvolvedAbove_eq_whole c₀ H ev _ form).trans post.above_nil
    up_nil := (ipEvolvedUp_eq_whole c₀ H ev _ form).trans post.up_nil
    down_nil := (ipEvolvedDown_eq_whole c₀ H ev _ form).trans post.down_nil
    time_ok := by
      change ipEvolvedTime c₀ evE = none ∨ ipEvolvedTime c₀ evE = some t
      rw [ipEvolvedTime_eq_whole c₀ H ev _ form]
      exact post.time_ok.imp (·.1) id
    keepsSix := by
      cases sg4 with | none => exact post.not_reconfig | some _ => exact trivial
    inv := post.inv, no_stale := post.no_stale
    routes6 := fun e member _ => by rw [post.paths_eq] at member; exact member
    sent4_eq := post.sent4_eq, errors6_eq := post.errors6_eq }⟩
  cases sg4 with
  | none =>
    refine ⟨q', (Whole.hostStep_iff post.not_reconfig).2 ?_, rfl⟩
    change Whole.Step (st.hostConfig c₀ g4 g6) ipChoices st.q ev q'
    rw [host, start]
    simpa [hostConfigWithStatic] using post.step
  | some gw =>
    have timed : ipEvolvedTime c₀ (.normal ev) = some t := by
      have eq := ipEvolvedTime_eq_whole c₀ H ev (.normal ev) (Or.inl rfl)
      rw [eq]
      exact post.time_ok.resolve_left (fun no => by cases no.2)
    refine ⟨post.not_reconfig, Or.inr timed, fun gw' eq => ?_, (fun _ no => by cases no), q', ?_, rfl⟩
    · rw [routes4, ← atTime]; exact post.route_ok gw' eq
    · rw [host, start]; exact post.step

private theorem redirect4_keeps_routes6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {t : Nat} {w : List UInt8}
    {link : StackBoundary.LinkCast} {sender : U32} {msg : Slice U8} {h' : StackHost R MB}
    {act : Icmp4Action} {paths : HostPaths} {owed : List StackBoundary.Frame} {sg : Option U32}
    (post : RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act paths owed sg) :
    ∀ entry ∈ paths.routes, entry.key.ipv6 = true → entry ∈ q.paths.routes := by
  intro entry member ipv6
  rcases post.outcome with rejected | ⟨qsrc, qdst, qtos, gw, accepted⟩
  · rwa [rejected.2.1] at member
  · rw [accepted.paths_eq, routedRedirectPaths, List.mem_cons] at member
    rcases member with inserted | kept
    · rw [inserted] at ipv6
      cases ipv6
    · exact (List.mem_filter.mp kept).1

/-- Postcondition of `v4.reassembled` directly on `IpNativeRoutedInv`. -/
structure V4ReassembledRoutedPost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat) (atIdx : Usize) (k : Key)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB) : Prop where
  run : v4.reassembled (ipMem R MB) s now atIdx = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  now_kept : s'.host.now = s.host.now
  outcome :
    (a = .Held ∧ Nonempty (V4HeldRouted c e4 e6 r4 r6 g4 g6 s' { q with held := some k }) ∧
      redirOf s'.host = redirOf s.host) ∨
    (a = .Done ∧ ∃ ev q', V4SilentRouted c₀ c e4 e6 r4 r6 g4 g6 s s' { q with held := some k } q' t ev ∧ ∀ e ∈ q'.reasm, e ∈ q.reasm)

private theorem answer4_reassembled_other_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (hcfgOk : NativeConfigOk c e4 e6 g4 g6) (q : Whole.State) (t : Nat) (sl : reasm.Slot)
    (unit1 : Slice U8) (h1 : fictionet_proto_ip.ipv4.Header)
    (hdst1 : h1.destination.val = v4Dst (wire unit1.val)) (ac : v4.Cast4)
    (hbc1 : ac = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧
      IsBcast4 e4 h1.destination ∧ ¬ IsLocal4 e4 h1.destination)
    (hmc1 : ac = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧
      IsGroup4 g4 h1.destination ∧ ¬ IsLocal4 e4 h1.destination ∧ ¬ IsBcast4 e4 h1.destination)
    (hac_not : ac ≠ .Not) (hac_acq : ac ≠ .Acquiring)
    (h8 : 8 ≤ (payload4 (wire unit1.val)).length) (kind code : U8)
    (hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val)
    (hbt1 : byteAt (payload4 (wire unit1.val)) 1 = code.val)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning (wire unit1.val) = some d_m)
    (hdm_pay : d_m.payload = payload4 (wire unit1.val))
    (hcond8 : ¬ ((kind = 8#u8 ∧ code = 0#u8) ∧ ac = .Ours)) (hk5 : ¬ kind = 5#u8)
    (spec_c : Option (List UInt8))
    (hspec_c : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 (wire unit1.val)) spec_c)
    (hown_c : (∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
      (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec_c.getD [])))
    (hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst) :
    ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire unit1.val) (castOf sl.cast) act [] q.paths := by
  by_cases hk8 : kind = 8#u8
  · have ht8 : byteAt (payload4 (wire unit1.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
    have hmc_v4 : ac = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 sl.cast unit1 h1 := by
      rw [hmc1]; constructor
      · rintro ⟨ha, hg, hnl, hnb⟩
        refine ⟨ha, ?_, hg, hnl, hnb⟩
        rcases hg with h224 | hmem
        · rw [h224]; decide
        · exact (hcfgOk.groups4_ok h1.destination hmem).1
      · rintro ⟨ha, _, hg, hnl, hnb⟩
        exact ⟨ha, hg, hnl, hnb⟩
    exact ⟨.discard, answer4_echo_discard c e4 e6 g4 g6 q t sl.cast unit1 h1 ac hdst1
      hac_not hac_acq hbc1 hmc_v4 code hbt1 h8 d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c ht8
      (fun ⟨hc0, ho⟩ => hcond8 ⟨⟨hk8, hc0⟩, ho⟩)⟩
  · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
    · have htk : byteAt (payload4 (wire unit1.val)) 0 = 3 ∨
          byteAt (payload4 (wire unit1.val)) 0 = 11 ∨ byteAt (payload4 (wire unit1.val)) 0 = 12 := by
        rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
      exact answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire unit1.val) (castOf sl.cast)
        d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
    · have hne3 : byteAt (payload4 (wire unit1.val)) 0 ≠ 3 := fun e => hkerr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl)))
      have hne5 : byteAt (payload4 (wire unit1.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
      have hne8 : byteAt (payload4 (wire unit1.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
      have hne11 : byteAt (payload4 (wire unit1.val)) 0 ≠ 11 := fun e => hkerr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
      have hne12 : byteAt (payload4 (wire unit1.val)) 0 ≠ 12 := fun e => hkerr (Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
      exact answer4_of_other_kind c e4 e6 g4 g6 q t sl.cast unit1 h8 d_m hdm hdm_pay spec_c hspec_c
        hown_c hdst_c hne3 hne5 hne8 hne11 hne12

/-- Native `v4.reassembled` across all `68..65535` device MTUs directly on
`IpNativeRoutedInv` with arbitrary live static routes `r4`/`r6`. -/
theorem v4_reassembled_routed
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig}
    (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (now : U64) (t : Nat) (atTime : s.host.now.val = t) (atIdx : Usize) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm_body : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))) :
    ∃ a s', V4ReassembledRoutedPost c₀ c e4 e6 r4 r6 g4 g6 s q now t atIdx k a s' := by
  let mem := ipMem R MB
  have doneOf : ∀ {s' : StackDriven.IpState R MB} {ev : Whole.Ev} {sg4 : Option U32} {q' : Whole.State},
      V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s s' q t k ev sg4 q' →
      ((.Done : fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken) = .Done ∧
        ∃ ev q', V4SilentRouted c₀ c e4 e6 r4 r6 g4 g6 s s' { q with held := some k } q' t ev ∧ ∀ e ∈ q'.reasm, e ∈ q.reasm) := fun post =>
    ⟨rfl, (post.silent atTime).imp fun _ silent => ⟨_, silent, fun _ member => by
      rw [post.reasm_eq] at member; exact (List.mem_filter.mp member).1⟩⟩
  let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  let c1280 : Config := { c with mtu := 1280#usize }
  have hok1280 : ConfigOk c1280 e4 e6 g4 g6 := hinv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl
  rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 _; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, hmut_post⟩ := reasm_unit_mut_spec mem s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
  have hu_val := hmut_post.val_eq; have hu_len := hmut_post.len_eq
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl
  rw [hsl1] at hu_val hu_len
  simp only [show sl.total ≠ reasm.UNKNOWN from htot_ne, ↓reduceIte] at hu_val hu_len
  have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv4] at hk; exact ⟨_, _, _, _, hk⟩
  have hG := hmatch.gathering hgath
  have hecn_fold : sl.ecn.val = List.foldl (fun acc c => acc ||| 2 ^ c) 0 (r.fragments.map Fragment.ecn) := hG.ecn_eq
  have hecn_nmix : sl.ecn.val &&& 9 ≠ 9 := hG.ecn_no_mix
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hG.zero_kept z hfin.2.2
  rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, _, _, _, _, _, _, _, _, _, _, _, _, hecn_first⟩ := hv4_m
  change 20 ≤ sl.head.val at h20; change sl.head.val ≤ 60 at h60
  have hwf_s := hreasm.wf
  obtain ⟨ss0, bs0, hsl0⟩ := hwf_s.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  rw [hss, Result.ok.injEq] at hss0; subst hss0; rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh := (hsl0.held_iff atIdx.val hat).mpr heq.symm
    change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hreasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hreasm.pairwise k
  have hnot_in_rest : ∀ q0, (k, q0) ∉ qrRest := by
    intro q0 hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
  have htot_le : sl.total.val ≤ s.reasm.data_max.val := by
    rcases (hsl0.slot_wf atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      with unknown | ⟨_, fits⟩
    · exact absurd unknown htot_ne
    · exact fits
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hsl0.memory_fit
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  have hunit_app : wire unit.val = z.header ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs,
      wire_append, hsh_w]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hsh_w; rw [wire_length] at this
    unfold slotHeadBytes at this; rw [List.slice_length] at this
    change min (bs.val.length - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val))
      (slotBase s.reasm.data_max.val atIdx.val + 128 - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val)) = z.header.length at this
    omega
  have hbody_len : body.length = sl.total.val := hreasm_body.1
  have hwire_len : z.header.length + sl.total.val ≤ 65535 := by have := hwf_s.dataMaxBound; omega
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
  have hfirst_in : b1.val % 4 ∈ r.fragments.map Fragment.ecn := by
    have hba1 : byteAt z.header 1 = b1.val := by
      have h1 : byteAt (wire unit.val) 1 = b1.val := by
        rw [hb1v]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
      rw [← h1, hunit_app]; unfold byteAt; rw [List.getElem?_append_left (by omega)]
    rw [← hba1]; exact hecn_first
  obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn b1 hecn_fold hfirst_in (by
    intro ⟨h0, h3⟩
    have hbit0 : sl.ecn.val.testBit 0 = true := by rw [hecn_fold, testBit_fold]; simp [h0]
    have hbit3 : sl.ecn.val.testBit 3 = true := by rw [hecn_fold, testBit_fold]; simp [h3]
    have h9 : sl.ecn.val &&& 9 = 9 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      match j with
      | 0 => simp [hbit0]
      | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
      | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
      | 3 => simp [hbit3]
      | j + 4 =>
        have hlt : 9 < 2 ^ (j + 4) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ j + 4 by omega); omega
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    exact hecn_nmix h9)
  obtain ⟨unit1, hrejoin⟩ := ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn z.header body
    hunit_app hzh_len h20 h60 (by omega) hecn_rfc.1
  have hfull_eq := hrejoin.bytes; rw [hbody_len] at hfull_eq
  have hfit_lim : FitsReassembly4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 z.header.length sl.total.val := by
    unfold FitsReassembly4; rw [hinv.reassemblyData4]; exact ⟨htot_le, hwire_len⟩
  let r_mut := backU unit1
  obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ :=
    hmut_post.write_back unit1 hrejoin.length_eq
  obtain ⟨ou, hheld_op, hheld_post⟩ := v4_held_native_spec c e4 e6 g4 g6 s.host hinv.cfgEq hinv.cfgOk hinv.anyIpOff
    s4 hs4 hs4le hs4eq hinv.groups4Len hinv.groups4Take sl.cast unit1 hrejoin.whole
  have hprefix := IpEffect.reassembled_eq mem s now atIdx hslot hmut_post.ok_eq hb1 hecn_op hrejoin.run
    (r_mut := r_mut) rfl hunit_m hheld_op
  have hother_match : ∀ ss1 bs1,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_mut.slots = ok ss1 →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_mut.memory = ok bs1 →
      (∀ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).phase ≠ .Free ∧ keyOf (ss1.val[atIdx.val]'h).key = k) ∧
      (∀ (i : Nat), i < r_mut.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
        (ss1.val[i]'hilen).phase.isActive = true →
          ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
            SlotMatches rCfg r_mut.data_max.val bs1 i (ss1.val[i]'hilen) (keyOf (ss1.val[i]'hilen).key) q0) ∧
      (∀ k0 q0, (k0, q0) ∈ qrRest →
        ∃ (i : Nat), i < r_mut.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
          (ss1.val[i]'hilen).phase.isActive = true ∧
          SlotMatches rCfg r_mut.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
    intro ss1 bs1 hss1 hbs1
    rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
    rw [hbs_m, Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨fun _ => ⟨(by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc), hmatch.keyEq.symm⟩, ?_, ?_⟩
    · intro i hi hilen hne hact; rw [hcnt_m] at hi
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
      have hkne : keyOf (ss.val[i]'hilen).key ≠ k := fun heq =>
        hsl0.keys_distinct i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
          (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
      refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
      rw [hdm_m]
      have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
        have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
      exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
    · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
      obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
      have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
      refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
      rw [hdm_m]
      have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
        have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
      exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
  cases ou with
  | some u =>
    have hdat4_u1 : datagram4 (wire unit1.val) = wire unit1.val := by
      unfold datagram4; have hwl : (wire unit1.val).length = unit1.length := by simp [Slice.length]
      rw [hrejoin.total_len, ← hwl, List.take_length]
    obtain ⟨r1, hhold_post⟩ := reasm_hold_other_spec mem rCfg r_mut qrRest atIdx k hwf_m
      (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hnot_in_rest hpw_rest hother_match
    have hrun : v4.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
      rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hhold_post.ok_eq, bind_ok]
    have hunit1_r1 : reasm.Reassembly.unit mem r1 atIdx = ok unit1 := by
      have := hhold_post.held_eq.trans hunit_m
      have hhi_eq : r1.holding = atIdx := hhold_post.held_inv.holdingEq
      have hge1 : ¬ (atIdx ≥ r1.count) := by rw [hhold_post.count_eq, hcnt_m]; scalar_tac
      unfold reasm.Reassembly.held at this; simp only [hhi_eq, hge1, ↓reduceIte] at this; exact this
    have hslot_v4 : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ∃ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).key.version = .V4 ∧ (ss1.val[atIdx.val]'h).cast = sl.cast := by
      intro ss1 hss1
      obtain ⟨ss1', _, hsl1'⟩ := hhold_post.held_inv.wf.memSlices
      have hs1' := hsl1'.slots_ref; rw [hss1, Result.ok.injEq] at hs1'; subst ss1'
      have hvl_r1 : atIdx.val < ss1.val.length := by
        have := hsl1'.count_le; simp only [Slice.length] at this; rw [hhold_post.count_eq, hcnt_m] at this; omega
      obtain ⟨hk_eq, hc_eq⟩ := hhold_post.slot_kept ss ss1 (by rw [hslots_m]; exact hss) hss1 hvl hvl_r1
      exact ⟨hvl_r1, by rw [hk_eq]; exact hv4, hc_eq⟩
    exact ⟨.Held, { s with reasm := r1 }, {
      run := hrun, limit_last := rfl, now_kept := rfl
      outcome := Or.inl ⟨rfl, ⟨{
        rCfg := rCfg, rCfgTimeout := hto, idx := atIdx, k := k, r := r, n := sl.total.val, z := z, body := body
        code := ecn.val, cast := sl.cast, unit := unit1, u := u, heldInv := hhold_post.held_inv
        idxLt := by rw [hhold_post.count_eq, hcnt_m]; exact hat
        holdingEq := hhold_post.held_inv.holdingEq, slotV4 := hslot_v4, unitOk := hunit1_r1, heldOk := hheld_op
        memQ := hmem, heldEq := rfl, kV4 := hk_v4, finished := hfin, fitLimit := hfit_lim
        reasmBody := hreasm_body, reasmEcn := hecn_rfc, fullEq := hfull_eq, linkEq := hlg_eq.symm
        whole := hrejoin.whole
        outcome := hheld_post.handed_up.imp id fun hi => ⟨hi.protocol_icmp, hi.accepted, hi.error⟩
        transportEq := fun pr dg heq => by obtain ⟨hp, hl⟩ := hheld_post.datagram pr dg heq; exact ⟨hp.trans hdat4_u1, hl⟩
        invAfterRelease := fun r' hr' hc' hd' hh' => by
          have hq0 : ({ q with reasm := qrRest, held := none } : Whole.State) = { q with reasm := qrRest } := by
            have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]
          rw [hq0]
          have hc_eq : r'.count = s.reasm.count := hc'.trans (hhold_post.count_eq.trans hcnt_m)
          exact hinv.with_reasm_eq hto r' qrRest hr' hc_eq
            (hd'.trans (hhold_post.data_max_eq.trans hdm_m))
            (by rw [hh', hc_eq, ← hinv.holdNone])
            (fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1)
            (fun a b c d r0 hm => hinv.v4Live a b c d r0 (List.mem_filter.mp hm).1) }⟩, rfl⟩ }⟩
  | none =>
    obtain ⟨ss', bs'0, hsl'⟩ := hwf_m.memSlices
    have hss'_eq : ss' = ss := Result.ok_injective (hsl'.slots_ref.symm.trans (by rw [hslots_m]; exact hss))
    have hbs'_eq : bs'0 = bs_m := Result.ok_injective (hsl'.memory_ref.symm.trans hbs_m)
    subst ss'; subst bs'0
    have hmatch_m := hother_match ss bs_m (by rw [hslots_m]; exact hss) hbs_m
    obtain ⟨r1, hfree_post⟩ := reasm_free_other_spec mem rCfg r_mut qrRest atIdx hwf_m.laws
      hwf_m.dataMaxBound hwf_m.dataMaxAligned hwf_m.holdingBound (by rw [hcnt_m]; exact hat)
      (by rw [hhold_m]; exact hhold_ne) hpw_rest
      ⟨ss, bs_m, by rw [hslots_m]; exact hss, hbs_m, hsl'.count_le, hsl'.memory_fit, hsl'.slot_wf,
        fun i hi _ => hsl'.held_iff i hi, hsl'.keys_distinct, hmatch_m.2.1, hmatch_m.2.2⟩
    have hc1 : r1.count = s.reasm.count := hfree_post.count_eq.trans hcnt_m
    have hd1 : r1.data_max = s.reasm.data_max := hfree_post.data_max_eq.trans hdm_m
    have hh1 : r1.holding = r1.count := by rw [hfree_post.holding_eq, hhold_m, hc1]; exact hinv.holdNone
    have hinv_drop : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } :=
      hinv.with_reasm_eq hto r1 qrRest hfree_post.inv hc1 hd1
        (by rw [hh1, hc1, ← hinv.holdNone])
        (fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1)
        (fun a b c d r0 hm => hinv.v4Live a b c d r0 (List.mem_filter.mp hm).1)
    have hfree := hfree_post.ok_eq
    have hcomp4_none : ¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
        v4.reassembled mem s now atIdx = ok (.Done, { s with host := s.host, reasm := r1 }) →
        ∃ a s', V4ReassembledRoutedPost c₀ c e4 e6 r4 r6 g4 g6 s q now t atIdx k a s' := fun hna hrun => by
      have hstep_n : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.completeReasm4 k (wire unit1.val) (castOf sl.cast) .none) { q with reasm := qrRest } :=
        StepCompleteReasm4Facts.step {
          r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
          finished := hfin, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
          link_group := hlg_eq.symm, recv := fun h => hna h.1
          not_accepted_icmp := fun h => hna h.2
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn] }
      exact ⟨.Done, { s with reasm := r1 }, {
        run := hrun, limit_last := rfl, now_kept := rfl
        outcome := Or.inr (doneOf ({
          not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := fun _ h => by cases h
          step := IpLayerRuns.step_completeReasm4_held hinv.heldNone hstep_n
          below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inl ⟨rfl, rfl⟩
          inv := hinv_drop, no_stale := id, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s _ q t k
                  (.completeReasm4 k (wire unit1.val) (castOf sl.cast) .none) (none) { q with reasm := qrRest })) }⟩
    have hcomp4_icmp : ∀ act, v4Protocol (wire unit1.val) = 1 →
        Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
        RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none →
        Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire unit1.val) (castOf sl.cast) act [] q.paths →
        v4.reassembled mem s now atIdx = ok (.Done, { s with host := s.host, reasm := r1 }) →
        ∃ a s', V4ReassembledRoutedPost c₀ c e4 e6 r4 r6 g4 g6 s q now t atIdx k a s' := fun act hp1v hacc1 hri_none hans hrun => by
      have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act []) { q with reasm := qrRest } :=
        StepCompleteReasmIcmp4Facts.step {
          r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
          finished := hfin, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
          link_group := hlg_eq.symm, icmp_protocol := hp1v, accepted := hacc1, recv_icmp := hri_none
          paths := q.paths, owed' := q.owed, answer := hans, rerouted := IpLayerRedirect.rerouted_refl _ _ _
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn, RfcFormIpReading.ipHostChoices] }
      exact ⟨.Done, { s with reasm := r1 }, {
        run := hrun, limit_last := rfl, now_kept := rfl
        outcome := Or.inr (doneOf ({
          not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := fun _ h => by cases h
          step := IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic
          below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inr rfl
          inv := hinv_drop, no_stale := id, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s _ q t k
                  (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act []) (none) { q with reasm := qrRest })) }⟩
    obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit1)
    cases ot with
    | none =>
      exact hcomp4_none (fun hacc => htaken ⟨hacc.1, hacc.2.2.2⟩)
        (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hot, bind_ok, r_mut, hfree])
    | some h1 =>
      have htk1 : TakenPost _ _ := htaken
      have hwf1 := htk1.well_formed; have hclean1 := htk1.clean; have hmean1_ex := htk1.meaning
      have hhl1 := htk1.header_len_eq; have htl1 := htk1.total_len_eq
      have hpr1 := htk1.protocol_eq; have hsrc1 := htk1.source_eq; have hdst1 := htk1.destination_eq
      have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
      by_cases hp1 : h1.protocol = 1#u8
      · have hp1v : v4Protocol (wire unit1.val) = 1 := by rw [← hpr1, hp1]; rfl
        obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
          (addressed4_spec mem c1280 e4 e6 g4 g6 hok1280 s.host s4 hs4 hs4le hs4eq
            hinv.groups4Len hinv.groups4Take (by rw [hinv.cfgEq]; exact hinv.anyIpOff) (by rw [hinv.cfgEq])
            h1.source h1.destination sl.cast)
        have haddr_iff := addressed4_iff_spec c1280 e4 e6 g4 g6 hok1280 (wire unit1.val) hwf1.1
          h1.source h1.destination hsrc1 hdst1 sl.cast
        rw [← hac_eq] at haddr_iff
        obtain ⟨hne_not1280, hours1280, hbc1280, hmc1280⟩ := haddr_iff
        have hmtu_addr := hostOf_with_mtu_addressed4 c 1280#usize e4 e6 g4 g6 (wire unit1.val) (castOf sl.cast)
        have hours : ac = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧ IsLocal4 e4 h1.destination ∧ sl.cast ≠ .Broadcast := by
          rw [hours1280, hmtu_addr]
        have hbc1 : ac = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧ IsBcast4 e4 h1.destination ∧ ¬ IsLocal4 e4 h1.destination := by
          rw [hbc1280, hmtu_addr]
        have hmc1 : ac = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧ IsGroup4 g4 h1.destination ∧ ¬ IsLocal4 e4 h1.destination ∧ ¬ IsBcast4 e4 h1.destination := by
          rw [hmc1280, hmtu_addr]
        by_cases hac_not : ac = .Not
        · exact hcomp4_none (fun hacc => hne_not1280.mpr (hmtu_addr.mpr hacc.2.2.1) hac_not) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hot, bind_ok, hicmp_n, hp1, hac, hac_not, IpEffect.castNot, r_mut, hfree])
        · have haddr1 : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) :=
            hmtu_addr.mp (hne_not1280.mp hac_not)
          have hac_acq : ac ≠ .Acquiring := by
            intro ha; rw [ha] at hac_eq
            cases hsc : sl.cast <;> simp only [hsc] at hac_eq <;> split_ifs at hac_eq <;> cases hac_eq
          have hacc1 : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := ⟨hwf1, hrejoin.whole, haddr1, hclean1⟩
          have hhl_tl1 : h1.header_len.val ≤ h1.total_len.val := by rw [hhl1, htl1]; exact hwf1.fields.header_le_total
          have htl_le1 : h1.total_len.val ≤ unit1.length := by have := hwf1.fields.total_le_len; rw [wire_length] at this; rw [htl1]; exact this
          obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit1
                { start := h1.header_len, «end» := h1.total_len } ⦃ sl0 =>
                sl0.val = unit1.val.slice h1.header_len.val h1.total_len.val ∧
                sl0.length = h1.total_len.val - h1.header_len.val ⦄ by
            step as ⟨sl0, h1s, h2s⟩; exact ⟨h1s, h2s⟩)
          have hmsg_w : wire msg.val = payload4 (wire unit1.val) := by
            rw [hmsg_eq, hhl1, htl1]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
          have hmsg_wlen : (payload4 (wire unit1.val)).length = msg.length := by rw [← hmsg_w, wire_length]
          obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
          have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire unit1.val)) := by rw [← hmsg_w]; exact hcsum_iff
          have hmatch_not : IpEffect.castNot ac = ok false := by cases ac <;> first | exact absurd rfl hac_not | rfl
          by_cases hok_mc : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = false
          · have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := by
              intro hia; obtain ⟨hcv, h8, _⟩ := hia.2.2 none; unfold control4 at hcv h8; rw [hmsg_wlen] at h8
              have hge8 : Slice.len msg >= 8#usize := by show 8 ≤ msg.length; omega
              have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
              simp [hge8, hcs0] at hok_mc
            exact hcomp4_icmp .discard hp1v hacc1 (fun h => hnia h.1)
              ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩ (by
                rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc, r_mut, hfree])
          · have hok_mc_t : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = true := Bool.eq_true_of_not_eq_false hok_mc
            have hok_p := hok_mc_t; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_p
            have h8m : 8 ≤ msg.length := by scalar_tac
            have h8 : 8 ≤ (payload4 (wire unit1.val)).length := by omega
            have hcv : ChecksumVerifies (payload4 (wire unit1.val)) := hcsum_cv.mp (by rw [hok_p.2]; rfl)
            obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
            obtain ⟨code, hcode_op, hcode_eq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
            have hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val := by
              rw [← hmsg_w, hkind_eq]; unfold byteAt wire
              simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
            have hbt1 : byteAt (payload4 (wire unit1.val)) 1 = code.val := by
              rw [← hmsg_w, hcode_eq]; unfold byteAt wire
              simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
            obtain ⟨d_m, hdm, hdm_pay⟩ := hmean1_ex
            by_cases hcond8 : ((kind = 8#u8) ∧ (code = 0#u8)) ∧ ac = .Ours
            · obtain ⟨⟨hk8, hc0_u⟩, hac_ours⟩ := hcond8
              have ht8 : byteAt (payload4 (wire unit1.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
              have hc0 : byteAt (payload4 (wire unit1.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
              obtain ⟨_, hloc_d, _⟩ := hours.mp hac_ours
              obtain ⟨i7, hi7, hi7v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
              obtain ⟨i8, hi8, hi8v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
              obtain ⟨i10, hi10, hi10v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
              obtain ⟨i11, hi11, hi11v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
              let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8])
              let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11])
              have hid_eq : idU.bv = BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 4) := by
                apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
                have hval : idU.val = i7.val * 256 + i8.val := by
                  dsimp only [idU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]; simp [Wire.beNat]
                have hbe : be16 (payload4 (wire unit1.val)) 4 = i7.val * 256 + i8.val := by
                  rw [← hmsg_w]; unfold be16 beNat byteAt wire
                  simp [List.range_succ, hi7v, hi8v,
                    List.getElem?_eq_getElem (show 4 < msg.val.length by simpa [Slice.length] using (show 4 < msg.length by omega)),
                    List.getElem?_eq_getElem (show 5 < msg.val.length by simpa [Slice.length] using (show 5 < msg.length by omega))]
                rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i7; have := u8_lt i8; omega)]
              have hsq_eq : sqU.bv = BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 6) := by
                apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
                have hval : sqU.val = i10.val * 256 + i11.val := by
                  dsimp only [sqU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]; simp [Wire.beNat]
                have hbe : be16 (payload4 (wire unit1.val)) 6 = i10.val * 256 + i11.val := by
                  rw [← hmsg_w]; unfold be16 beNat byteAt wire
                  simp [List.range_succ, hi10v, hi11v,
                    List.getElem?_eq_getElem (show 6 < msg.val.length by simpa [Slice.length] using (show 6 < msg.length by omega)),
                    List.getElem?_eq_getElem (show 7 < msg.val.length by simpa [Slice.length] using (show 7 < msg.length by omega))]
                rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i10; have := u8_lt i11; omega)]
              have hmean_echo : icmp4Meaning (payload4 (wire unit1.val)) =
                  some (.echo 0 idU.bv sqU.bv ((payload4 (wire unit1.val)).drop 8)) := by
                unfold icmp4Meaning icmp4MinLength icmpType icmpCode
                rw [ht8, hc0, ← hid_eq, ← hsq_eq]; simp [show ¬ (payload4 (wire unit1.val)).length < 8 by omega]
              obtain ⟨headerLen, headerAllowed⟩ := hG.zero_source_route hv4 z hfin.2.2
              have hsr_ok : SourceRouteAllowed4 ipChoices (wire unit1.val) := by
                change (options4 (wire unit1.val)).any sourceRoute = false
                rw [hrejoin.options_eq, hunit_app, options4_header_append _ _ (by omega) headerLen]
                exact headerAllowed
              obtain ⟨h', hecho_post⟩ := native_v4_echo_routed hinv_drop hns h1 { identifier := idU, sequence := sqU } unit1
                (wire unit1.val) rfl hwf1 hrejoin.whole hclean1 hsr_ok hp1v (castOf sl.cast) haddr1 hloc_d
                hhl1 htl1 hsrc1 hdst1 d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
              have hrun_echo : v4.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r1 }) := by
                have hec : v4.echo mem s.host h1 { identifier := idU, sequence := sqU } unit1 = ok h' := hecho_post.run
                rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  hot, bind_ok, hicmp_n, hp1, hac, hmsg_op, hcsum_op, hok_mc_t, hkind_op, hcode_op, hac_ours,
                  IpEffect.castNot, IpEffect.castOurs, hk8, hc0_u, decide_true, Bool.and_self,
                  hi7, hi8, hi10, hi11, lift, r_mut, hfree]
                change (do let h ← v4.echo mem s.host h1 { identifier := idU, sequence := sqU } unit1
                           ok (fictionet_core.layer.Arrival.Done, { s with host := h, reasm := r1 })) = _
                rw [hec, bind_tc_ok]
              have hred_h' : redirOf h' = redirOf s.host := hecho_post.redirect_kept
              rcases hecho_post.outcome with ⟨hpos, hinv'⟩ | ⟨act, owe, sg4, hrok, hans, hinv'⟩
              · have hq_ne : q.ring ≤ q.owed.length := by
                  change s.host.icmp.len.val = s.host.icmp.count.val at hpos
                  have hl := hinv.owed.frames_len; have hr := hinv.ringFrozen; omega
                have hqueue : Reasm4IcmpQueueFull (hostOf c e4 e6 g4 g6) q r sl.total.val z :=
                  { body := body, code := ecn.val, queue_full := hq_ne, fits := hfit_lim,
                    reassembles := hreasm_body, ecn := hecn_rfc, icmp_protocol := by rw [← hfull_eq]; exact hp1v }
                have hstep_b : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm4 k) { q with reasm := qrRest } :=
                  StepDropReasm4Facts.step_of (r := r) (mem := hmem) (key_v4 := hk_v4)
                    (reason := ⟨.finished { length := sl.total.val, zero := z, finished := hfin, reason := Or.inr ⟨hqueue⟩ }⟩)
                    (state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn])
                exact ⟨.Done, { s with host := h', reasm := r1 }, {
                  run := hrun_echo, limit_last := hecho_post.limit_last, now_kept := hecho_post.now_kept
                  outcome := Or.inr (doneOf ({
                    not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := fun _ h => by cases h
                    step := IpLayerRuns.step_dropReasm4_held hinv.heldNone hstep_b
                    below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inl ⟨rfl, rfl⟩
                    inv := hinv', no_stale := fun h => by rw [hred_h']; exact h
                    sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s _ q t k
                  (.dropReasm4 k) (none) { q with reasm := qrRest })) }⟩
              · have hri_none : RecvIcmp4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (wire unit1.val) (castOf sl.cast) .none := by
                  refine RecvIcmp4QuotedFields.none_of fun hquoted => ?_
                  have heq4 := hquoted.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                have hstep_ic : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices q
                    (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe)
                    { q with owed := q.owed ++ owe, reasm := qrRest } :=
                  StepCompleteReasmIcmp4Facts.step {
                    r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
                    finished := hfin, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
                    link_group := hlg_eq.symm, icmp_protocol := hp1v, accepted := hacc1, recv_icmp := hri_none
                    paths := q.paths, owed' := q.owed, answer := hans, rerouted := IpLayerRedirect.rerouted_refl _ _ _
                    state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn, RfcFormIpReading.ipHostChoices] }
                exact ⟨.Done, { s with host := h', reasm := r1 }, {
                  run := hrun_echo, limit_last := hecho_post.limit_last, now_kept := hecho_post.now_kept
                  outcome := Or.inr (doneOf ({
                      not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := hrok
                      step := IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic
                      below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inr rfl
                      inv := hinv', no_stale := fun h => by rw [hred_h']; exact h
                      sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl, paths_eq := rfl } : V4ReassembledWholeRouted c e4 e6 r4 r6 g4 g6 s _ q t k
                  (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe) (sg4) { q with owed := q.owed ++ owe, reasm := qrRest })) }⟩
            · have hb3_eval : IpEffect.castOurs ac = ok (decide (ac = .Ours)) := by cases ac <;> simp [IpEffect.castOurs]
              have hcond8_f : (((kind = 8#u8) && (code = 0#u8)) && decide (ac = .Ours)) = false := by
                by_cases h1 : kind = 8#u8
                · by_cases h2 : code = 0#u8
                  · by_cases h3 : ac = .Ours
                    · exact absurd ⟨⟨h1, h2⟩, h3⟩ hcond8
                    · simp [h1, h2, h3]
                  · simp [h1, h2]
                · simp [h1]
              by_cases hk5 : kind = 5#u8
              · have ht5 : byteAt (payload4 (wire unit1.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
                obtain ⟨h', act, st', owed', sg4, hred⟩ :=
                  native_v4_handle_redirect_routed hinv_drop hns
                    (wire unit1.val) hwf1 hrejoin.whole hclean1 hp1v (castOf sl.cast) haddr1
                    d_m hdm hdm_pay h1.source hsrc1 msg hmsg_w h8m hcv ht5 t
                have hrun_red : v4.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r1 }) := by
                  have hrr : v4.handle_redirect mem s.host h1.source msg = ok h' := hred.run
                  rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                    hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                    hkind_op, hcode_op, hb3_eval, hcond8_f]
                  simp only [hk5, ↓reduceIte, bind_ok, r_mut, hfree]
                  rw [hrr, bind_ok]
                have hri_none : RecvIcmp4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) (wire unit1.val) (castOf sl.cast) .none := by
                  refine RecvIcmp4QuotedFields.none_of fun hquoted => ?_
                  have heq4 := hquoted.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                have rerouted := hred.rerouted_static
                change ReroutedWithStatic _ _ _ _ s.host.now.val _ _ at rerouted
                rw [atTime] at rerouted
                have keeps6 : ∀ entry ∈ st'.routes, entry.key.ipv6 = true → entry ∈ q.paths.routes :=
                  fun entry member ipv6 => redirect4_keeps_routes6 hred entry member ipv6
                exact ⟨.Done, { s with host := h', reasm := r1 }, {
                  run := hrun_red, limit_last := hred.limit_last, now_kept := hred.now_kept
                  outcome := Or.inr ⟨rfl, .routedRedirect4 t (some k) (wire unit1.val) (castOf sl.cast) act sg4,
                    { q with paths := st', owed := owed', reasm := qrRest }, {
                      step := fun st host routes4 routes6 start => by
                        unfold IpNativeRoutedStep
                        rw [host]
                        simp only [start, routes4, routes6]
                        exact ⟨r, sl.total.val, z, body, ecn.val, st', owed', hmem, hk_v4, hfin, hfit_lim, hreasm_body,
                          hecn_rfc, hfull_eq, hlg_eq.symm, hp1v, hacc1, hri_none,
                          fun gw eq => by rw [← atTime]; exact hred.route_ok gw eq, hred.answer, rerouted,
                          keeps6, by simp [qrRest, hinv.heldNone]⟩
                      below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl
                      time_ok := Or.inr rfl, keepsSix := trivial, inv := hred.inv, no_stale := hred.no_stale
                      routes6 := keeps6
                      sent4_eq := rfl, errors6_eq := rfl }, fun _ member => (List.mem_filter.mp member).1⟩ }⟩
              · have hrun_oth : v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
                  rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                    hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                    hkind_op, hcode_op, hb3_eval, hcond8_f, hk5, r_mut, hfree]
                have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none :=
                  (hheld_post.resolve_left (fun hn => hn hacc1)).2
                obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
                  specDest_choice c e4 e6 g4 g6 (wire unit1.val) hwf1.1 (castOf sl.cast) haddr1 d_m hdm
                obtain ⟨act, hans⟩ := answer4_reassembled_other_routed hinv.cfgOk q t sl unit1 h1 hdst1 ac hbc1 hmc1
                  hac_not hac_acq h8 kind code hbt0 hbt1 d_m hdm hdm_pay hcond8 hk5 spec_c hspec_c hown_c hdst_c
                exact hcomp4_icmp act hp1v hacc1 hri_none hans hrun_oth
      · have hp1_ne : v4Protocol (wire unit1.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr1, e]; rfl))
        exact hcomp4_none (hheld_post.resolve_right (fun h => hp1_ne h.1)) (by
          rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            hot, bind_ok, hicmp_n, hp1, r_mut, hfree])

#print axioms V4ReassembledWholeRouted.silent
#print axioms v4_reassembled_routed

end StackGlue.Poll
