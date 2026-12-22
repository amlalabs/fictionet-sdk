import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Gather
import StackProofs.Top.Glue.PollNativeRoutedLiftRefusedV6

/-! The upper layer's answer to a held IPv6 reassembly, on the routed relation:
released, taken, or refused, with the actual ICMPv6 error. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Close a routed run whose native clock reached `t`, ageing the model once
when the native clock moved ahead of its last age. -/
theorem ipNativeRouted_close
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l es : List IpNativeRoutedEv} {h xs : List IpEv}
    {st0 st : IpEvolvedState} {t : Nat}
    (before : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (sound : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (addrs4 : st.addrs4 = e4) (routes4 : st.routes4 = r4) (routes6 : st.routes6 = r6)
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ es) st)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm)
    (clean : IpNativeStaticRoutes6Clean r6 st.q.paths)
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
    (reached : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ s.host.now.val)
    (atTime : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (sync : (st.q.aged = s.host.now.val ∧ s.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s.host.now.val = t) :
    ∃ es', IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es') (h ++ xs) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es' ∧ OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es' t t := by
  have mtu : c.mtu = c₀.mtu := by rw [cfgBase]
  have anyStart {es : List IpNativeRoutedEv} {last : IpEvolvedState}
      (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ es) last) :
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) last :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  rcases sync with ⟨aged, now_eq⟩ | now_t
  · exact ⟨es, ⟨c, e4, e6, r4, r6, st, {
      cfgBase := cfgBase, addrs4Eq := addrs4, routes4Eq := routes4, routes6Eq := routes6
      runs := runs, inv := inv, clean6 := clean, v6_entries := entries, kept := kept, now_eq := now_eq, aged := aged }⟩,
      atTime, ipNativeRouted_onTime_of_runs before sound (anyStart runs) inv.heldNone
        (fun f mem => by rw [← mtu]; exact inv.owedWire f mem) atTime⟩
  · obtain ⟨k4, k6, qa, step, invA, shape⟩ := inv.age_step s.host.now.val inv.agedLe le_rfl
    have host : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [addrs4]; exact hostsOfConfig_now cfgBase inv.six (inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 cfgBase))) inv.loopback inv.timeout4
    let age : IpNativeRoutedEv := .evolved (.normal (.age s.host.now.val k4 k6))
    have runsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ (es ++ [age])) { st with q := qa } := by
      rw [← List.append_assoc]
      refine runs.snoc ⟨⟨id, qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
      change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qa
      rw [host]; exact step
    have atA : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [age]) := by
      intro x mem time when
      rcases List.mem_append.mp mem with old | last
      · exact atTime x old time when
      · rw [List.mem_singleton.mp last] at when
        exact (Option.some.inj when).symm.trans now_t
    have keptA : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ (es ++ [age])) (h ++ xs) := by
      have again := kept_native_routed_append (xs := []) (es := [age]) (h := h ++ xs)
        (by rw [List.append_assoc]; exact anyStart runsA) kept rfl rfl .nil .nil
      simpa only [List.append_assoc, List.append_nil] using again
    have nowA : s.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [age])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some _ _ s.host.now.val rfl]
      exact (Nat.max_eq_right reached).symm
    exact ⟨es ++ [age], ⟨c, e4, e6, r4, r6, { st with q := qa }, {
      cfgBase := cfgBase, addrs4Eq := addrs4, routes4Eq := routes4, routes6Eq := routes6
      runs := runsA, inv := invA, clean6 := clean.of_same_routes (by rw [shape])
      v6_entries := by rw [shape]; exact entries, kept := keptA, now_eq := nowA, aged := by rw [shape] }⟩,
      atA, ipNativeRouted_onTime_of_runs before sound (anyStart runsA) invA.heldNone
        (fun f mem => by rw [← mtu]; exact invA.owedWire f mem) atA⟩

private theorem routed_held_refused_error (s : StackDriven.IpState R MB)
    (pr : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    (ipTakes R MB).held_refused s (.Neither (.Upward (.Error pr e))) = ok none := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    (ipMem R MB) s (.Neither (.Upward (.Error pr e))) = ok none
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
  simp only [refusal_of, bind_ok]

private theorem routed_held_refused_transport (s : StackDriven.IpState R MB)
    (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (ipTakes R MB).held_refused s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol) ∧
    (ipTakes R MB).held_refused s (.Refused ⟨dg⟩) = ok (some .Port) := by
  constructor
  · change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
      (ipMem R MB) s (.Neither (.Upward (.Transport pr dg))) = ok (some .Protocol)
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    simp only [refusal_of, bind_ok]; rfl
  · change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
      (ipMem R MB) s (.Refused ⟨dg⟩) = ok (some .Port)
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
    simp only [refusal_of, bind_ok]; rfl

/-- What completing the held reassembly shows: one record up, at the native
clock, and the model state once the key is gone. It is a step of the host that
accepted the packet. -/
theorem RoutedV6Held.completes
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {wide : HostConfig}
    (held : RoutedV6Held c e4 e6 r4 r6 g4 g6 s q wide) (H : Whole.Hosts) (t : Nat) :
    ∃ ev up,
      TakenStep wide (hostOf c e4 e6 g4 g6) ipChoices q ev
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ held.k)), held := none } ∧
      (Whole.whole H ipChoices).below ev = [] ∧ (Whole.whole H ipChoices).above ev = [] ∧
      (Whole.whole H ipChoices).up ev = [up] ∧ (Whole.whole H ipChoices).down ev = [] ∧
      ((Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some t) ∧
      ReadUp6 held.u up ∧
      ∀ pr dg, held.u = .Upward (.Transport pr dg) →
        wire dg.packet.val = wire held.unit.val ∧ dg.link = held.cast ∧
        (∃ pr pos, Accepted6 wide (wire held.unit.val) pr pos) ∧ limit6 (wire held.unit.val) ≤ U32.max := by
  rcases held.outcome with ⟨pr, record, recv, other, read, transport⟩ | ⟨pos, out, pr, x, accepted, recv, read, answer, _⟩
  · refine ⟨.completeReasm6 held.k (wire held.unit.val) (castOf held.cast != .unicast) (.transport pr record),
      .upward (.transport pr record),
      ⟨held.r, held.n, held.z, held.body, held.code, held.memQ, held.kV6, held.notAbandoned, held.notTooLong,
        held.finished, held.reasmBody, held.reasmEcn, held.fullEq, held.linkEq, recv, other, by simp [held.heldEq]⟩,
      rfl, rfl, rfl, rfl, Or.inl rfl, read, fun pr' dg up => ?_⟩
    obtain ⟨packet, link, limit⟩ := transport pr' dg up
    obtain ⟨pos, accepted, _⟩ := recv
    exact ⟨packet, link, ⟨pr, pos, accepted⟩, limit⟩
  · have shown : out ≠ .none := by
      rintro rfl
      cases up : held.u with
      | ProbeDue _ _ => rw [up] at read; exact read
      | Upward record => rw [up] at read; cases record <;> exact read
    refine ⟨.completeReasmIcmp6 t held.k (wire held.unit.val) (castOf held.cast != .unicast) out (.toUpperLayer pr x) [],
      .upward out,
      ⟨held.r, held.n, held.z, held.body, held.code, held.memQ, held.kV6, held.notAbandoned, held.notTooLong,
        held.finished, held.reasmBody, held.reasmEcn, held.fullEq, held.linkEq, recv, pos, q.paths, q.sent6Frag,
        accepted, answer q t q.paths q.sent6 q.sent6Frag, by simp [held.heldEq]⟩,
      rfl, rfl, ?_, rfl, Or.inr rfl, read, fun pr' dg up => ?_⟩
    · cases out with
      | none => exact absurd rfl shown
      | transport _ _ | error _ _ => rfl
    · rw [up] at read
      cases out with
      | none | error _ _ => exact False.elim read
      | transport _ _ => cases recv

/-- Holding a completed reassembly misses no deadline: its own completion
could still follow at the same time. -/
theorem ipNativeRouted_held_onTime
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l es : List IpNativeRoutedEv} {st0 st : IpEvolvedState} {t : Nat}
    (before : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (sound : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st)
    (mtu : c.mtu = c₀.mtu) (host : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6)
    (held : RoutedV6Held c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let H : Whole.Hosts := .fixed (hostOf c e4 e6 st.groups4 st.groups6)
  obtain ⟨ev, _, step, showsBelow, showsAbove, showsUp, _, time, _, _⟩ := held.completes H t
  let done : IpNativeRoutedEv := .evolved (.normal ev)
  obtain ⟨free, released⟩ := reasm_release_spec (ipMem R MB) held.rCfg s.reasm
    (st.q.reasm.filter (fun e => decide (e.1 ≠ held.k))) held.idx held.k held.heldInv
  have inv := held.inv_on_free free released.inv released.count_eq released.data_max_eq released.holding_count
  have runs1 := runs.snoc (e := done) (q' := { st with q := { st.q with
      reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ held.k)), held := none } })
    ⟨⟨(Whole.not_setsHost_of_above_nil showsAbove), _, (Whole.hostStep_iff (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) showsBelow showsAbove)).2 (by
      change Whole.Step (st.hostConfig c₀) ipChoices st.q ev _
      rw [host]; exact takenStep_self.1 step), rfl⟩, IpEvolvedEv.noEnd4 (endsReasm4_of_up showsUp)⟩
  have last : r.At t [done] := by
    intro x mem tx when
    rw [List.mem_singleton.mp mem] at when
    rcases time with untimed | now_t
    · rw [show r.time done = none from untimed] at when; cases when
    · exact (Option.some.inj ((show r.time done = some t from now_t).symm.trans when)).symm
  have whole : OnTime r l (es ++ [done]) t t := by
    rw [List.append_assoc] at runs1
    refine ipNativeRouted_onTime_of_runs before sound runs1 rfl (fun f mem => by rw [← mtu]; exact inv.owedWire f mem) ?_
    intro x mem tx when
    rcases List.mem_append.mp mem with old | new
    · exact timed x old tx when
    · exact last x new tx when
  intro recoverable
  obtain ⟨ext, own, from_, finished⟩ := whole recoverable
  refine ⟨done :: ext, ?_, ?_, by simpa [List.append_assoc] using finished⟩
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨showsBelow, showsAbove⟩
    · exact own x rest
  · intro x mem tx when
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (last _ (List.mem_singleton_self _) tx when).ge
    · exact from_ x rest tx when

/-- A held IPv6 reassembly released, taken or refused on the live routed
relation. A transport refusal sends the actual ICMPv6 error. -/
theorem ipNativeRouted_heldThen_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (addrs4 : st.addrs4 = e4) (routes4 : st.routes4 = r4) (routes6 : st.routes6 = r6)
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l st)
    (clean : IpNativeStaticRoutes6Clean r6 st.q.paths)
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (now_eq : s.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l)
    (reached : callTime now ≤ s.host.now.val)
    (held : RoutedV6Held c e4 e6 r4 r6 st.groups4 st.groups6 s st.q) :
    HeldThen (ipTakes R MB) (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now := by
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := s.host.now.val
  have anyStart {l : List IpNativeRoutedEv} {last : IpEvolvedState}
      (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l last) :
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l last :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have clock : r.clock l now = t := by
    change max (callTime now) (r.latest l) = t
    rw [← now_eq]; exact Nat.max_eq_right reached
  obtain ⟨free, released⟩ := reasm_release_spec mem held.rCfg s.reasm
    (st.q.reasm.filter (fun e => decide (e.1 ≠ held.k))) held.idx held.k held.heldInv
  let q1 : Whole.State := { st.q with reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ held.k)), held := none }
  let s1 : StackDriven.IpState R MB := { s with reasm := free }
  have inv1 : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 :=
    held.inv_on_free free released.inv released.count_eq released.data_max_eq released.holding_count
  have config {x : Whole.State} (six : x.six = st.q.six) (loopback : x.loopback = st.q.loopback := by rfl)
      (timeout : x.timeout4 = st.q.timeout4 := by rfl) (gateway : x.gateway4 = st.q.gateway4 := by rfl) :
      ({ st with q := x } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    refine (IpEvolvedState.hostConfig_of_now (q := q1) six loopback timeout gateway).trans ?_
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [addrs4]; exact hostsOfConfig_now cfgBase inv1.six (inv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 cfgBase))) inv1.loopback inv1.timeout4
  have sound : ∀ k0 r0, (k0, r0) ∈ st.q.reasm → (¬ ∃ n z, Finished r0 n z) → IpLayerRuns.Sound r0 := by
    intro k0 r0 mem open_
    by_cases same : k0 = held.k
    · subst same
      have := pairwise_unique_val (ipNativeRoutedRuns_specInv (anyStart runs)).1 mem held.memQ
      subst this; exact False.elim (open_ ⟨held.n, held.z, held.finished⟩)
    · exact inv1.sound k0 r0 (List.mem_filter.mpr ⟨mem, decide_eq_true same⟩)
  obtain ⟨slots, _, slices⟩ := held.heldInv.wf.memSlices
  obtain ⟨inside, version, slotCast⟩ := held.slotV6 slots slices.slots_ref
  obtain ⟨_, slotRead⟩ := reasm_slot_spec mem s.reasm held.idx held.heldInv.wf held.idxLt slots slices.slots_ref
  have below : held.idx < s.reasm.count := held.idxLt
  have unitRead : reasm.Reassembly.unit mem s.reasm held.idx = ok held.unit := held.unitOk
  have taken : (ipTakes R MB).held s = ok (some held.u) := by
    have under : ¬ (held.idx ≥ s.reasm.count) := Nat.not_le.mpr held.idxLt
    obtain ⟨sl, slRead, slEq⟩ := ok_of_spec (Slice.index_usize_spec slots held.idx (by simpa [Slice.length] using inside))
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s = _
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
    rw [held.holdingEq]; simp only [under, ↓reduceIte, unitRead, bind_ok]
    rw [slices.slots_ref, bind_ok, slRead, bind_ok, bind_ok, slEq, version, slotCast]; exact held.heldOk
  have drop : (ipTakes R MB).HoldsInst.release s now none = ok s1 := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [held.holdingEq]; simp only [below, ↓reduceIte, slotRead, bind_ok, unitRead, released.ok_eq]; rfl
  have quiet : (ipTakes R MB).HoldsInst.release s now (some none) = ok s1 := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [held.holdingEq]; simp only [below, ↓reduceIte, slotRead, bind_ok, unitRead, released.ok_eq]; rfl
  have close {sF : StackDriven.IpState R MB} {qF : Whole.State} {es : List IpNativeRoutedEv} {xs : List IpEv}
      (runs' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ es) { st with q := qF })
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 sF qF) (nowF : sF.host.now.val = t)
      (reasm : qF.reasm = q1.reasm) (paths : qF.paths.routes = st.q.paths.routes)
      (kept' : Kept r RfcFormIpReading.ipReading (l ++ es) (h ++ xs)) (timed : r.At t es) :
      ∃ es', IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor sF (l ++ es') (h ++ xs) ∧
        r.At (r.clock l now) es' ∧ OnTime r l es' (r.clock l now) (r.clock l now) := by
    rw [clock]
    refine ipNativeRouted_close (st := { st with q := qF }) (anyStart runs) sound cfgBase addrs4 routes4 routes6 runs' inv
      (by rw [reasm]; exact held.reasm6Inv) (clean.of_same_routes paths) kept' ?_ timed (Or.inr nowF)
    rw [nowF, IpLayerTop.latest_append, ← now_eq]
    exact Nat.max_le.mpr ⟨le_rfl, latest_le_of_at r t es timed⟩
  let H : Whole.Hosts := .fixed (hostOf c e4 e6 st.groups4 st.groups6)
  obtain ⟨ev, up, step, showsBelow, showsAbove, showsUp, showsDown, timed, read, transport⟩ := held.completes H t
  let done : IpNativeRoutedEv := .evolved (.normal ev)
  have runs1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [done]) { st with q := q1 } := by
    refine runs.snoc ⟨⟨(Whole.not_setsHost_of_above_nil showsAbove), q1, (Whole.hostStep_iff (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) showsBelow showsAbove)).2 ?_, rfl⟩, IpEvolvedEv.noEnd4 (endsReasm4_of_up showsUp)⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q ev q1
    rw [config (x := st.q) rfl]; exact takenStep_self.1 step
  have kept1 : Kept r RfcFormIpReading.ipReading (l ++ [done]) (h ++ [.up (.record held.u)]) := by
    refine kept_native_routed_append (anyStart runs1) kept ?_ ?_ ?_ ?_
    · rw [List.flatMap_singleton]; exact showsBelow
    · rw [List.flatMap_singleton]; exact showsAbove
    · rw [List.flatMap_singleton]
      change List.Forall₂ _ [_] ((Whole.whole H ipChoices).up ev)
      rw [showsUp]; exact .cons (readUp6_to_reading held.u up read) .nil
    · rw [List.flatMap_singleton]
      change List.Forall₂ _ [] ((Whole.whole H ipChoices).down ev)
      rw [showsDown]; exact .nil
  have at1 : r.At t [done] := by
    intro x mem time when
    rw [List.mem_singleton.mp mem] at when
    rcases timed with untimed | now_t
    · rw [show r.time done = none from untimed] at when; cases when
    · exact (Option.some.inj ((show r.time done = some t from now_t).symm.trans when)).symm
  have at2 {next : IpNativeRoutedEv} (second : r.time next = none ∨ r.time next = some t) : r.At t [done, next] := by
    intro x mem time when
    rcases List.mem_cons.mp mem with rfl | last
    · exact at1 _ (List.mem_singleton_self _) time when
    · rw [List.mem_singleton.mp last] at when
      rcases second with untimed | now_t
      · rw [untimed] at when; cases when
      · exact (Option.some.inj (now_t.symm.trans when)).symm
  constructor
  · let gone : IpNativeRoutedEv := .evolved (.normal (.releaseHeld t held.k))
    have runsD : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ [gone]) { st with q := q1 } := by
      refine runs.snoc ⟨⟨id, q1, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
      change Whole.Step (st.hostConfig c₀) ipChoices st.q _ q1
      rw [config (x := st.q) rfl]
      exact ⟨held.heldEq, held.r, held.n, held.z, st.q.paths, st.q.pmtu4, held.memQ, held.finished,
        by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], rfl⟩
    obtain ⟨es, related⟩ := close (xs := [.released]) runsD inv1 rfl rfl rfl
      (kept_native_routed_append (anyStart runsD) kept rfl rfl .nil .nil)
      (fun x mem time when => by rw [List.mem_singleton.mp mem] at when; exact (Option.some.inj when).symm)
    exact ⟨s1, es, drop, related⟩
  · refine ⟨some held.u, taken, fun x same => ?_⟩
    obtain rfl : held.u = x := Option.some.inj same
    constructor
    · obtain ⟨es, related⟩ := close runs1 inv1 rfl rfl rfl kept1 at1
      exact ⟨s1, es, drop, related⟩
    · intro why back
      have refusing (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused)
          (isTransport : held.u = .Upward (.Transport pr dg))
          (above : tookAbove RfcFormIpReading.ipReading (h ++ [.up (.record held.u)]) [.above (.refusal why)] =
            [.handBack (wire dg.packet.val) (castOf dg.link) (match which with | .Protocol => .noTransport | .Port => .noPort)]) :
          ∃ s'' es', (ipTakes R MB).HoldsInst.release s now (some (some which)) = ok s'' ∧
            IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.up (.record held.u), .above (.refusal why)]) ∧
            r.At (r.clock l now) es' ∧ OnTime r l es' (r.clock l now) (r.clock l now) := by
        obtain ⟨packet, link, accepted, limit⟩ := transport pr dg isTransport
        obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
        have effNow : eff = s.host.now := UScalar.eq_of_val_eq (by
          rw [tick.eff_val]; exact Nat.max_eq_left reached)
        obtain ⟨host', owe, sg6, refused, selected, handBack, inv2, now2⟩ :=
          native_v6_refused_routed inv1 s.host.now rfl held.cast held.unit which accepted limit
        let s2 : StackDriven.IpState R MB := { s1 with host := host' }
        let q2 : Whole.State := { q1.owe q1.paths owe with errors6 := q1.errors6 ++ (owe.map (fun _ => t)).toList }
        have native : (ipTakes R MB).HoldsInst.release s now (some (some which)) = ok s2 := by
          change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) = _
          unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          rw [held.holdingEq]
          simp only [below, ↓reduceIte, slotRead, bind_ok, unitRead, version, slotCast, tick.run, tick.host_eq, effNow]
          change (do let h' ← v6.refused mem s.host s.host.now held.cast held.unit which
                     let rx ← reasm.Reassembly.release mem s.reasm
                     ok { s with host := h', reasm := rx }) = _
          rw [show v6.refused mem s.host s.host.now held.cast held.unit which = ok host' from refused, bind_tc_ok,
            released.ok_eq, bind_tc_ok]
        let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
        let back6 : Whole.Ev := .handBack6 t (wire held.unit.val) (castOf held.cast) hb owe
        let next : IpNativeRoutedEv := .evolved (.routed back6 t none sg6)
        have runs2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
            (l ++ [done, next]) { st with q := q2 } := by
          rw [show l ++ [done, next] = (l ++ [done]) ++ [next] by simp]
          refine runs1.snoc ?_
          refine ⟨⟨by simp [back6, Whole.Ev.SetsHost], by simp [back6, Whole.Ev.Reconfig], Or.inr rfl, (fun _ none => by cases none), ?_, q2, ?_, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
          · intro gw chosen
            change ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst t (some gw.bv)
            rw [routes6]; exact selected gw chosen
          · rw [config (x := q1) rfl]; cases which <;> exact handBack
        have kept2 : Kept r RfcFormIpReading.ipReading (l ++ [done, next])
            (h ++ [.up (.record held.u), .above (.refusal why)]) := by
          rw [show l ++ [done, next] = (l ++ [done]) ++ [next] by simp] at runs2 ⊢
          rw [show h ++ [.up (.record held.u), .above (.refusal why)] =
            (h ++ [.up (.record held.u)]) ++ [.above (.refusal why)] by simp]
          refine kept_native_routed_append (anyStart runs2) kept1 rfl ?_ .nil .nil
          rw [above, packet, link]; cases which <;> rfl
        obtain ⟨es, related⟩ := close runs2 inv2 (by rw [show s2.host = host' from rfl, now2]) rfl rfl kept2 (at2 (Or.inr rfl))
        exact ⟨s2, es, native, related⟩
      rcases back with rfl | ⟨pr, dg, isTransport, rfl⟩
      · cases record : held.u with
        | ProbeDue _ _ => rw [record] at read; cases up with | upward out => (cases out <;> exact False.elim read) | _ => exact False.elim read
        | Upward upper =>
          cases upper with
          | Error pr e =>
            let next : IpNativeRoutedEv := .evolved (.normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf e)))
            have runs2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
                (l ++ [done, next]) { st with q := q1 } := by
              rw [show l ++ [done, next] = (l ++ [done]) ++ [next] by simp]
              exact runs1.snoc ⟨⟨id, q1, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 rfl, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
            have kept2 : Kept r RfcFormIpReading.ipReading (l ++ [done, next])
                (h ++ [.up (.record held.u), .above (.refusal (.Neither held.u))]) := by
              rw [show l ++ [done, next] = (l ++ [done]) ++ [next] by simp] at runs2 ⊢
              rw [show h ++ [.up (.record held.u), .above (.refusal (.Neither held.u))] =
                (h ++ [.up (.record held.u)]) ++ [.above (.refusal (.Neither held.u))] by simp]
              refine kept_native_routed_append (anyStart runs2) kept1 rfl ?_ .nil .nil
              rw [record]; rfl
            obtain ⟨es, related⟩ := close runs2 inv1 rfl rfl rfl kept2 (at2 (Or.inl rfl))
            rw [record] at related
            exact ⟨none, routed_held_refused_error s pr e, s1, es, quiet, related⟩
          | Transport pr dg =>
            obtain ⟨s2, es, native, related⟩ := refusing pr dg .Protocol record
              (by rw [record]; simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            rw [record] at related
            exact ⟨some .Protocol, (routed_held_refused_transport s pr dg).1, s2, es, native, related⟩
      · obtain ⟨s2, es, native, related⟩ := refusing pr dg .Port isTransport
          (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        exact ⟨some .Port, (routed_held_refused_transport s pr dg).2, s2, es, native, related⟩

#print axioms ipNativeRouted_close
#print axioms ipNativeRouted_held_onTime
#print axioms ipNativeRouted_heldThen_v6

end StackGlue.Poll
