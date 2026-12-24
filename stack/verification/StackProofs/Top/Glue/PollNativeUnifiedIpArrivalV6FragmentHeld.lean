import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6FragmentClose
import StackProofs.Top.Glue.PollAnyIpV6ArrivalGather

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

/-- A step of the host that accepted a packet, at the clock at which the routes take its address in. -/
private theorem held_step {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {st : IpEvolvedState} {q' : Whole.State}
    {ev : Whole.Ev} {t : U64} {address : Option U128}
    (host : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6)
    (taken : TakenAt6 st (hostOf c e4 e6 st.groups4 st.groups6) e6 t address)
    (aged : address.isSome = true → st.q.aged = t.val) (ordinary : ¬ ev.Reconfig)
    (step : TakenStep (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) { v6 := address })
      (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q')
    (other : endsReasm4 ev = false := by rfl)
    (quiet : ¬ ev.SetsHost := by not_sets_host) :
    IpNativeRoutedStep c₀ st (arrivalEv6 ev t address none) { st with q := q' } := by
  cases address with
  | none =>
    rw [hostConfigTaking_none, takenStep_self] at step
    refine ⟨(IpEvolvedStep.normal quiet q' ordinary ?_), IpEvolvedEv.noEnd4 other⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q ev q'
    rw [host]; exact step
  | some d =>
    have plain (cfg : HostConfig) : hostConfigWithStatic cfg none none = cfg := by simp [hostConfigWithStatic]
    exact arrivalEv6_step (st := st) (q := st.q) host ordinary (.inl (aged rfl).symm) (fun no => absurd rfl no)
      taken.takes (fun _ none => by cases none) (by rw [plain, plain]; exact step) other quiet

/-- Releasing a held IPv6 reassembly exposes the exact relative native run
for any target relation `Rel`. -/
theorem routed_v6_fragment_heldThen_on
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix}
    {Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s real : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (shadow : withShadowSix real e6 = s)
    (cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (addrs4 : st.addrs4 = e4) (routes6 : st.routes6 = r6)
    (clock : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = s.host.now.val)
    (reached : callTime now ≤ s.host.now.val)
    {address : Option U128} (takenHere : TakenAt6 st (hostOf c e4 e6 st.groups4 st.groups6) e6 s.host.now address)
    (agedHere : address.isSome = true → st.q.aged = s.host.now.val)
    (held : RoutedV6Held c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
      (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) { v6 := address }))
    (close : ∀ {sF : StackDriven.IpState R MB} {qF : Whole.State} {es : List IpNativeRoutedEv}
      {xs : List IpEv} {answer : Option (Option Refused)},
      (ipTakes R MB).HoldsInst.release s now answer = ok sF →
      Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := qF } →
      UnifiedFragmentSuffix c₀ h xs es →
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 sF qF → sF.host.now.val = s.host.now.val →
      redirOf sF.host = redirOf s.host →
      qF.reasm = st.q.reasm.filter (fun e => decide (e.1 ≠ held.k)) →
      qF.paths.routes = st.q.paths.routes →
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At s.host.now.val es →
      ∃ s' es', (ipTakes R MB).HoldsInst.release real now answer = ok s' ∧
        Rel s' (l ++ es') (h ++ xs) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At s.host.now.val es' ∧
        OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es' s.host.now.val s.host.now.val) :
    HeldThen (ipTakes R MB) (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp Rel real l h now := by
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := s.host.now.val
  have initial : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) [] st := .nil rfl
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
  let H : Whole.Hosts := .fixed (hostOf c e4 e6 st.groups4 st.groups6)
  obtain ⟨ev, up, step, showsBelow, showsAbove, showsUp, showsDown, timed, read, transport⟩ := held.completes H t
  have ordinary := Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) showsBelow showsAbove
  have other : endsReasm4 ev = false := endsReasm4_of_up showsUp
  have quietHost : ¬ ev.SetsHost := Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) showsAbove
  let done : IpNativeRoutedEv := arrivalEv6 ev s.host.now address none
  replace showsBelow : ipNativeRoutedBelow c₀ done = [] := (arrivalEv6_below ..).trans showsBelow
  replace showsAbove : ipNativeRoutedAbove c₀ done = [] := (arrivalEv6_above ..).trans showsAbove
  replace showsUp : ipNativeRoutedUp c₀ done = [up] := (arrivalEv6_up ..).trans showsUp
  replace showsDown : ipNativeRoutedDown c₀ done = [] := (arrivalEv6_down ..).trans showsDown
  replace timed : r.time done = none ∨ r.time done = some t :=
    timed.imp (arrivalEv6_time ..).trans (arrivalEv6_time ..).trans
  have runs1 : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) [done] { st with q := q1 } :=
    initial.snoc (held_step (config (x := st.q) rfl) takenHere agedHere ordinary step other quietHost)
  have doneSix : done.PreservesSix := arrivalEv6_preservesSix ordinary _ _ _
  have obs1 : UnifiedFragmentSuffix c₀ h [.up (.record held.u)] [done] := by
    refine ⟨fun e member => by obtain rfl := List.mem_singleton.mp member; exact doneSix, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_singleton]; exact showsBelow
    · rw [List.flatMap_singleton]; exact showsAbove
    · rw [List.flatMap_singleton]
      rw [showsUp]; exact .cons (readUp6_to_reading held.u up read) .nil
    · rw [List.flatMap_singleton]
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
  have finish {sF : StackDriven.IpState R MB} {qF : Whole.State} {es : List IpNativeRoutedEv} {xs : List IpEv}
      {answer : Option (Option Refused)}
      (native : (ipTakes R MB).HoldsInst.release s now answer = ok sF)
      (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := qF })
      (obs : UnifiedFragmentSuffix c₀ h xs es) (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 sF qF)
      (nowF : sF.host.now.val = t) (redirect : redirOf sF.host = redirOf s.host)
      (reasm : qF.reasm = q1.reasm) (paths : qF.paths.routes = st.q.paths.routes)
      (timed : r.At t es) :
      ∃ s' es', (ipTakes R MB).HoldsInst.release real now answer = ok s' ∧
        Rel s' (l ++ es') (h ++ xs) ∧
        r.At (r.clock l now) es' ∧ OnTime r l es' (r.clock l now) (r.clock l now) := by
    rw [clock]
    exact close native runs obs inv nowF redirect reasm paths timed
  have extend {next : IpNativeRoutedEv} {xs : List IpEv}
      (six : next.PreservesSix)
      (below : ipNativeRoutedBelow c₀ next = [])
      (above : ipNativeRoutedAbove c₀ next = tookAbove RfcFormIpReading.ipReading (h ++ [.up (.record held.u)]) xs)
      (noInput : tookBelow RfcFormIpReading.ipReading (h ++ [.up (.record held.u)]) xs = [])
      (noUp : ups xs = []) (noDown : downs xs = [])
      (up : ipNativeRoutedUp c₀ next = []) (down : ipNativeRoutedDown c₀ next = []) :
      UnifiedFragmentSuffix c₀ h ([.up (.record held.u)] ++ xs) ([done] ++ [next]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e member
      rcases List.mem_append.mp member with member | member
      · exact obs1.six e member
      · obtain rfl := List.mem_singleton.mp member
        exact six
    · rw [List.flatMap_append, obs1.below, tookBelow_append, List.flatMap_singleton, below, noInput]
    · rw [List.flatMap_append, obs1.above, tookAbove_append, List.flatMap_singleton, above]
    · have empty : [next].flatMap (ipNativeRoutedUp c₀) = [] := by rw [List.flatMap_singleton, up]
      rw [List.flatMap_append, empty, List.append_nil, ups_append, noUp, List.append_nil]
      exact obs1.up
    · have empty : [next].flatMap (ipNativeRoutedDown c₀) = [] := by rw [List.flatMap_singleton, down]
      rw [List.flatMap_append, empty, List.append_nil, downs_append, noDown, List.append_nil]
      exact obs1.down
  constructor
  · let gone : IpNativeRoutedEv := .evolved (.normal (.releaseHeld t held.k))
    have runsD : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) [gone] { st with q := q1 } := by
      refine initial.snoc ⟨(IpEvolvedStep.normal id q1 (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
      change Whole.Step (st.hostConfig c₀) ipChoices st.q _ q1
      rw [config (x := st.q) rfl]
      exact ⟨held.heldEq, held.r, held.n, held.z, st.q.paths, st.q.pmtu4, held.memQ, held.finished,
        by simp [RfcFormIpReading.ipHostChoices], by simp [RfcFormIpReading.ipHostChoices], rfl⟩
    have invObs : UnifiedFragmentSuffix c₀ h [.released] [gone] :=
        ⟨fun e member => by obtain rfl := List.mem_singleton.mp member; simp [gone, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig],
          rfl, rfl, .nil, .nil⟩
    have atGone : r.At t [gone] := fun x mem time when => by
      rw [List.mem_singleton.mp mem] at when
      exact (Option.some.inj when).symm
    exact finish drop runsD invObs inv1 rfl rfl rfl rfl atGone
  · have actual : (ipTakes R MB).held real = ok (some held.u) :=
      sixLim_transport_read (fun ip x limits => ip_takes_held_sixLim mem ip x limits)
        (by rw [shadow]; exact taken)
    refine ⟨some held.u, actual, fun x same => ?_⟩
    obtain rfl : held.u = x := Option.some.inj same
    constructor
    · exact finish drop runs1 obs1 inv1 rfl rfl rfl rfl at1
    · intro why back
      have refusing (pr : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused)
          (isTransport : held.u = .Upward (.Transport pr dg))
          (above : tookAbove RfcFormIpReading.ipReading (h ++ [.up (.record held.u)]) [.above (.refusal why)] =
            [.handBack (wire dg.packet.val) (castOf dg.link) (match which with | .Protocol => .noTransport | .Port => .noPort)]) :
          ∃ s'' es', (ipTakes R MB).HoldsInst.release real now (some (some which)) = ok s'' ∧
            Rel s'' (l ++ es') (h ++ [.up (.record held.u), .above (.refusal why)]) ∧
            r.At (r.clock l now) es' ∧ OnTime r l es' (r.clock l now) (r.clock l now) := by
        obtain ⟨packet, link, accepted, limit⟩ := transport pr dg isTransport
        obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
        have effNow : eff = s.host.now := UScalar.eq_of_val_eq (by
          rw [tick.eff_val]; exact Nat.max_eq_left reached)
        obtain ⟨host', owe, sg6, refused, selected, handBack, inv2, now2, redirect⟩ :=
          native_v6_refused_routed_taking takenHere.fits inv1 s.host.now rfl held.cast held.unit which accepted limit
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
        let next : IpNativeRoutedEv := arrivalEv6 back6 s.host.now address sg6
        have runs2 : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀)
            [done, next] { st with q := q2 } := by
          refine runs1.snoc (arrivalEv6_step (st := st) (q := q1) (config (x := q1) rfl)
            (by simp [back6, Whole.Ev.Reconfig]) (.inr rfl) (fun _ => rfl) takenHere.takes ?_ ?_)
          · intro gw chosen
            rw [routes6]; exact selected gw chosen
          · cases which <;> exact handBack
        have shows : ipNativeRoutedAbove c₀ next =
            tookAbove RfcFormIpReading.ipReading (h ++ [.up (.record held.u)]) [.above (.refusal why)] := by
          rw [above, packet, link]
          refine (arrivalEv6_above ..).trans ?_
          cases which <;> rfl
        have obs := extend (next := next) (xs := [.above (.refusal why)])
          (arrivalEv6_preservesSix (by simp [back6, Whole.Ev.Reconfig]) _ _ _)
          ((arrivalEv6_below ..).trans rfl) shows rfl rfl rfl ((arrivalEv6_up ..).trans rfl) ((arrivalEv6_down ..).trans rfl)
        exact finish native runs2 obs inv2 (by change host'.now.val = t; rw [now2])
          redirect rfl rfl (at2 (Or.inr ((arrivalEv6_time ..).trans rfl)))
      rcases back with rfl | ⟨pr, dg, isTransport, rfl⟩
      · cases record : held.u with
        | ProbeDue _ _ => rw [record] at read; cases up with | upward out => (cases out <;> exact False.elim read) | _ => exact False.elim read
        | Upward upper =>
          cases upper with
          | Error pr e =>
            let next : IpNativeRoutedEv := .evolved (.normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf e)))
            have runs2 : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀)
                [done, next] { st with q := q1 } :=
              runs1.snoc ⟨(IpEvolvedStep.normal id q1 (by simp [Whole.Ev.Reconfig]) rfl), IpEvolvedEv.noEnd4 rfl⟩
            have shows : ipNativeRoutedAbove c₀ next =
                tookAbove RfcFormIpReading.ipReading (h ++ [.up (.record held.u)])
                  [.above (.refusal (.Neither held.u))] := by rw [record]; rfl
            have obs := extend (next := next) (xs := [.above (.refusal (.Neither held.u))])
              (by simp [next, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig])
              rfl shows rfl rfl rfl rfl rfl
            obtain ⟨s2, es, native, related⟩ :=
              finish quiet runs2 obs inv1 rfl rfl rfl rfl (at2 (Or.inl rfl))
            rw [record] at related
            exact ⟨none, routed_held_refused_error real pr e, s2, es, native, related⟩
          | Transport pr dg =>
            obtain ⟨s2, es, native, related⟩ := refusing pr dg .Protocol record
              (by rw [record]; simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            rw [record] at related
            exact ⟨some .Protocol, (routed_held_refused_transport real pr dg).1, s2, es, native, related⟩
      · obtain ⟨s2, es, native, related⟩ := refusing pr dg .Port isTransport
          (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        exact ⟨some .Port, (routed_held_refused_transport real pr dg).2, s2, es, native, related⟩

/-- Releasing a held IPv6 reassembly exposes the exact relative native run.
The closure supplies the history and resumes the reached capacity-bearing cursor. -/
theorem routed_v6_fragment_heldThen
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s real : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (shadow : withShadowSix real e6 = s)
    (cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 })
    (addrs4 : st.addrs4 = e4) (routes6 : st.routes6 = r6)
    (clock : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = s.host.now.val)
    (reached : callTime now ≤ s.host.now.val)
    {address : Option U128} (takenHere : TakenAt6 st (hostOf c e4 e6 st.groups4 st.groups6) e6 s.host.now address)
    (agedHere : address.isSome = true → st.q.aged = s.host.now.val)
    (held : RoutedV6Held c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
      (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) { v6 := address }))
    (close : ∀ {sF : StackDriven.IpState R MB} {qF : Whole.State} {es : List IpNativeRoutedEv}
      {xs : List IpEv} {answer : Option (Option Refused)},
      (ipTakes R MB).HoldsInst.release s now answer = ok sF →
      Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := qF } →
      UnifiedFragmentSuffix c₀ h xs es →
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 sF qF → sF.host.now.val = s.host.now.val →
      redirOf sF.host = redirOf s.host →
      qF.reasm = st.q.reasm.filter (fun e => decide (e.1 ≠ held.k)) →
      qF.paths.routes = st.q.paths.routes →
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At s.host.now.val es →
      ∃ s' es', (ipTakes R MB).HoldsInst.release real now answer = ok s' ∧
        IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es') (h ++ xs) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At s.host.now.val es' ∧
        OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es' s.host.now.val s.host.now.val) :
    HeldThen (ipTakes R MB) (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) real l h now :=
  routed_v6_fragment_heldThen_on now shadow cfgBase addrs4 routes6 clock reached takenHere agedHere held close

/-- A held native packet can still complete at its exact arrival time.
Only its local completion event is lifted back to the original Six. -/
theorem routed_v6_fragment_onTime
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l receivedLog : List IpNativeRoutedEv}
    {stOrig stSh : IpEvolvedState} {realSix : Whole.Six} {t : Nat}
    (before : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l stOrig)
    (sound : ∀ k entry, (k, entry) ∈ stOrig.q.reasm → (¬ ∃ n z, Finished entry n z) → IpLayerRuns.Sound entry)
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ receivedLog) { stSh with q := { stSh.q with six := realSix } })
    (sameHeld : realSix.held = stSh.q.six.held) (sameRouter : realSix.defaultRouter = stSh.q.six.defaultRouter)
    (mtu : c.mtu = c₀.mtu) (host : stSh.hostConfig c₀ = hostOf c e4 e6 stSh.groups4 stSh.groups6)
    {address : Option U128}
    (takenHere : TakenAt6 stSh (hostOf c e4 e6 stSh.groups4 stSh.groups6) e6 s.host.now address)
    (agedHere : address.isSome = true → stSh.q.aged = s.host.now.val)
    (held : RoutedV6Held c e4 e6 r4 r6 stSh.groups4 stSh.groups6 s stSh.q
      (hostConfigTaking (hostOf c e4 e6 stSh.groups4 stSh.groups6) { v6 := address }))
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t receivedLog) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l receivedLog t t := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let H : Whole.Hosts := .fixed (hostOf c e4 e6 stSh.groups4 stSh.groups6)
  obtain ⟨ev, _, step, showsBelow, showsAbove, showsUp, _, time, _, _⟩ := held.completes H t
  let done : IpNativeRoutedEv := arrivalEv6 ev s.host.now address none
  let q' := { stSh.q with reasm := stSh.q.reasm.filter (fun e => decide (e.1 ≠ held.k)), held := none }
  obtain ⟨free, released⟩ := reasm_release_spec (ipMem R MB) held.rCfg s.reasm q'.reasm held.idx held.k held.heldInv
  have inv := held.inv_on_free free released.inv released.count_eq released.data_max_eq released.holding_count
  have ordinary := Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) showsBelow showsAbove
  have localStep : IpNativeRoutedStep c₀ stSh done { stSh with q := q' } :=
    held_step host takenHere agedHere ordinary step (endsReasm4_of_up showsUp)
      (Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) showsAbove)
  replace showsBelow : ipNativeRoutedBelow c₀ done = [] := (arrivalEv6_below ..).trans showsBelow
  replace showsAbove : ipNativeRoutedAbove c₀ done = [] := (arrivalEv6_above ..).trans showsAbove
  replace time : r.time done = none ∨ r.time done = some t :=
    time.imp (arrivalEv6_time ..).trans (arrivalEv6_time ..).trans
  obtain ⟨_, lifted⟩ := ipNativeRoutedStep_lift_six (ev := done) (arrivalEv6_preservesSix ordinary _ _ _) sameHeld sameRouter localStep
  have runs1 := runs.snoc lifted
  have last : r.At t [done] := by
    intro x member stamp when
    rw [List.mem_singleton.mp member] at when
    rcases time with untimed | now
    · rw [show r.time done = none from untimed] at when; cases when
    · exact (Option.some.inj ((show r.time done = some t from now).symm.trans when)).symm
  have whole : OnTime r l (receivedLog ++ [done]) t t := by
    rw [List.append_assoc] at runs1
    refine ipNativeRouted_onTime_of_runs before sound runs1 rfl
      (fun f member => by rw [← mtu]; exact inv.owedWire f member) ?_
    intro x member stamp when
    rcases List.mem_append.mp member with old | new
    · exact timed x old stamp when
    · exact last x new stamp when
  intro recoverable
  obtain ⟨ext, own, from_, finished⟩ := whole recoverable
  refine ⟨done :: ext, ?_, ?_, by simpa [List.append_assoc] using finished⟩
  · intro x member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨showsBelow, showsAbove⟩
    · exact own x rest
  · intro x member stamp when
    rcases List.mem_cons.mp member with rfl | rest
    · exact (last _ (List.mem_singleton_self _) stamp when).ge
    · exact from_ x rest stamp when

#print axioms routed_v6_fragment_heldThen
#print axioms routed_v6_fragment_onTime

end StackGlue.Poll
