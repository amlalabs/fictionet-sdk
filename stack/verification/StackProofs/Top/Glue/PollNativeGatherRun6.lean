import StackProofs.Top.Glue.PollAnyIpV6ArrivalQuiet
import StackProofs.Top.Glue.PollNativeGatherJudged6

/-! # A run of gathering an IPv6 fragment

A run of the rules from one state, at one time, with what each event shows, and with all that `ControlRun`
asks of each event. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerV4 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}

/-- A relative routed run from `st` at time `t`: what it shows below, that it
shows nothing else, what it keeps, and that it is a run of judged steps. -/
structure RoutedRun6 (c₀ : Config) (t : Nat)
    (st : IpEvolvedState) (es : List IpNativeRoutedEv) (q : Whole.State) (below : List Whole.Below) : Prop where
  runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q }
  judged : IpNativeStaticRoutes6Clean st.routes6 st.q.paths →
    Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q }
  below : es.flatMap (ipNativeRoutedBelow c₀) = below
  above : es.flatMap (ipNativeRoutedAbove c₀) = []
  up : es.flatMap (ipNativeRoutedUp c₀) = []
  down : es.flatMap (ipNativeRoutedDown c₀) = []
  timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t
  preservesSix : ∀ e ∈ es, e.PreservesSix
  routes : q.paths.routes = st.q.paths.routes
  six : q.six = st.q.six
  loopback : q.loopback = st.q.loopback
  timeout4 : q.timeout4 = st.q.timeout4
  gateway4 : q.gateway4 = st.q.gateway4

theorem RoutedRun6.nil {c₀ : Config} {t : Nat} {st : IpEvolvedState} :
    RoutedRun6 c₀ t st [] st.q [] :=
  { runs := .nil rfl, judged := fun _ => .nil rfl, below := rfl, above := rfl, up := rfl, down := rfl, timed := (fun _ h => by cases h)
    preservesSix := (fun _ h => by cases h)
    routes := rfl, six := rfl, loopback := rfl, timeout4 := rfl, gateway4 := rfl }

/-- Append one model step that shows nothing above, up or down. -/
theorem RoutedRun6.snoc {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {st : IpEvolvedState} {es : List IpNativeRoutedEv} {q q' : Whole.State} {below : List Whole.Below}
    {H : Whole.Hosts} (run : RoutedRun6 c₀ t st es q below)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (ev : Whole.Ev) (sg6 : Option U128) (ordinary : ¬ ev.Reconfig)
    (selected : ∀ gw, sg6 = some gw → ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst t (some gw.bv))
    (routed : sg6 ≠ none → (Whole.whole H ipChoices).time ev = some t)
    (step : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q ev q')
    (judges : IpNativeStaticRoutes6Clean st.routes6 q.paths →
      IpNativeRoutedStep c₀ { st with q := q } (routedEv6 ev t sg6) { st with q := q' } →
      JudgedStep c₀ { st with q := q } (routedEv6 ev t sg6) { st with q := q' }) (routes : q'.paths.routes = q.paths.routes)
    (above : (Whole.whole H ipChoices).above ev = []) (up : (Whole.whole H ipChoices).up ev = [])
    (down : (Whole.whole H ipChoices).down ev = [])
    (timed : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some t)
    (other : endsReasm4 ev = false := by rfl) :
    RoutedRun6 c₀ t st (es ++ [routedEv6 ev t sg6]) q' (below ++ (Whole.whole H ipChoices).below ev) := by
  have here : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    rw [← host]; exact IpEvolvedState.hostConfig_of_now run.six run.loopback run.timeout4 run.gateway4
  have keeps := takenStep_keeps_host (takenStep_self.2 step) (Whole.not_setsHost_of_above_nil above)
  have next : IpNativeRoutedStep c₀ { st with q := q } (routedEv6 ev t sg6) { st with q := q' } := by
    cases sg6 with
    | none =>
      refine ⟨(IpEvolvedStep.normal (Whole.not_setsHost_of_above_nil above) q' ordinary ?_), IpEvolvedEv.noEnd4 other⟩
      change Whole.Step (({ st with q := q } : IpEvolvedState).hostConfig c₀) ipChoices q ev q'
      rw [here]; simpa [hostConfigWithStatic] using step
    | some gw =>
      refine ⟨⟨(Whole.not_setsHost_of_above_nil above), ordinary, Or.inr (routed (by simp)), (fun _ none => by cases none), selected, q', ?_, rfl⟩, IpEvolvedEv.noEnd4 other⟩
      rw [here]; exact step
  have reads : ipNativeRoutedBelow c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).below ev ∧
      ipNativeRoutedAbove c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).above ev ∧
      ipNativeRoutedUp c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).up ev ∧
      ipNativeRoutedDown c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).down ev ∧
      ipNativeRoutedTime c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).time ev := by
    cases sg6 <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨readBelow, readAbove, readUp, readDown, readTime⟩ := reads
  exact {
    runs := run.runs.snoc next
    judged := fun clean => (run.judged clean).snoc (judges (clean.of_same_routes run.routes) next)
    below := by simp [List.flatMap_append, run.below, readBelow]
    above := by simp [List.flatMap_append, run.above, readAbove, above]
    up := by simp [List.flatMap_append, run.up, readUp, up]
    down := by simp [List.flatMap_append, run.down, readDown, down]
    timed := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.timed e before
      · rw [List.mem_singleton.mp last, readTime]; exact timed
    preservesSix := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.preservesSix e before
      · rw [List.mem_singleton.mp last]; cases sg6 <;> first | exact ordinary | trivial
    routes := routes.trans run.routes
    six := (Whole.step_six step).trans run.six
    loopback := keeps.1.trans run.loopback
    timeout4 := keeps.2.trans run.timeout4
    gateway4 := (Whole.step_gateway4 step).trans run.gateway4 }

/-- Append a silent run at time `t`. -/
theorem RoutedRun6.age {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {st : IpEvolvedState} {es : List IpNativeRoutedEv} {q q' : Whole.State} {below : List Whole.Below}
    {H : Whole.Hosts} {ag : List Whole.Ev} (run : RoutedRun6 c₀ t st es q below)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (steps : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ag q')
    (silent : ∀ e ∈ ag, (Whole.whole H ipChoices).below e = [] ∧ (Whole.whole H ipChoices).above e = [] ∧
      (Whole.whole H ipChoices).up e = [] ∧ (Whole.whole H ipChoices).down e = [] ∧ (Whole.whole H ipChoices).time e = some t)
    (routes : q'.paths.routes = q.paths.routes) (stay : ∀ e ∈ ag, IpLayerRuns.removes e = none)
    (other : ∀ e ∈ ag, endsReasm4 e = false) :
    RoutedRun6 c₀ t st (es ++ ag.map (fun e => .evolved (.normal e))) q' below := by
  have here : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    rw [← host]; exact IpEvolvedState.hostConfig_of_now run.six run.loopback run.timeout4 run.gateway4
  have ordinary : ∀ e ∈ ag, ¬ e.Reconfig := fun e mem =>
    Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (silent e mem).1 (silent e mem).2.1
  have six : q'.six = q.six := by
    clear silent routes ordinary other stay
    induction steps with
    | nil same => rw [same]
    | snoc _ step ih => exact (Whole.step_six step).trans ih
  have quiet : ∀ e ∈ ag, ¬ e.SetsHost := fun e mem => Whole.not_setsHost_of_above_nil (silent e mem).2.1
  have keeps : q'.loopback = q.loopback ∧ q'.timeout4 = q.timeout4 := by
    clear silent routes ordinary other stay six
    induction steps with
    | nil same => rw [same]; exact ⟨rfl, rfl⟩
    | snoc _ step ih =>
      obtain ⟨loopback, timeout⟩ := takenStep_keeps_host (takenStep_self.2 step) (quiet _ (by simp))
      obtain ⟨before, before4⟩ := ih fun e mem => quiet e (List.mem_append_left _ mem)
      exact ⟨loopback.trans before, timeout.trans before4⟩
  have gw : q'.gateway4 = q.gateway4 := by
    clear silent routes ordinary other stay six quiet keeps
    induction steps with
    | nil same => rw [same]
    | snoc _ step ih => exact (Whole.step_gateway4 step).trans ih
  have aged := runs_native_normal_to_routed here steps ordinary quiet other
  exact {
    runs := IpLayerTop.runs_append_list run.runs aged
    judged := fun clean => IpLayerTop.runs_append_list (run.judged clean) (runs_judged aged (by
      rw [List.all_map, List.all_eq_true]
      exact fun ev within => plainEvent_of_silent (silent ev within).1 (silent ev within).2.1 (stay ev within)))
    below := by
      have quiet : (ag.map fun e => IpNativeRoutedEv.evolved (.normal e)).flatMap (ipNativeRoutedBelow c₀) = [] := by
        rw [List.flatMap_map]
        exact List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).1
      rw [List.flatMap_append, run.below, quiet, List.append_nil]
    above := by
      rw [List.flatMap_append, run.above, List.flatMap_map, List.nil_append]
      exact List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.1
    up := by
      rw [List.flatMap_append, run.up, List.flatMap_map, List.nil_append]
      exact List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.1
    down := by
      rw [List.flatMap_append, run.down, List.flatMap_map, List.nil_append]
      exact List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.2.1
    timed := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.timed e before
      · obtain ⟨ev, within, rfl⟩ := List.mem_map.mp last
        exact Or.inr (silent ev within).2.2.2.2
    preservesSix := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.preservesSix e before
      · obtain ⟨ev, within, rfl⟩ := List.mem_map.mp last
        exact ordinary ev within
    routes := routes.trans run.routes
    six := six.trans run.six
    loopback := keeps.1.trans run.loopback
    timeout4 := keeps.2.trans run.timeout4
    gateway4 := gw.trans run.gateway4 }

/-- Append one step of the accepting host that shows nothing above, up or down. With an address taken in
the model is aged to the clock at which the routes give it. -/
theorem RoutedRun6.snoc_taking {now : U64} {st : IpEvolvedState} {es : List IpNativeRoutedEv} {q q' : Whole.State}
    {below : List Whole.Below} {H : Whole.Hosts} {address : Option U128} (run : RoutedRun6 c₀ now.val st es q below)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (taken : TakenAt6 st (hostOf c e4 e6 g4 g6) e6 now address)
    (aged : address.isSome = true → q.aged = now.val)
    (ev : Whole.Ev) (sg6 : Option U128) (ordinary : ¬ ev.Reconfig)
    (selected : ∀ gw, sg6 = some gw →
      ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst now.val (some gw.bv))
    (routed : sg6 ≠ none → (Whole.whole H ipChoices).time ev = some now.val)
    (step : TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) none sg6)
      (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q ev q')
    (reason : GatherReason6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) st.routes4 st.routes6 q ev) (routes : q'.paths.routes = q.paths.routes)
    (above : (Whole.whole H ipChoices).above ev = []) (up : (Whole.whole H ipChoices).up ev = [])
    (down : (Whole.whole H ipChoices).down ev = [])
    (timed : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some now.val)
    (other : endsReasm4 ev = false := by rfl) :
    RoutedRun6 c₀ now.val st (es ++ [arrivalEv6 ev now address sg6]) q'
      (below ++ (Whole.whole H ipChoices).below ev) := by
  cases address with
  | none =>
    rw [hostConfigTaking_none, takenStep_self] at step
    rw [hostConfigTaking_none] at reason
    exact run.snoc host ev sg6 ordinary selected routed step (fun clean here => by
      have cfg : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
        rw [← host]; exact IpEvolvedState.hostConfig_of_now run.six run.loopback run.timeout4 run.gateway4
      exact GatherReason6.judged (address := none) (t := now) here cfg (by rwa [hostConfigTaking_none]) clean)
      routes above up down timed other
  | some d =>
  have here : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    rw [← host]; exact IpEvolvedState.hostConfig_of_now run.six run.loopback run.timeout4 run.gateway4
  have keeps := takenStep_keeps_host step (Whole.not_setsHost_of_above_nil above)
  have next : IpNativeRoutedStep c₀ { st with q := q } (arrivalEv6 ev now (some d) sg6) { st with q := q' } :=
    arrivalEv6_step here ordinary (.inl (aged rfl).symm) routed
      (taken.of_same (st' := { st with q := q }) rfl rfl (congrArg Whole.Six.held run.six)).takes selected step other
      (Whole.not_setsHost_of_above_nil above)
  have readBelow : ipNativeRoutedBelow c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).below ev :=
    (arrivalEv6_below ..).trans rfl
  have readAbove : ipNativeRoutedAbove c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).above ev :=
    (arrivalEv6_above ..).trans rfl
  have readUp : ipNativeRoutedUp c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).up ev :=
    (arrivalEv6_up ..).trans rfl
  have readDown : ipNativeRoutedDown c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).down ev :=
    (arrivalEv6_down ..).trans rfl
  have readTime : ipNativeRoutedTime c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).time ev :=
    (arrivalEv6_time ..).trans rfl
  exact {
    runs := run.runs.snoc next
    judged := fun clean => (run.judged clean).snoc
      (GatherReason6.judged next here reason (clean.of_same_routes run.routes))
    below := by simp only [List.flatMap_append, run.below, List.flatMap_singleton, readBelow]
    above := by simp only [List.flatMap_append, run.above, List.flatMap_singleton, readAbove, above, List.append_nil]
    up := by simp only [List.flatMap_append, run.up, List.flatMap_singleton, readUp, up, List.append_nil]
    down := by simp only [List.flatMap_append, run.down, List.flatMap_singleton, readDown, down, List.append_nil]
    timed := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.timed e before
      · rw [List.mem_singleton.mp last, readTime]; exact timed
    preservesSix := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.preservesSix e before
      · rw [List.mem_singleton.mp last]; exact arrivalEv6_preservesSix ordinary _ _ _
    routes := routes.trans run.routes
    six := (takenStep_six step).trans run.six
    loopback := keeps.1.trans run.loopback
    timeout4 := keeps.2.trans run.timeout4
    gateway4 := (ipEvolved_takenStep_gateway4 step).trans run.gateway4 }

/-- One run after another. -/
theorem RoutedRun6.append {t : Nat} {st : IpEvolvedState} {es es' : List IpNativeRoutedEv} {q q' : Whole.State}
    {below below' : List Whole.Below} (first : RoutedRun6 c₀ t st es q below)
    (second : RoutedRun6 c₀ t { st with q := q } es' q' below') :
    RoutedRun6 c₀ t st (es ++ es') q' (below ++ below') where
  runs := IpLayerTop.runs_append_list first.runs second.runs
  judged := fun clean => IpLayerTop.runs_append_list (first.judged clean)
    (second.judged (clean.of_same_routes first.routes))
  below := by rw [List.flatMap_append, first.below, second.below]
  above := by rw [List.flatMap_append, first.above, second.above]; rfl
  up := by rw [List.flatMap_append, first.up, second.up]; rfl
  down := by rw [List.flatMap_append, first.down, second.down]; rfl
  timed := fun e member => (List.mem_append.mp member).elim (first.timed e) (second.timed e)
  preservesSix := fun e member => (List.mem_append.mp member).elim (first.preservesSix e) (second.preservesSix e)
  routes := second.routes.trans first.routes
  six := second.six.trans first.six
  loopback := second.loopback.trans first.loopback
  timeout4 := second.timeout4.trans first.timeout4
  gateway4 := second.gateway4.trans first.gateway4

#print axioms RoutedRun6.snoc
#print axioms RoutedRun6.age
#print axioms RoutedRun6.snoc_taking
#print axioms RoutedRun6.append

end StackGlue.Poll
