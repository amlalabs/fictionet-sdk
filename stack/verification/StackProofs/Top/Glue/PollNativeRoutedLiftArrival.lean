import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Entry
import StackProofs.Top.Glue.PollNativeRoutedLiftPrepareStages

/-! Rfc-form routed arrival observations and the whole IPv4 Redirect branch. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Exact arrival clause over
`ipNativeRoutedRfc` and `IpNativeRoutedRel`, including `Hands`, `HeldThen`,
`refused`, `LeftOwed` control-only drops, `r.At`, and `OnTime`. -/
def IpNativeRoutedArrives
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeRoutedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
        ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
      r.controlOnly l (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
      ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

theorem kept_native_routed_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {l es : List IpNativeRoutedEv} {h xs : List IpEv} {st' : IpEvolvedState}
    (hRun' : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hKept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hB : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (hA : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (hU : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (hD : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀))) :
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) := by
  have forall2_append : ∀ {α β : Type} {P : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β},
      List.Forall₂ P a₁ b₁ → List.Forall₂ P a₂ b₂ → List.Forall₂ P (a₁ ++ a₂) (b₁ ++ b₂) := by
    intro α β P a₁ a₂ b₁ b₂ h1 h2
    induction h1 with
    | nil => exact h2
    | cons hp _ ih => exact .cons hp ih
  refine ⟨⟨st', hRun'⟩, ?_, ?_, ?_, ?_⟩
  · change (l ++ es).flatMap (ipNativeRoutedBelow c₀) = _
    have hkb : l.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading [] h := hKept.below
    rw [List.flatMap_append, tookBelow_append, List.nil_append, hkb, hB]
  · change (l ++ es).flatMap (ipNativeRoutedAbove c₀) = _
    have hka : l.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading [] h := hKept.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, hka, hA]
  · change List.Forall₂ _ (ups (h ++ xs)) ((l ++ es).flatMap (ipNativeRoutedUp c₀))
    rw [List.flatMap_append, ups_append]; exact forall2_append hKept.up hU
  · change List.Forall₂ _ (downs (h ++ xs)) ((l ++ es).flatMap (ipNativeRoutedDown c₀))
    rw [List.flatMap_append, downs_append]; exact forall2_append hKept.down hD

private theorem latest_of_timed {E B U W D : Type} {r : Machines.Rfc E B U W D}
    {es : List E} {t : Nat} (atTime : ∀ ev ∈ es, r.time ev = some t) :
    r.latest es = if es = [] then 0 else t := by
  induction es with
  | nil => simp [Machines.Rfc.latest]
  | cons ev es ih =>
    simp only [Machines.Rfc.latest, atTime ev (List.mem_cons_self), ih (fun x hx =>
      atTime x (List.mem_cons_of_mem _ hx)), List.cons_ne_nil, ↓reduceIte, Option.getD_some]
    split <;> omega

private theorem reasm_of_silent_run {cfg : HostConfig} {start endState : Whole.State} {es : List Whole.Ev}
    (run : Machines.Rfc.Runs (· = start) (Whole.Step cfg ipChoices) es endState)
    (preserves : ∀ ev ∈ es, ∀ {q q'}, Whole.Step cfg ipChoices q ev q' → q'.reasm = q.reasm) :
    endState.reasm = start.reasm := by
  induction run with
  | nil same => rw [same]
  | snoc prior step ih =>
    exact (preserves _ (List.mem_append_right _ (by simp)) step).trans
      (ih (fun ev mem => preserves ev (List.mem_append_left _ mem)))

private theorem runs_normal_to_routed
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {st : IpEvolvedState} {es : List Whole.Ev} {q' : Whole.State}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hRuns : Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q')
    (hNr : ∀ e ∈ es, ¬ e.Reconfig) :
    Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) (es.map (fun e => .evolved (.normal e))) { st with q := q' } := by
  induction hRuns with
  | nil hi => subst hi; exact .nil rfl
  | @snoc pre q0 q1 e hpre hs ih =>
    have hnr_pre : ∀ x ∈ pre, ¬ x.Reconfig := fun x hx => hNr x (List.mem_append_left _ hx)
    have hnr_e : ¬ e.Reconfig := hNr e (List.mem_append_right _ (by simp))
    have hsix : q0.six = st.q.six := by
      clear ih hs hnr_e hNr
      induction hpre with
      | nil hi => subst hi; rfl
      | snoc _ hs0 ih0 =>
        rw [Whole.step_six hs0]; exact ih0 (fun x hx => hnr_pre x (List.mem_append_left _ hx))
    have hHost0 : ({ st with q := q0 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [hsix]; exact hHost
    rw [List.map_append, List.map_singleton]
    exact (ih hnr_pre).snoc ⟨q1, (Whole.hostStep_iff hnr_e).2 (by
      change Whole.Step (({ st with q := q0 } : IpEvolvedState).hostConfig c₀) ipChoices q0 e q1
      rw [hHost0]; exact hs), rfl⟩

/-- The reached native prepare call can service an arrival's pending owed
frame, after the native release call when the link is holding it back. -/
theorem ipNativeRoutedAt_waiting_of_leftOwed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (clock : s.host.now.val ≤ callTime now)
    (left : LeftOwed (ipMem R MB) s.host (callNow now)) :
    OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now := by
  have openOwes {state : StackDriven.IpState R MB}
      (related : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 state l h st)
      (hostEq : state.host = s.host)
      (deadline : state.deferred_at = core.num.U64.MAX) (retry : state.retry = none) :
      OwesPrepare (ipTakes R MB) state now := by
    obtain ⟨out, s3, st1, st2, trace, stages⟩ := ipNativeRoutedAt_prepare_stages now related
      (by rw [hostEq]; exact noStale) (by rw [hostEq]; exact clock)
    have owedAtStart := stages.owed_of_left (by rw [hostEq]; exact left)
    obtain ⟨extra, append, _⟩ := stages.owed_extra
    have owedAtEnd : st2.q.owed ≠ [] := by
      intro empty
      rw [append] at empty
      exact owedAtStart (List.append_eq_nil_iff.mp empty).1
    have hasOut := stages.some_of_owed deadline retry owedAtEnd
    cases out with
    | none => cases hasOut
    | some hdr => exact ⟨hdr, s3, stages.prep_ok⟩
  by_cases openLink : s.deferred_at = core.num.U64.MAX ∧ s.retry = none
  · exact Or.inl (openOwes atSt rfl openLink.1 openLink.2)
  · let cleared := { s with deferred_at := core.num.U64.MAX, retry := none }
    have inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 cleared st.q :=
      { atSt.inv with pmax := atSt.inv.pmax.frame rfl rfl rfl
                      routeCache := ⟨atSt.inv.routeCache.last4_empty, atSt.inv.routeCache.last6_valid⟩ }
    have related : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 cleared l h st :=
      { atSt with inv := inv }
    exact Or.inr ⟨cleared, IpEffect.ip_unblocked_effect (ipMem R MB) s,
      openOwes related rfl rfl rfl⟩

/-- Append the exact untimed routed receive for a native no-output IPv4
arrival that leaves the whole IP state unchanged. -/
theorem ipNativeRoutedAt_arrive_v4_no_output
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (run : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s))
    (step : IpNativeRoutedStep c₀ st
      (.evolved (.normal (.recv4 (wire p.val) (castOf link) .none))) st) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := r.clock l now
  let b := fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have initRuns {es endState} (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeRoutedStep c₀) (l ++ es) endState) :
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) endState :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  let ev : IpNativeRoutedEv := .evolved (.normal (.recv4 (wire p.val) (castOf link) .none))
  have runs := atSt.runs.snoc step
  have kept : Kept r RfcFormIpReading.ipReading (l ++ [ev]) (h ++ [.below b]) :=
    kept_native_routed_append (initRuns runs) atSt.kept
      (by simp [ev, b, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, RfcFormIpReading.ipReading,
        Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [ev, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, b, ipNativeRoutedUp, ipEvolvedUp, ups, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, b, ipNativeRoutedDown, ipEvolvedDown, downs, Whole.whole, Machines.Rfc.ofSteps])
  have atTime : r.At t [ev] := by
    intro x hx time atTime
    simp only [List.mem_singleton] at hx
    subst x
    cases atTime
  have related : IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ [ev]) (h ++ [.below b]) :=
    ⟨c, e4, e6, r4, r6, st, { atSt with
      runs := runs
      kept := kept
      now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩
  exact ⟨.Done, s, run, trivial, Or.inl ⟨[ev], fun _ => related, atTime,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k value mem _ => atSt.inv.sound k value mem)
      (initRuns runs) atSt.inv.heldNone (fun f hf => by rw [← mtu]; exact atSt.inv.owedWire f hf) atTime,
    (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩

/-- Whole addressed IPv4 Redirect through native arrival, observed on the
routed RFC relation at the reached poll clock. -/
theorem ipNativeRoutedAt_arrive_v4_redirect
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (admittedClock : s.host.now.val ≤ callTime now)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (redirect : byteAt (payload4 (wire p.val)) 0 = 5) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := r.clock l now
  let b := fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)
  let cfg := hostOf c e4 e6 st.groups4 st.groups6
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have time : t = max (callNow now).val s.host.now.val := by
    simp only [t, r, Machines.Rfc.clock, atSt.now_eq, callNow_val, callTime]
  have clockLe : s.host.now.val ≤ t := by rw [time]; exact Nat.le_max_right _ _
  have initRuns {es endState} (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeRoutedStep c₀) (l ++ es) endState) :
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) endState :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have finalize {hostF qF es xs}
      (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ es) { st with q := qF })
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := hostF } qF)
      (reasmEq : qF.reasm = st.q.reasm) (clean : IpNativeStaticRoutes6Clean r6 qF.paths)
      (kept : Kept r RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
      (nowEq : hostF.now.val = r.latest (l ++ es)) (ageEq : qF.aged = hostF.now.val)
      (atTime : r.At t es) :
      IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor { s with host := hostF } (l ++ es) (h ++ xs) ∧
      OnTime r l es t t := by
    refine ⟨⟨c, e4, e6, r4, r6, { st with q := qF }, {
      atSt with runs := runs, inv := inv, now_eq := nowEq, kept := kept, clean6 := clean,
                aged := ageEq, v6_entries := by change IpLayerV6.ReasmV6Inv cfg qF.reasm; rw [reasmEq]; exact atSt.v6_entries }⟩, ?_⟩
    exact ipNativeRouted_onTime_of_runs atSt.runsInit (fun k value mem _ => atSt.inv.sound k value mem)
      (initRuns runs) inv.heldNone (fun f hf => by rw [← mtu]; exact inv.owedWire f hf) atTime
  obtain ⟨s', ran, result⟩ :=
    ipNativeRoutedAt_arrive_v4_redirect_dispatch now p link atSt noStale addressed whole icmp valid length redirect
  refine ⟨.Done, s', ran, trivial, ?_⟩
  rcases result with ⟨_, sameState, malformed⟩ |
    ⟨header, cast, host, state, pre, host', _, _, _, rfl, settled, _, result⟩
  · subst s'
    obtain ⟨a, state, actual, _, history⟩ := ipNativeRoutedAt_arrive_v4_no_output now p link atSt ran malformed
    have both := Result.ok_injective (actual.symm.trans ran)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
    exact history
  · let preE := pre.map (fun e => IpNativeRoutedEv.evolved (.normal e))
    have nativePre := runs_normal_to_routed atSt.hostConfig_eq settled.runs settled.ordinary
    have reasmPre : state.reasm = st.q.reasm := by
      refine reasm_of_silent_run settled.runs ?_
      intro ev member before after step
      rcases settled.eventsShape with none | ⟨_, _, drops, _, shape⟩
      · rw [none] at member
        cases member
      · rw [shape] at member
        rcases List.mem_cons.mp member with rfl | drop
        · rw [step.2.2]
        · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp drop
          obtain ⟨rest, _, _, _, eq⟩ := step
          rw [eq]
    have runsPre := IpLayerTop.runs_append_list atSt.runs nativePre
    have timePre : ∀ ev ∈ preE, r.time ev = some t := by
      intro ev mem
      obtain ⟨base, inBase, rfl⟩ := List.mem_map.mp mem
      rw [time]
      exact settled.timed base inBase
    have atPre : r.At t preE := fun ev mem te ht => Option.some.inj (ht.symm.trans (timePre ev mem))
    have cfgEq : ({ st with q := state } : IpEvolvedState).hostConfig c₀ = cfg := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [settled.keepsSix]
      exact atSt.hostConfig_eq
    have silent : ∀ e ∈ preE, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
        ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] := by
      intro e mem
      obtain ⟨ev, inBase, rfl⟩ := List.mem_map.mp mem
      rcases settled.eventsShape with none | ⟨_, _, drops, _, shape⟩
      · rw [none] at inBase
        cases inBase
      · rw [shape] at inBase
        rcases List.mem_cons.mp inBase with rfl | rest
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp rest
          exact ⟨rfl, rfl, rfl, rfl⟩
    have belowPre : preE.flatMap (ipNativeRoutedBelow c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).1
    have abovePre : preE.flatMap (ipNativeRoutedAbove c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.1
    have upPre : preE.flatMap (ipNativeRoutedUp c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.1
    have downPre : preE.flatMap (ipNativeRoutedDown c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.2
    rcases result with ⟨sameHost, left⟩ | ⟨_, _, sg, action, paths, owed, _, _, _, _, _, received, clock, inv, _, _⟩
    · subst host'
      have kept : Kept r RfcFormIpReading.ipReading (l ++ preE) (h ++ [.offered b]) := by
        refine kept_native_routed_append (initRuns runsPre) atSt.kept ?_ ?_ ?_ ?_
        · simp [belowPre, tookBelow]
        · simp [abovePre, tookAbove]
        · rw [upPre]; exact .nil
        · rw [downPre]; exact .nil
      have latest : host.now.val = r.latest (l ++ preE) := by
        rw [IpLayerTop.latest_append, latest_of_timed timePre, ← atSt.now_eq]
        by_cases empty : pre = []
        · have noPre : preE = [] := by simp [preE, empty]
          rw [ite_eq_left noPre, Nat.max_zero, (settled.unchanged empty).1]
        · have nonempty : preE ≠ [] := by simpa [preE]
          rw [ite_eq_right nonempty, settled.advanced empty, ← time, Nat.max_eq_right clockLe]
      obtain ⟨related, onTime⟩ :=
        finalize runsPre settled.inv reasmPre (atSt.clean6.of_same_routes settled.keepsRoutes) kept latest settled.aged atPre
      exact Or.inr ⟨rfl, ipNativeRoutedAt_waiting_of_leftOwed now atSt noStale admittedClock left, (fun _ _ => icmp), preE, related, atPre, onTime⟩
    · let q1 := { state with paths := paths, owed := owed }
      let ev := IpNativeRoutedEv.routedRedirect4 t none (wire p.val) (castOf link) action sg
      have ranIcmp : IpNativeRoutedStep c₀ { st with q := state } ev { st with q := q1 } := by
        simpa only [ev, q1, time] using received
      have clockT : host'.now.val = t := clock.trans time.symm
      obtain ⟨k4, k6, qa, ageStep, agedInv, ageShape⟩ :=
        inv.age_step t (by rw [settled.aged]; exact settled.clock_le.trans (Nat.le_of_eq time.symm)) (by rw [clockT])
      let age := IpNativeRoutedEv.evolved (.normal (.age t k4 k6))
      let es := preE ++ [ev, age]
      have ageCfg : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = cfg := cfgEq
      have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
          (l ++ es) { st with q := qa } := by
        rw [show l ++ es = ((l ++ preE) ++ [ev]) ++ [age] by simp [es, List.append_assoc]]
        refine .snoc (.snoc runsPre ranIcmp) ⟨qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
        change Whole.Step ({ st with q := q1 }.hostConfig c₀) ipChoices q1 (.age t k4 k6) qa
        rw [ageCfg]
        exact ageStep
      have timeAll : ∀ x ∈ es, r.time x = some t := by
        intro x mem
        rcases List.mem_append.mp mem with before | after
        · exact timePre x before
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
          rcases after with rfl | rfl <;> rfl
      have atAll : r.At t es := fun x mem te ht => Option.some.inj (ht.symm.trans (timeAll x mem))
      have kept : Kept r RfcFormIpReading.ipReading (l ++ es) (h ++ [.below b]) := by
        refine kept_native_routed_append (initRuns runs) atSt.kept ?_ ?_ ?_ ?_
        · simp [es, ev, age, ipNativeRoutedBelow, ipEvolvedBelow, belowPre, b, tookBelow, RfcFormIpReading.ipReading, Whole.whole,
            Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev]
        · simp [es, ev, age, ipNativeRoutedAbove, ipEvolvedAbove, abovePre, tookAbove, Whole.whole, Machines.Rfc.ofSteps]
        · rw [show es.flatMap (ipNativeRoutedUp c₀) = [] by
              simp [es, ev, age, ipNativeRoutedUp, ipEvolvedUp, upPre, Whole.whole, Machines.Rfc.ofSteps]]
          exact .nil
        · rw [show es.flatMap (ipNativeRoutedDown c₀) = [] by
              simp [es, ev, age, ipNativeRoutedDown, ipEvolvedDown, downPre, Whole.whole, Machines.Rfc.ofSteps]]
          exact .nil
      have latest : host'.now.val = r.latest (l ++ es) := by
        have nonempty : es ≠ [] := by simp [es]
        rw [clockT, IpLayerTop.latest_append, latest_of_timed timeAll, ite_eq_right nonempty, ← atSt.now_eq,
          Nat.max_eq_right clockLe]
      have reasmEq : qa.reasm = st.q.reasm := by rw [ageShape]; exact reasmPre
      have cleanBefore := atSt.clean6.of_same_routes settled.keepsRoutes
      have cleanRedirect : IpNativeStaticRoutes6Clean r6 q1.paths := by
        have before : IpNativeStaticRoutes6Clean ({ st with q := state } : IpEvolvedState).routes6 state.paths := by
          simpa only [atSt.routes6Eq] using cleanBefore
        have after := ipNativeRoutedStep_preserves_routes6Clean ranIcmp before (by
          intro e no
          dsimp only [ev] at no
          cases no)
        simpa only [atSt.routes6Eq] using after
      have cleanAfter : IpNativeStaticRoutes6Clean r6 qa.paths :=
        cleanRedirect.of_same_routes (by rw [ageShape])
      obtain ⟨related, onTime⟩ := finalize runs agedInv reasmEq cleanAfter kept latest (by rw [ageShape, clockT]) atAll
      exact Or.inl ⟨es, fun _ => related, atAll, onTime, (fun impossible => by cases impossible),
        (fun _ impossible => by cases impossible)⟩

end StackGlue.Poll
