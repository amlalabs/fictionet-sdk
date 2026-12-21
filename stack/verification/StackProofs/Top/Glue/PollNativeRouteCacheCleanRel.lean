import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync

/-! Route-cache clean native routed IP relation and provenance-exclusion core.

Defines:
1. `ipEvolvedLogHasRoutes6` and `IpNativeRoutes6CleanLog`, tracking whether live
   IPv6 static routes are installed across `.commit` events and excluding legacy
   cache-writing `.send6` and `.out` events;
2. `IpNativeCleanStep`, `IpNativeCleanAt`, and `IpNativeCleanRel`, pairing
   `IpNativeEvolvedAt` with clean-log provenance, projecting to
   `IpNativeEvolvedRel`, constructing an explicit step-wise clean run witness
   (`IpNativeCleanAt.toCleanRuns`), and deriving `IpNativeStaticRoutes6Clean`
   without any `cleanSteps` premise;
3. Constructor-level provenance exclusion lemmas showing why reading deltas
   without `.above (.unit ..)` or `.down (.unit ..)` exclude legacy `.send6`
   and `.out` events, plus `InterfaceOf.new` builder initialization and
   standard projections. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RouteCacheCleanRel

variable {R MB : Usize}

/-- Tracks whether live IPv6 static routes are nonempty after replaying `l`
starting from initial emptiness indicator `hasR6`. -/
def ipEvolvedLogHasRoutes6 : List IpEvolvedEv → Bool → Bool
  | [], hasR6 => hasR6
  | .commit change :: rest, _ => ipEvolvedLogHasRoutes6 rest (!change.routes6.isEmpty)
  | _ :: rest, hasR6 => ipEvolvedLogHasRoutes6 rest hasR6

@[simp] theorem ipEvolvedLogHasRoutes6_nil (hasR6 : Bool) :
    ipEvolvedLogHasRoutes6 [] hasR6 = hasR6 := rfl

theorem ipEvolvedLogHasRoutes6_append (l es : List IpEvolvedEv) (hasR6 : Bool) :
    ipEvolvedLogHasRoutes6 (l ++ es) hasR6 =
      ipEvolvedLogHasRoutes6 es (ipEvolvedLogHasRoutes6 l hasR6) := by
  induction l generalizing hasR6 with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> exact ih _

/-- Single-event IPv6 route-cache cleanliness condition given whether live IPv6
static routes are currently installed. Native sends with nonempty IPv6 static
routes use `.routedWrap6`, and native ICMP emissions use `.configuredOut`. -/
def ipEvolvedEvClean6 (hasR6 : Bool) : IpEvolvedEv → Prop
  | .normal (.send6 ..) => hasR6 = false
  | .routed (.send6 ..) _ _ _ | .taken (.send6 ..) _ _ _ _ => False
  | .normal (.out ..) => False
  | .routed (.out ..) _ _ _ | .taken (.out ..) _ _ _ _ => False
  | _ => True

/-- Unconditional exclusion of all four legacy IPv6 route-cache-writing event
forms (`.normal`/`.routed` `.send6` and `.out`). -/
def ipEvolvedEvNoLegacyCacheWrite : IpEvolvedEv → Prop
  | .normal (.send6 ..) => False
  | .routed (.send6 ..) _ _ _ | .taken (.send6 ..) _ _ _ _ => False
  | .normal (.out ..) => False
  | .routed (.out ..) _ _ _ | .taken (.out ..) _ _ _ _ => False
  | _ => True

theorem ipEvolvedEvClean6_of_noLegacyCacheWrite {hasR6 : Bool} {e : IpEvolvedEv}
    (h : ipEvolvedEvNoLegacyCacheWrite e) : ipEvolvedEvClean6 hasR6 e := by
  cases e with
  | normal ev => cases ev <;> first | exact False.elim h | exact h
  | routed ev _ _ _ => cases ev <;> first | exact False.elim h | exact h
  | taken ev _ _ _ _ => cases ev <;> first | exact False.elim h | exact h
  | _ => exact h

/-- Log-level IPv6 route-cache cleanliness predicate: every event in `l` obeys
`ipEvolvedEvClean6` at the live-route emptiness state produced by preceding
`.commit` events. -/
def IpNativeRoutes6CleanLog : List IpEvolvedEv → Bool → Prop
  | [], _ => True
  | e :: rest, hasR6 =>
      ipEvolvedEvClean6 hasR6 e ∧
        IpNativeRoutes6CleanLog rest (match e with
          | .commit change => !change.routes6.isEmpty
          | _ => hasR6)

@[simp] theorem ipNativeRoutes6CleanLog_nil (hasR6 : Bool) :
    IpNativeRoutes6CleanLog [] hasR6 := trivial

theorem ipNativeRoutes6CleanLog_append {l es : List IpEvolvedEv} {hasR6 : Bool} :
    IpNativeRoutes6CleanLog (l ++ es) hasR6 ↔
      IpNativeRoutes6CleanLog l hasR6 ∧
        IpNativeRoutes6CleanLog es (ipEvolvedLogHasRoutes6 l hasR6) := by
  induction l generalizing hasR6 with
  | nil => simp [IpNativeRoutes6CleanLog, ipEvolvedLogHasRoutes6]
  | cons e rest ih =>
    cases e <;> simp only [List.cons_append, IpNativeRoutes6CleanLog,
      ipEvolvedLogHasRoutes6, ih, and_assoc]

theorem ipNativeRoutes6CleanLog_of_forall_noLegacy {es : List IpEvolvedEv} {hasR6 : Bool}
    (h : ∀ e ∈ es, ipEvolvedEvNoLegacyCacheWrite e) :
    IpNativeRoutes6CleanLog es hasR6 := by
  induction es generalizing hasR6 with
  | nil => trivial
  | cons e rest ih =>
    refine ⟨ipEvolvedEvClean6_of_noLegacyCacheWrite (h e (List.mem_cons_self ..)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem ipNativeEvolvedStep_routes6_eq {c₀ : Config}
    {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (step : IpNativeEvolvedStep c₀ st e st') :
    st'.routes6 = match e with
      | .commit change => change.routes6
      | _ => st.routes6 := by
  cases e with
  | normal ev => obtain ⟨_, _, _, rfl⟩ := step; rfl
  | routed ev _ _ _ => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := step; rfl
  | taken ev _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := step; rfl
  | setting _ => exact (IpSettingStep.kept step).routes6
  | routedWrap4 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ := step
    rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rfl
  | routedWrap6 _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := step; rfl
  | commit _ => obtain ⟨_, rfl⟩ := step; rfl
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := step; rfl
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := step; rfl
  | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, hbr⟩ := step
    rcases hbr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem ipEvolvedLogHasRoutes6_eq_of_runs
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {l : List IpEvolvedEv} {st : IpEvolvedState}
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeEvolvedStep c₀) l st) :
    ipEvolvedLogHasRoutes6 l false = !st.routes6.isEmpty := by
  induction runs with
  | nil init =>
    rw [init.2.2.2.1]; rfl
  | @snoc log mid after ev hprev hstep ih =>
    rw [ipEvolvedLogHasRoutes6_append, ih]
    have hr := ipNativeEvolvedStep_routes6_eq hstep
    cases ev <;> simp [ipEvolvedLogHasRoutes6, hr]

theorem ipNativeRoutes6CacheCleanStep_of_cleanEv
    {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hHas : ipEvolvedEvClean6 (!st.routes6.isEmpty) e) :
    IpNativeRoutes6CacheCleanStep st e st' := by
  cases e with
  | normal ev =>
    cases ev with
    | send6 _ _ _ _ =>
      have hempty : st.routes6 = [] := by
        dsimp only [ipEvolvedEvClean6] at hHas
        cases hr : st.routes6 with
        | nil => rfl
        | cons _ _ => simp [hr] at hHas
      exact Or.inl hempty
    | out _ _ => exact False.elim hHas
    | _ => trivial
  | routed ev _ _ _ | taken ev _ _ _ _ =>
    cases ev with
    | send6 _ _ _ _ => exact False.elim hHas
    | out _ _ => exact False.elim hHas
    | _ => trivial
  | _ => trivial

/-- Step relation combining `IpNativeEvolvedStep` with the route-cache clean
step invariant `IpNativeRoutes6CacheCleanStep`. -/
def IpNativeCleanStep (c₀ : Config)
    (st : IpEvolvedState) (e : IpEvolvedEv) (st' : IpEvolvedState) : Prop :=
  IpNativeEvolvedStep c₀ st e st' ∧ IpNativeRoutes6CacheCleanStep st e st'

/-- Any `IpNativeEvolvedStep` run whose log satisfies `IpNativeRoutes6CleanLog`
witnesses a run of `IpNativeCleanStep` whose individual transitions each satisfy
`IpNativeRoutes6CacheCleanStep`. -/
theorem ipNativeEvolvedRuns_toCleanRuns
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {l : List IpEvolvedEv} {st : IpEvolvedState}
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeEvolvedStep c₀) l st)
    (cleanLog : IpNativeRoutes6CleanLog l false) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeCleanStep c₀) l st := by
  induction runs with
  | nil init => exact .nil init
  | @snoc log mid after ev hprev hstep ih =>
    rw [ipNativeRoutes6CleanLog_append] at cleanLog
    have hPre := ih cleanLog.1
    have hEv : ipEvolvedEvClean6 (!mid.routes6.isEmpty) ev := by
      have hmid := ipEvolvedLogHasRoutes6_eq_of_runs hprev
      have h1 := cleanLog.2.1
      rw [hmid] at h1
      exact h1
    exact .snoc hPre ⟨hstep, ipNativeRoutes6CacheCleanStep_of_cleanEv hEv⟩

/-- Any `IpNativeEvolvedStep` run whose log satisfies `IpNativeRoutes6CleanLog`
preserves `IpNativeStaticRoutes6Clean` at the reached state. -/
theorem ipNativeEvolvedRuns_routes6Clean_of_cleanLog
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {l : List IpEvolvedEv} {st : IpEvolvedState}
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeEvolvedStep c₀) l st)
    (cleanLog : IpNativeRoutes6CleanLog l false) :
    IpNativeStaticRoutes6Clean st.routes6 st.q.paths := by
  have hCleanRuns := ipNativeEvolvedRuns_toCleanRuns runs cleanLog
  clear runs cleanLog
  induction hCleanRuns with
  | nil init =>
    rw [init.2.2.2.1]
    exact IpNativeStaticRoutes6Clean.of_empty _
  | @snoc log mid after ev _ hstep ih =>
    exact ipNativeEvolvedStep_preserves_routes6Clean ih hstep.1 hstep.2

/-! ### Constructor-level provenance exclusion of legacy cache-writing events -/

theorem ipEvolvedAbove_normal_send6 (c₀ : Config) (now : Nat) (req : Send)
    (frames : List StackBoundary.Frame) (res : StackBoundary.SendResult) :
    ipEvolvedAbove c₀ (.normal (.send6 now req frames res)) = [.send req] := rfl

theorem ipEvolvedAbove_routed_send6 (c₀ : Config) (now : Nat) (req : Send)
    (frames : List StackBoundary.Frame) (res : StackBoundary.SendResult)
    (lookupNow : Nat) (sg4 : Option U32) (sg6 : Option U128) :
    ipEvolvedAbove c₀ (.routed (.send6 now req frames res) lookupNow sg4 sg6) = [.send req] := rfl

theorem ipEvolvedDown_normal_out (c₀ : Config) (now : Nat) (f : StackBoundary.Frame) :
    ipEvolvedDown c₀ (.normal (.out now f)) = [.frame f] := rfl

theorem ipEvolvedDown_routed_out (c₀ : Config) (now : Nat) (f : StackBoundary.Frame)
    (lookupNow : Nat) (sg4 : Option U32) (sg6 : Option U128) :
    ipEvolvedDown c₀ (.routed (.out now f) lookupNow sg4 sg6) = [.frame f] := rfl

/-- If an event produces neither a `.send _` above nor a `.frame _` down, none of
the four legacy cache-writing constructors (`.normal`/`.routed` `.send6`/`.out`)
can occur. -/
theorem ipEvolvedEvNoLegacyCacheWrite_of_above_down {c₀ : Config} {e : IpEvolvedEv}
    (noSend : ∀ w ∈ ipEvolvedAbove c₀ e, ¬ ∃ req, w = .send req)
    (noFrame : ∀ d ∈ ipEvolvedDown c₀ e, ¬ ∃ f, d = .frame f) :
    ipEvolvedEvNoLegacyCacheWrite e := by
  cases e with
  | normal ev =>
    cases ev with
    | send6 now req frames res =>
      exact False.elim (noSend (.send req)
        (by rw [ipEvolvedAbove_normal_send6]; exact List.mem_singleton_self _) ⟨req, rfl⟩)
    | out now f =>
      exact False.elim (noFrame (.frame f)
        (by rw [ipEvolvedDown_normal_out]; exact List.mem_singleton_self _) ⟨f, rfl⟩)
    | _ => trivial
  | routed ev | taken ev =>
    cases ev with
    | send6 now req frames res =>
      exact False.elim (noSend (.send req)
        (List.mem_singleton_self (Whole.FromTransport.send req)) ⟨req, rfl⟩)
    | out now f =>
      exact False.elim (noFrame (.frame f)
        (List.mem_singleton_self (Whole.Down.frame f)) ⟨f, rfl⟩)
    | _ => trivial
  | _ => trivial

/-- A history delta containing no `.above (.unit _ _)` and no `.down (.unit _ _)`
cannot record a transport send or a downward wire frame. -/
def IpEvDeltaNoUnit (δh : List IpEv) : Prop :=
  ∀ ev ∈ δh, (¬ ∃ rq bs, ev = .above (.unit rq bs)) ∧ (¬ ∃ rd bs, ev = .down (.unit rd bs))

theorem ipReading_above_no_send_of_delta {done δh : List IpEv}
    (noUnit : IpEvDeltaNoUnit δh) :
    ∀ w ∈ tookAbove RfcFormIpReading.ipReading done δh, ¬ ∃ req, w = .send req := by
  induction δh generalizing done with
  | nil => intro _ hm; cases hm
  | cons ev rest ih =>
    intro w hm
    simp only [tookAbove, List.mem_append] at hm
    have hHead := noUnit ev (List.mem_cons_self ..)
    have hTail := ih (done := done ++ [ev]) (fun x hx => noUnit x (List.mem_cons_of_mem _ hx))
    rcases hm with h1 | h2
    · cases ev with
      | above a =>
        cases a with
        | unit rq bs => exact False.elim (hHead.1 ⟨rq, bs, rfl⟩)
        | request _ =>
          simp only [RfcFormIpReading.ipReading, List.mem_singleton] at h1
          subst h1; rintro ⟨_, bad⟩; cases bad
        | refusal why =>
          cases why with
          | Neither w =>
            cases w with
            | Upward u =>
              cases u with
              | Transport _ _ =>
                simp only [RfcFormIpReading.ipReading, List.mem_singleton] at h1
                subst h1; rintro ⟨_, bad⟩; cases bad
              | Error _ _ =>
                simp only [RfcFormIpReading.ipReading, List.mem_singleton] at h1
                subst h1; rintro ⟨_, bad⟩; cases bad
            | ProbeDue _ _ =>
              simp only [RfcFormIpReading.ipReading, List.mem_singleton] at h1
              subst h1; rintro ⟨_, bad⟩; cases bad
          | Refused _ =>
            simp only [RfcFormIpReading.ipReading, List.mem_singleton] at h1
            subst h1; rintro ⟨_, bad⟩; cases bad
        | call c =>
          cases c <;> (
            simp only [RfcFormIpReading.ipReading, List.mem_singleton] at h1
            subst h1; rintro ⟨_, bad⟩; cases bad)
      | released =>
        simp only [RfcFormIpReading.ipReading, Option.toList_some, List.mem_singleton] at h1
        subst h1; rintro ⟨_, bad⟩; cases bad
      | _ => simp at h1
    · exact hTail w h2

theorem ipReading_down_no_frame_of_delta {δh : List IpEv}
    (noUnit : IpEvDeltaNoUnit δh) :
    ∀ d ∈ downs δh, ∀ o, RfcFormIpReading.ipReading.down d o → ¬ ∃ f, o = .frame f := by
  intro d hd o hrel
  unfold downs at hd
  rw [List.mem_filterMap] at hd
  obtain ⟨ev, hmem, heq⟩ := hd
  cases ev with
  | down item =>
    simp only [Ev.asDown, Option.some.injEq] at heq
    subst heq
    cases item with
    | unit rd bs => exact False.elim ((noUnit _ hmem).2 ⟨rd, bs, rfl⟩)
    | request _ =>
      rintro ⟨f, rfl⟩
      simp [RfcFormIpReading.ipReading] at hrel
    | refusal _ =>
      rintro ⟨f, rfl⟩
      simp [RfcFormIpReading.ipReading] at hrel
  | _ => simp [Ev.asDown] at heq

private theorem forall₂_append_right_of_prefix {α β : Type} {P : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (hpre : List.Forall₂ P xs₁ ys₁) (hall : List.Forall₂ P (xs₁ ++ xs₂) (ys₁ ++ ys₂)) :
    List.Forall₂ P xs₂ ys₂ := by
  induction hpre with
  | nil => simpa using hall
  | cons _ _ ih =>
    cases hall with
    | cons _ tail => exact ih tail

private theorem forall₂_mem_right {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, P x y := by
  induction h with
  | nil => cases hy
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hy with rfl | htail
    · exact ⟨_, List.mem_cons_self .., hxy⟩
    · obtain ⟨x, hx, hpx⟩ := ih htail
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

/-- Universal provenance-only lift: whenever a transition extends `(l, h)` to
`(l ++ es, h ++ δh)` with `Kept` and `δh` contains no `.above (.unit ..)` or
`.down (.unit ..)`, every appended event avoids all four legacy cache-writing
constructors and `IpNativeRoutes6CleanLog (l ++ es) false` holds directly. -/
theorem ipNativeRoutes6CleanLog_append_of_kept_no_unit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    {l es : List IpEvolvedEv} {h δh : List IpEv}
    (keptBefore : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (keptAfter : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ es) (h ++ δh))
    (cleanBefore : IpNativeRoutes6CleanLog l false)
    (noUnit : IpEvDeltaNoUnit δh) :
    IpNativeRoutes6CleanLog (l ++ es) false := by
  rw [ipNativeRoutes6CleanLog_append]
  refine ⟨cleanBefore, ipNativeRoutes6CleanLog_of_forall_noLegacy fun e he => ?_⟩
  have hAbvEq : es.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading h δh := by
    have h1 := keptAfter.above
    have h2 := keptBefore.above
    change (l ++ es).flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading [] (h ++ δh) at h1
    change l.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading [] h at h2
    rw [List.flatMap_append, tookAbove_append, List.nil_append, h2] at h1
    exact List.append_cancel_left h1
  have hDownForall : List.Forall₂ RfcFormIpReading.ipReading.down
      (downs δh) (es.flatMap (ipEvolvedDown c₀)) := by
    have h1 := keptAfter.down
    have h2 := keptBefore.down
    change List.Forall₂ RfcFormIpReading.ipReading.down (downs (h ++ δh))
      ((l ++ es).flatMap (ipEvolvedDown c₀)) at h1
    change List.Forall₂ RfcFormIpReading.ipReading.down (downs h)
      (l.flatMap (ipEvolvedDown c₀)) at h2
    rw [downs_append, List.flatMap_append] at h1
    exact forall₂_append_right_of_prefix h2 h1
  refine ipEvolvedEvNoLegacyCacheWrite_of_above_down (c₀ := c₀) ?_ ?_
  · intro w hw
    have hmem : w ∈ tookAbove RfcFormIpReading.ipReading h δh := by
      rw [← hAbvEq]; exact List.mem_flatMap.mpr ⟨e, he, hw⟩
    exact ipReading_above_no_send_of_delta noUnit w hmem
  · intro o ho
    have hmem : o ∈ es.flatMap (ipEvolvedDown c₀) := List.mem_flatMap.mpr ⟨e, he, ho⟩
    obtain ⟨d, hd, hrel⟩ := forall₂_mem_right hDownForall hmem
    exact ipReading_down_no_frame_of_delta noUnit d hd o hrel

/-! ### Clean native routed relation and run witness -/

/-- State-level route-cache clean native routed IP relation: pairs
`IpNativeEvolvedAt` with clean-log provenance `IpNativeRoutes6CleanLog l false`. -/
structure IpNativeCleanAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st
  cleanLog : IpNativeRoutes6CleanLog l false

/-- Public route-cache clean native routed IP relation covering all `68..65535`
device MTUs and arbitrary live static routes. -/
def IpNativeCleanRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

theorem IpNativeCleanAt.toEvolvedAt
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st :=
  atC.atSt

theorem IpNativeCleanRel.toEvolvedRel
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h :=
  let ⟨c, e4, e6, r4, r6, st, atC⟩ := rel
  ⟨c, e4, e6, r4, r6, st, atC.atSt⟩

theorem IpNativeCleanRel.cleanLog
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeRoutes6CleanLog l false :=
  let ⟨_, _, _, _, _, _, atC⟩ := rel
  atC.cleanLog

/-- Explicit step-by-step clean run witness derived directly from `IpNativeCleanAt`. -/
theorem IpNativeCleanAt.toCleanRuns
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeCleanStep c₀) l st :=
  ipNativeEvolvedRuns_toCleanRuns atC.atSt.runs atC.cleanLog

/-- Unconditional derivation of `IpNativeStaticRoutes6Clean` from `IpNativeCleanAt`,
with zero `cleanSteps` premise. -/
theorem IpNativeCleanAt.routes6Clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeStaticRoutes6Clean r6 st.q.paths := by
  rw [← atC.atSt.routes6Eq]
  exact ipNativeEvolvedRuns_routes6Clean_of_cleanLog atC.atSt.runs atC.cleanLog

/-- Lift any `IpNativeEvolvedRel` transition extending `(l, h)` by a unit-free
delta `δh` directly into `IpNativeCleanRel`. -/
theorem ipNativeCleanRel_lift_of_no_unit_delta
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s s' : StackDriven.IpState R MB} {l es : List IpEvolvedEv} {h δh : List IpEv}
    (before : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (after : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ δh))
    (noUnit : IpEvDeltaNoUnit δh) :
    IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ δh) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt'⟩ := after
  exact ⟨c, e4, e6, r4, r6, st, ⟨atSt',
    ipNativeRoutes6CleanLog_append_of_kept_no_unit before.toEvolvedRel.kept atSt'.kept
      before.cleanLog noUnit⟩⟩

/-! ### Builder initialization and projections -/

/-- Actual `InterfaceOf.new` builder initialization into `IpNativeCleanRel` at
the empty log `l = []` and empty history `h = []`. -/
theorem ipNativeCleanRel_start_of_iface_new {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧
      68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      IpPayloadFitsMtu s.stack.ip ∧
      IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback
      let six₀ := RfcFormIpReading.ipSixOf 0#u128 []
      let q₀ := { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) six₀ with
        loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val }
      IpNativeCleanRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] [] ∧
      (576 ≤ s.cx.device_ip_mtu.val →
        IpEvolvedRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] []) := by
  obtain ⟨mtu, loopback, hMtuVal, h68, hHi, hRoom, hPay, hEgress, hStart, hEvolved⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports dev dev' now s hNew
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := hStart
  exact ⟨mtu, loopback, hMtuVal, h68, hHi, hRoom, hPay, hEgress,
    ⟨c, e4, e6, r4, r6, st, ⟨atSt, trivial⟩⟩, hEvolved⟩

theorem IpNativeCleanRel.kept
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h :=
  rel.toEvolvedRel.kept

theorem IpNativeCleanRel.egressMtu
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpEgressMtu c₀.mtu s :=
  rel.toEvolvedRel.egressMtu

theorem IpNativeCleanRel.now_below_max
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.now.val < U64.max :=
  rel.toEvolvedRel.now_below_max

theorem IpNativeCleanRel.clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l :=
  rel.toEvolvedRel.clock

theorem IpNativeCleanRel.device_mtu_floor_68
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    68 ≤ s.host.config.mtu.val ∧ s.host.config.mtu.val ≤ 65535 :=
  rel.toEvolvedRel.device_mtu_floor_68

theorem IpNativeCleanRel.v6_transport_from_below
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    {pr : U8} {dg : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h :=
  rel.toEvolvedRel.v6_transport_from_below handed v6

theorem IpNativeCleanRel.stack_copied_udpSourcesValid
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (returned : Stack.copied before = ok out) :
    StackUdpSourcesValid out :=
  rel.toEvolvedRel.stack_copied_udpSourcesValid returned

end RouteCacheCleanRel

#print axioms ipEvolvedLogHasRoutes6_eq_of_runs
#print axioms ipNativeEvolvedRuns_toCleanRuns
#print axioms ipNativeEvolvedRuns_routes6Clean_of_cleanLog
#print axioms ipEvolvedEvNoLegacyCacheWrite_of_above_down
#print axioms ipNativeRoutes6CleanLog_append_of_kept_no_unit
#print axioms IpNativeCleanAt.toCleanRuns
#print axioms IpNativeCleanAt.routes6Clean
#print axioms ipNativeCleanRel_lift_of_no_unit_delta
#print axioms ipNativeCleanRel_start_of_iface_new

end StackGlue.Poll
