import IpLayer.Top.Runs.Setting
import IpLayer.Top.Runs.StoredFragments4

/-! # A log with no Redirect learns no IPv4 route -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

/-- `q'` stores no Redirect, and has no IPv4 route `q` had not unless a message was `sent`. -/
structure NoRedirectTo (sent : Prop) (q q' : Whole.State) : Prop where
  stored : ReasmNoRedirect4 q'.reasm
  routes : ¬ sent → ∀ e ∈ q'.paths.routes, e.key.ipv6 = false → e ∈ q.paths.routes

/-- A host event sends a message of its own or one of the upper layer. -/
def sendsMessage : Whole.Ev → Prop
  | .send4 .. | .send6 .. | .out .. => True
  | _ => False

/-- The IPv4 packets a host event takes from the link are no Redirects. -/
def PlainInput (ev : Whole.Ev) : Prop :=
  ∀ cfg ch p link, .input (.ipv4 p link) ∈ (whole (.fixed cfg) ch).below ev → ¬ IsRedirect4 p

variable {cfg wide : HostConfig} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev}

theorem wholeStep_noRedirect (stored : ReasmNoRedirect4 q.reasm) (plain : PlainInput ev)
    (step : Whole.Step cfg ch q ev q') : NoRedirectTo (sendsMessage ev) q q' where
  stored := wholeStep_stored stored (by rintro _ p link rfl; exact plain cfg ch p link (.head _)) step
  routes quiet e member _ := by
    rcases wholeStep_routes step with caches | same
    · cases ev with
      | send4 | send6 | out => exact absurd trivial quiet
      | icmp4 _ p link => exact absurd caches (plain cfg ch p link (.head _))
      | completeReasmIcmp4 =>
        obtain ⟨facts⟩ := step_complete_reasm_icmp4_facts step
        obtain ⟨_, _, _, _, rfl⟩ := facts.key_v4
        exact absurd (facts.full_eq ▸ caches)
          ((stored _ _ _ _ _ facts.mem).rejoined facts.finished facts.reassembles)
      | _ => exact caches.elim
    · exact same ▸ member

theorem takenStep_noRedirect (stored : ReasmNoRedirect4 q.reasm) (plain : PlainInput ev)
    (step : TakenStep wide cfg ch q ev q') : NoRedirectTo (sendsMessage ev) q q' := by
  cases error : sendsError6 ev with
  | false => exact wholeStep_noRedirect stored plain (takenStep_plain error step)
  | true =>
    refine ⟨fun _ _ _ _ _ member => stored _ _ _ _ _ (takenStep_error_reasm error step _ member), fun quiet e member _ => ?_⟩
    rcases takenStep_routes step with caches | same
    · cases ev <;> first | exact caches.elim | cases error
    · exact same ▸ member

theorem hostStep_noRedirect {H : Hosts} (stored : ReasmNoRedirect4 q.reasm) (plain : PlainInput ev)
    (quiet : ¬ ev.SetsHost) (step : HostStep H ch q ev q') : NoRedirectTo (sendsMessage ev) q q' := by
  by_cases settings : ev.Reconfig
  · refine ⟨(step.reconfig_frame settings).1 ▸ stored, fun _ e member _ => ?_⟩
    cases ev with
    | linkMtu | linkAddress =>
      rcases step with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact member
      · exact (List.mem_filter.mp member).1
    | setGateway4 => exact absurd trivial quiet
    | _ => exact settings.elim
  · exact wholeStep_noRedirect stored plain ((hostStep_iff settings).1 step)

theorem NoRedirectTo.imp {sent sent' : Prop} (kept : NoRedirectTo sent q q') (from_ : sent → sent') :
    NoRedirectTo sent' q q' :=
  ⟨kept.stored, fun quiet => kept.routes (quiet ∘ from_)⟩

/-- A native event takes no Redirect from the link. -/
def TakesNoRedirect (c₀ : Config) (ev : IpNativeRoutedEv) : Prop :=
  ∀ p link, .input (.ipv4 p link) ∈ ipNativeRoutedBelow c₀ ev → ¬ IsRedirect4 p

/-- A native event takes no message from the upper layer to send, and gives the link none. -/
def SendsNothing (c₀ : Config) (ev : IpNativeRoutedEv) : Prop :=
  (∀ request, .send request ∉ ipNativeRoutedAbove c₀ ev) ∧ ∀ frame, .frame frame ∉ ipNativeRoutedDown c₀ ev

variable {c₀ : Config} {st st' : IpEvolvedState}

theorem ipEvolvedStep_noRedirect {ev : IpEvolvedEv} (stored : ReasmNoRedirect4 st.q.reasm)
    (plain : TakesNoRedirect c₀ (.evolved ev)) (step : IpEvolvedStep c₀ st ev st') :
    NoRedirectTo (¬ SendsNothing c₀ (.evolved ev)) st.q st'.q := by
  have loud {ev : Whole.Ev} (sends : sendsMessage ev) :
      ¬ SendsNothing c₀ (.evolved (.normal ev)) := by
    rintro ⟨above, down⟩
    cases ev <;> first | exact sends.elim | exact above _ (.head _) | exact down _ (.head _)
  have wrapped {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
      (step : Whole.Step cfg ipChoices q ev q') (same : q.reasm = st.q.reasm) (sends : sendsMessage ev) :
      ReasmNoRedirect4 q'.reasm :=
    wholeStep_stored (same ▸ stored) (by rintro _ _ _ rfl; exact sends.elim) step
  cases ev with
  | normal ev =>
    obtain ⟨⟨quiet, _, host, rfl⟩, -⟩ := step
    exact (hostStep_noRedirect stored (fun _ _ => plain) quiet host).imp loud
  | routed ev =>
    obtain ⟨_, _, _, _, _, _, whole, rfl⟩ := step
    exact (wholeStep_noRedirect stored (fun _ _ => plain) whole).imp loud
  | taken ev =>
    obtain ⟨_, _, _, _, _, _, _, taken, rfl⟩ := step
    exact (takenStep_noRedirect stored (fun _ _ => plain) taken).imp loud
  | routedWrap4 ev =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
    have kept := wrapped whole rfl trivial
    exact ⟨kept, fun quiet => absurd (loud (ev := .send4 ..) trivial) quiet⟩
  | routedWrap6 ev =>
    obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
    have kept := wrapped whole rfl trivial
    exact ⟨kept, fun quiet => absurd (loud (ev := .send6 ..) trivial) quiet⟩
  | commit change =>
    obtain ⟨fits, rfl⟩ := step
    refine ⟨stored, fun _ e member _ => ?_⟩
    simp only [IpCommit.state, redirectRoutes, Option.mem_toList, Option.map_eq_some_iff] at member
    obtain ⟨⟨rs, rd, rt, rg⟩, learned, rfl⟩ := member
    exact List.mem_of_find?_eq_some (fits.inForce rs rd rt rg (Option.filter_eq_some_iff.mp learned).1)
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := step; exact ⟨stored, fun _ _ member _ => member⟩
    | group => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨stored, fun _ _ member _ => member⟩
    | timeout _ ok =>
      obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
      cases ok <;> exact ⟨stored, fun _ _ member _ => member⟩
  | configuredOut => obtain ⟨_, _, _, _, _, rfl⟩ := step; exact ⟨stored, fun _ _ member _ => member⟩
  | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact ⟨stored, fun _ _ member _ => member⟩
  | configuredExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact ⟨fun _ _ _ _ _ member => stored _ _ _ _ _ (List.mem_filter.mp member).1, fun _ _ member _ => member⟩
  | configuredReconfig6 =>
    obtain ⟨_, _, _, cases⟩ := step
    rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨stored, fun _ _ member _ => (List.mem_filter.mp member).1⟩

/-- A native event that takes no Redirect stores none; and if it sends nothing, every IPv4 route
after it was there before. -/
theorem ipNativeRoutedStep_noRedirect {ev : IpNativeRoutedEv} (stored : ReasmNoRedirect4 st.q.reasm)
    (plain : TakesNoRedirect c₀ ev) (step : IpNativeRoutedStep c₀ st ev st') :
    NoRedirectTo (¬ SendsNothing c₀ ev) st.q st'.q := by
  cases ev with
  | evolved => exact ipEvolvedStep_noRedirect stored plain step.1
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact ⟨fun _ _ _ _ _ member => stored _ _ _ _ _ (List.mem_filter.mp member).1, fun _ _ member _ => member⟩
  | routedRedirect4 _ k p link =>
    cases k with
    | none =>
      obtain ⟨icmp, _, _, _, _, _, _, answer, _, _, rfl⟩ := step
      have same := (answer4_routes icmp answer.2).resolve_left (plain p link (.head _))
      exact ⟨stored, fun _ _ member _ => same ▸ member⟩
    | some =>
      obtain ⟨_, _, _, _, _, _, _, member, ⟨_, _, _, _, rfl⟩, finished, _, joined, _, rfl, _, icmp, _, _, _, answer,
        _, _, rfl⟩ := step
      have same := (answer4_routes icmp answer.2).resolve_left
        ((stored _ _ _ _ _ member).rejoined finished joined)
      exact ⟨fun _ _ _ _ _ member => stored _ _ _ _ _ (List.mem_filter.mp member).1,
        fun _ _ member _ => same ▸ member⟩

theorem ipEvolvedStart_stored {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} (start : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st) : ReasmNoRedirect4 st.q.reasm := by
  rw [show st.q.reasm = [] by grind [ipEvolvedStart, Whole.State.Initial]]
  exact fun _ _ _ _ _ member => nomatch member

/-- Over a log that takes no Redirect, none is stored. -/
theorem ipNativeRoutedRuns_stored {init : IpEvolvedState → Prop} {log : List IpNativeRoutedEv}
    (start : ∀ st, init st → ReasmNoRedirect4 st.q.reasm)
    (runs : Machines.Rfc.Runs init (IpNativeRoutedStep c₀) log st)
    (plain : ∀ ev ∈ log, TakesNoRedirect c₀ ev) : ReasmNoRedirect4 st.q.reasm := by
  induction runs with
  | nil begins => exact start _ begins
  | snoc _ step ih =>
    exact (ipNativeRoutedStep_noRedirect (ih fun ev member => plain ev (List.mem_append_left _ member))
      (plain _ (by simp)) step).stored

/-- Over events that take no Redirect and send nothing, every IPv4 route after was there before. -/
theorem ipNativeRoutedRuns_routes {log : List IpNativeRoutedEv} (stored : ReasmNoRedirect4 st.q.reasm)
    (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) log st')
    (plain : ∀ ev ∈ log, TakesNoRedirect c₀ ev) (quiet : ∀ ev ∈ log, SendsNothing c₀ ev) :
    ∀ e ∈ st'.q.paths.routes, e.key.ipv6 = false → e ∈ st.q.paths.routes := by
  induction runs with
  | nil same => subst same; exact fun _ member _ => member
  | snoc before step ih =>
    have plain' := fun ev member => plain ev (List.mem_append_left _ member)
    have now := ipNativeRoutedStep_noRedirect
      (ipNativeRoutedRuns_stored (by rintro _ rfl; exact stored) before plain') (plain _ (by simp)) step
    exact fun e member v4 => ih plain' (fun ev member => quiet ev (List.mem_append_left _ member)) e
      (now.routes (not_not.mpr (quiet _ (by simp))) e member v4) v4

end IpLayerTop
