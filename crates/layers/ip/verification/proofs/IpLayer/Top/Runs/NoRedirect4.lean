import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.Began4
import IpLayer.Top.Runs.CachedRoutes

/-! # A log with no Redirect learns no IPv4 route

The packets that began the open reassemblies came (`Began4`), so while no Redirect came none is put together. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {came : List Whole.Below} {q q' : Whole.State} {ev : Whole.Ev}

/-- No IPv4 packet of `came` is a Redirect. -/
def Plain4 (came : List Whole.Below) : Prop := ∀ p link, .input (.ipv4 p link) ∈ came → ¬ IsRedirect4 p

/-- **From packets that are no Redirects none is put together.** -/
theorem Began4.no_redirect (began : Began4 came q) (plain : Plain4 came) {k : Key} {r : Reassembly} {n code : Nat} {z : Zero}
    {body : List UInt8} (held : (k, r) ∈ q.reasm) (v4 : ∃ s d pr i, k = .v4 s d pr i) (finished : Finished r n z)
    (joined : Reassembles r.fragments n body) : ¬ IsRedirect4 (reassembledEcn4 z.header n code ++ body) := by
  rintro ⟨icmp, first⟩
  have same := (began.reassembled held v4 finished.2.2 n code body).1
  obtain ⟨began, all, -⟩ := began k r held v4
  obtain ⟨_, p, _, _, _, rfl, ⟨_, _, ihl, total, whole, _⟩, _⟩ := began z finished.2.2
  have width : (header4 p).length = v4Ihl p * 4 := by unfold header4; rw [List.length_take]; omega
  obtain ⟨long, kept⟩ := reassembledEcn4_octets (h := header4 p) (by omega) n code
  have header : v4HeaderLen (reassembledEcn4 (header4 p) n code ++ body) = (reassembledEcn4 (header4 p) n code).length := by
    rw [long, width, v4HeaderLen, v4Ihl, v4Ihl, byteAt, byteAt, List.getElem?_append_left (by omega), kept 0 (.inl rfl),
      header4, List.getElem?_take_of_lt (by omega)]
  have begins : body[0]? = some 5 := by
    simp only [zero4of] at first
    rw [header, byteAt, List.getElem?_append_right le_rfl, Nat.sub_self] at first
    cases octet : body[0]? <;> simp_all [← UInt8.toNat_inj]
  obtain ⟨_, member, holds⟩ := joined.2 0 5 begins
  obtain ⟨part, link, input, key, rfl⟩ := all _ member
  refine plain part link input ⟨(same part key).2.2.symm.trans icmp, ?_⟩
  simp only [Fragment.byteAt, piece4, payload4, slice, List.getElem?_take, List.getElem?_drop] at holds
  unfold byteAt v4HeaderLen
  grind

/-- No Redirect came for a reassembly of the state. -/
def ReasmNoRedirect4 (q : Whole.State) : Prop := ∃ came, Began4 came q ∧ Plain4 came

/-- So none is put together from them. -/
theorem ReasmNoRedirect4.joined (stored : ReasmNoRedirect4 q) {p : List UInt8} {k : Key} {r : Reassembly} {n code : Nat}
    {z : Zero} {body : List UInt8} (held : (k, r) ∈ q.reasm) (v4 : ∃ s d pr i, k = .v4 s d pr i) (finished : Finished r n z)
    (joined : Reassembles r.fragments n body) (is : p = reassembledEcn4 z.header n code ++ body) : ¬ IsRedirect4 p :=
  let ⟨_, began, plain⟩ := stored
  is ▸ began.no_redirect plain held v4 finished joined

theorem isRedirect4_of_payload {p : List UInt8} (icmp : v4Protocol p = 1) (first : byteAt (payload4 p) 0 = 5) : IsRedirect4 p := by
  refine ⟨icmp, (byteAt_payload4 (Nat.pos_of_ne_zero fun none_ => ?_)).symm.trans first⟩
  rw [List.length_eq_zero_iff.mp none_] at first
  cases first

/-- `q'` has no IPv4 route that `q` had not. -/
def NoNewRoute4 (q q' : Whole.State) : Prop := ∀ e ∈ q'.paths.routes, e.key.ipv6 = false → e ∈ q.paths.routes

/-- A host event sends a message of its own or one of the upper layer, or sets the default router. -/
def sendsOrRoutes : Whole.Ev → Prop
  | .send4 .. | .send6 .. | .out .. | .setGateway4 .. => True
  | _ => False

/-- A native event takes no Redirect. -/
def TakesNoRedirect (c₀ : Config) (ev : IpNativeRoutedEv) : Prop := Plain4 (ipNativeRoutedTakes c₀ ev)

/-- A native event sends no message, and sets no default router. -/
def SendsNothing (ev : IpNativeRoutedEv) : Prop := ∀ whole address, ev.rule = some (whole, address) → ¬ sendsOrRoutes whole

variable {cfg wide : HostConfig} {c₀ : Config} {st st' : IpEvolvedState}

private theorem wholeStep_route4 (stored : ReasmNoRedirect4 q) (plain : TakesNoRedirect c₀ (.evolved (.normal ev)))
    (quiet : ¬ sendsOrRoutes ev) (step : Whole.Step cfg ipChoices q ev q') : NoNewRoute4 q q' := by
  intro e member _
  rcases wholeStep_routes step with caches | same
  · cases ev with
    | send4 | send6 | out => exact absurd trivial quiet
    | icmp4 _ p link => exact absurd caches (plain p link (.head _))
    | completeReasmIcmp4 =>
      obtain ⟨facts⟩ := step_complete_reasm_icmp4_facts step
      obtain ⟨_, began, plain⟩ := stored
      exact absurd (facts.full_eq ▸ caches)
        (began.no_redirect plain facts.mem facts.key_v4 facts.finished facts.reassembles)
    | _ => exact caches.elim
  · exact same member

private theorem takenStep_route4 (stored : ReasmNoRedirect4 q) (plain : TakesNoRedirect c₀ (.evolved (.normal ev)))
    (quiet : ¬ sendsOrRoutes ev) (step : TakenStep wide cfg ipChoices q ev q') : NoNewRoute4 q q' := by
  cases error : sendsError6 ev with
  | false => exact wholeStep_route4 stored plain quiet (takenStep_plain error step)
  | true =>
    intro e member _
    rcases takenStep_routes step with caches | same
    · cases ev <;> first | exact caches.elim | cases error
    · exact same member

private theorem ipEvolvedStep_route4 {ev : IpEvolvedEv} (stored : ReasmNoRedirect4 st.q)
    (plain : TakesNoRedirect c₀ (.evolved ev)) (quiet : SendsNothing (.evolved ev)) (step : IpEvolvedStep c₀ st ev st') :
    NoNewRoute4 st.q st'.q := by
  cases ev with
  | normal ev =>
    obtain ⟨⟨_, _, ⟨_, host, rfl⟩, rfl⟩, -⟩ := step
    by_cases settings : ev.Reconfig
    · intro e member _
      cases ev with
      | linkMtu | linkAddress =>
        rcases host with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact member
        · exact (List.mem_filter.mp member).1
      | setGateway4 => exact absurd trivial (quiet _ _ rfl)
      | _ => exact settings.elim
    · exact (wholeStep_route4 (q := { st.q with sent4 := [] }) stored plain (quiet _ _ rfl) ((hostStep_iff settings).1 host) :)
  | routed =>
    obtain ⟨_, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
    exact (wholeStep_route4 (q := { st.q with sent4 := [] }) stored plain (quiet _ _ rfl) whole :)
  | taken =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, rfl⟩, rfl⟩ := step
    exact (takenStep_route4 (q := { st.q with sent4 := [] }) stored plain (quiet _ _ rfl) taken :)
  | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; exact absurd trivial (quiet _ _ rfl)
  | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; exact absurd trivial (quiet _ _ rfl)
  | commit =>
    obtain ⟨fits, rfl⟩ := step
    intro e member _
    simp only [IpCommit.state, redirectRoutes, Option.mem_toList, Option.map_eq_some_iff] at member
    obtain ⟨⟨rs, rd, rt, rg⟩, learned, rfl⟩ := member
    exact List.mem_of_find?_eq_some (fits.inForce rs rd rt rg (Option.filter_eq_some_iff.mp learned).1)
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := step; exact fun _ member _ => member
    | group => obtain ⟨_, rfl⟩ := step; exact fun _ member _ => member
    | timeout _ ok =>
      obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
      cases ok <;> exact fun _ member _ => member
  | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact fun _ member _ => member
  | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact fun _ member _ => member
  | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact fun _ member _ => member
  | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact fun _ member _ => member
  | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact fun _ member _ => member
  | configuredReconfig6 =>
    obtain ⟨_, _, _, _, cases⟩ := step
    rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun _ member _ => (List.mem_filter.mp member).1

/-- After a native event that takes no Redirect and sends nothing, every IPv4 route was there before. -/
theorem ipNativeRoutedStep_route4 {ev : IpNativeRoutedEv} (stored : ReasmNoRedirect4 st.q) (plain : TakesNoRedirect c₀ ev)
    (quiet : SendsNothing ev) (step : IpNativeRoutedStep c₀ st ev st') : NoNewRoute4 st.q st'.q := by
  cases ev with
  | evolved => exact ipEvolvedStep_route4 stored plain quiet step.1
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact fun _ member _ => member
  | inHost =>
    obtain ⟨start, _, move, rfl⟩ := step.inside
    exact (takenStep_route4 (q := { start.state st.q with sent4 := [] }) stored plain (quiet _ _ rfl) move.step :)
  | routedRedirect4 _ k p link =>
    cases k with
    | none =>
      obtain ⟨icmp, _, _, _, _, _, _, answer, _, _, rfl⟩ := step
      have same := (answer4_routes icmp answer.2).resolve_left (plain p link (.head _))
      exact fun _ member _ => same ▸ member
    | some =>
      obtain ⟨_, _, _, _, _, _, _, member, v4, finished, _, joined, _, rfl, _, icmp, _, _, _, answer, _, _, rfl⟩ := step
      obtain ⟨_, began, plain⟩ := stored
      have same := (answer4_routes icmp answer.2).resolve_left (began.no_redirect plain member v4 finished joined)
      exact fun _ member _ => same ▸ member

theorem ReasmNoRedirect4.step {ev : IpNativeRoutedEv} (stored : ReasmNoRedirect4 st.q) (plain : TakesNoRedirect c₀ ev)
    (step : IpNativeRoutedStep c₀ st ev st') : ReasmNoRedirect4 st'.q := by
  obtain ⟨came, began, before⟩ := stored
  exact ⟨_, ipNativeRoutedStep_began4 began step, fun p link input =>
    (List.mem_append.mp input).elim (before p link) fun new => plain p link (gathers4_taken c₀ ev new)⟩

/-- Over a log that takes no Redirect, none is stored. -/
theorem ipNativeRoutedRuns_stored {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (plain : ∀ ev ∈ log, TakesNoRedirect c₀ ev) : ReasmNoRedirect4 st.q :=
  ⟨_, ipNativeRoutedRuns_began4 runs, fun p link input => by
    obtain ⟨ev, inside, shown⟩ := List.mem_flatMap.mp input
    exact plain ev inside p link (gathers4_taken c₀ ev shown)⟩

/-- Over events that take no Redirect and send nothing, every IPv4 route after was there before. -/
theorem ipNativeRoutedRuns_route4 {log : List IpNativeRoutedEv} (stored : ReasmNoRedirect4 st.q)
    (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) log st') (plain : ∀ ev ∈ log, TakesNoRedirect c₀ ev)
    (quiet : ∀ ev ∈ log, SendsNothing ev) : NoNewRoute4 st.q st'.q := by
  suffices both : ReasmNoRedirect4 st'.q ∧ NoNewRoute4 st.q st'.q from both.2
  induction runs with
  | nil same => subst same; exact ⟨stored, fun _ member _ => member⟩
  | snoc _ step ih =>
    obtain ⟨stored, before⟩ := ih (fun ev member => plain ev (List.mem_append_left _ member))
      fun ev member => quiet ev (List.mem_append_left _ member)
    have plain := plain _ (List.mem_append_right _ (.head _))
    exact ⟨stored.step plain step, fun e member v4 =>
      before e (ipNativeRoutedStep_route4 stored plain (quiet _ (List.mem_append_right _ (.head _))) step e member v4) v4⟩

end IpLayerTop
