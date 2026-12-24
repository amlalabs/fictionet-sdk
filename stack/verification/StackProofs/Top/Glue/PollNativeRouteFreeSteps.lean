import IpLayer.Top.Fragment.Arrive6Shows
import IpLayer.Top.Routed.Event6
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec

/-! # The steps of an IPv6 arrival, on a host with no static route

IP says what an arrival does in the steps of a host with static routes (`IpNativeRoutedStep`). With no IPv4 route each
of them is a step of `IpEvolvedStep` that shows the same (`Alike`), and so is a run of them. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {now : U64} {p : List UInt8}

/-- An event of an IPv6 packet's arrival at `now`: one between two calls, or the packet's own. -/
def Arrived6 (now : U64) (e : IpNativeRoutedEv) : Prop :=
  Between now.val e ∨ ∃ ev address router, ¬ ev.Reconfig ∧ e = routedEv ev now address router

/-- The events of a fragment's arrival. -/
theorem _root_.IpLayerTop.Fragment6.events {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosted : Hosted} {group : Bool} {a s'}
    {es : List IpNativeRoutedEv} (post : Fragment6 mem c₀ hosted now p group st a s' es st') :
    ∀ e ∈ es, Arrived6 now e := by
  intro e member
  cases post with
  | dropped _ quiet kind =>
    rcases List.mem_append.mp member with early | last
    · exact .inl (quiet e early)
    · exact .inr ⟨_, _, _, by rcases kind with rfl | rfl <;> exact id, List.mem_singleton.mp last⟩
  | kept _ quiet _ rest =>
    obtain ⟨turns, after, _, rfl, _, each, last⟩ := rest
    rcases List.mem_append.mp member with early | later
    · exact .inl (quiet e early)
    rcases List.mem_cons.mp later with rfl | later
    · exact .inr ⟨_, _, _, id, rfl⟩
    rcases List.mem_append.mp later with turn | ending
    · exact (each e turn).imp_right fun ⟨_, _, _, _, _, is_⟩ => ⟨_, _, _, id, is_⟩
    rcases last with ⟨_, rfl, _⟩ | ⟨_, _, room, _, ev, router, rfl, _, inside, ends, _⟩ | ⟨_, rfl, _⟩
    · cases ending
    · rcases List.mem_append.mp ending with early | last
      · exact .inl (inside e early)
      · exact .inr ⟨ev, _, router, by cases ev <;> first | exact id | exact ends.elim, List.mem_singleton.mp last⟩
    · cases ending

/-- The events `fs` show what the events `es` show, at the same times. -/
structure Alike (c₀ : Config) (es : List IpNativeRoutedEv) (fs : List IpEvolvedEv) : Prop where
  below : fs.flatMap (ipEvolvedBelow c₀) = es.flatMap (ipNativeRoutedBelow c₀)
  above : fs.flatMap (ipEvolvedAbove c₀) = es.flatMap (ipNativeRoutedAbove c₀)
  up : fs.flatMap (ipEvolvedUp c₀) = es.flatMap (ipNativeRoutedUp c₀)
  down : fs.flatMap (ipEvolvedDown c₀) = es.flatMap (ipNativeRoutedDown c₀)
  time : fs.map (ipEvolvedTime c₀) = es.map (ipNativeRoutedTime c₀)

theorem Alike.append {es es' : List IpNativeRoutedEv} {fs fs' : List IpEvolvedEv} (one : Alike c₀ es fs)
    (two : Alike c₀ es' fs') : Alike c₀ (es ++ es') (fs ++ fs') where
  below := by rw [List.flatMap_append, List.flatMap_append, one.below, two.below]
  above := by rw [List.flatMap_append, List.flatMap_append, one.above, two.above]
  up := by rw [List.flatMap_append, List.flatMap_append, one.up, two.up]
  down := by rw [List.flatMap_append, List.flatMap_append, one.down, two.down]
  time := by rw [List.map_append, List.map_append, one.time, two.time]

/-- With no route the host takes in no address. -/
theorem takenFor4_free (free : st.routes4 = []) (at_ : U64) : (st.takenFor4 at_ p).v4 = none := by
  have takes : ∀ d, st.takes4 at_ d = false := fun d => by simp [IpEvolvedState.takes4, free, selectRoute4_nil]
  simp [IpEvolvedState.takenFor4, takes]

theorem takenFor6_free (free : st.routes6 = []) (at_ : U64) : st.takenFor6 c₀ at_ p = {} := by
  have takes : ∀ d, st.takes6 at_ d = false := fun d => by simp [IpEvolvedState.takes6, free, selectRoute6_nil]
  simp [IpEvolvedState.takenFor6, takes]

/-- An event with a step of the rules in it leaves the static IPv4 routes. -/
theorem evolvedStep_keeps_routes4 {ev : IpEvolvedEv} (rule : (IpNativeRoutedEv.evolved ev).rule.isSome)
    (step : IpEvolvedStep c₀ st ev st') : st'.routes4 = st.routes4 := by
  cases ev with
  | normal => obtain ⟨⟨-, _, -, rfl⟩, -⟩ := step; rfl
  | routed => obtain ⟨-, -, -, -, -, _, -, rfl⟩ := step; rfl
  | taken => obtain ⟨-, -, -, -, -, -, _, -, rfl⟩ := step; rfl
  | routedWrap4 =>
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, ⟨-, -, rfl⟩ | ⟨-, _, _, _, _, -, -, -, -, -, rfl⟩⟩ := step <;> rfl
  | routedWrap6 => obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := step; rfl
  | configuredReconfig6 => obtain ⟨-, -, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩ := step <;> rfl
  | commit | setting | configuredOut | configuredOutUnsent | configuredExpire4 => cases rule

/-- An event of an arrival has a step of the rules in it, or ends an IPv4 reassembly by the timeout. -/
theorem Arrived6.kind {e : IpNativeRoutedEv} (event : Arrived6 now e) :
    (∃ ev, e = .evolved ev ∧ e.rule.isSome) ∨ ∃ at_ k owe, e = .orderedExpire4 at_ k owe := by
  rcases event with between | ⟨ev, address, router, -, rfl⟩
  · cases e with
    | evolved ev => exact .inl ⟨ev, rfl, by cases ev <;> first | rfl | exact between.elim⟩
    | orderedExpire4 => exact .inr ⟨_, _, _, rfl⟩
    | routedRedirect4 => exact between.elim
  · refine .inl ⟨(match routedEv ev now address router with | .evolved ev => ev | _ => .normal ev), ?_, ?_⟩
    · unfold routedEv
      split <;> [rfl; (cases router <;> rfl)]
    · rw [routedEv_reads]; rfl

/-- A step of the arrival is one of `IpEvolvedStep`. The end of an IPv4 reassembly that is silent since the source is an
address of the host is a plain step of the host, any other end the one by the timeout. -/
theorem step_free {e : IpNativeRoutedEv} (event : Arrived6 now e) (free : st.routes4 = [])
    (step : IpNativeRoutedStep c₀ st e st') :
    ∃ e', Alike c₀ [e] [e'] ∧ IpEvolvedStep c₀ st e' st' ∧ st'.routes4 = [] := by
  rcases event.kind with ⟨ev, rfl, rule⟩ | ⟨at_, k, owe, rfl⟩
  · exact ⟨ev, ⟨rfl, rfl, rfl, rfl, rfl⟩, step.1, (evolvedStep_keeps_routes4 rule step.1).trans free⟩
  obtain ⟨r, member, four, due, open_, reply, same⟩ := step
  have routes : st'.routes4 = [] := by rw [same]; exact free
  by_cases own : owe = [] ∧ ∃ z, r.zero = some z ∧ (st.hostConfig c₀).rejectOwnSource4 = true ∧
      (st.hostConfig c₀).local4 (source4 z.invoking) = true
  · obtain ⟨rfl, z, zero, own⟩ := own
    refine ⟨.normal (.expireReasm4 at_ k []), ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, routes⟩
    rw [same]
    exact .normal id _ id
      ⟨r, member, four, due, open_, .inl ⟨rfl, .inr (.inr (.inr ⟨z, zero, .inl (.inr own)⟩))⟩, rfl⟩
  refine ⟨.configuredExpire4 at_ k owe, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨r, member, four, due, open_, ?_, same⟩, routes⟩
  rw [free] at reply ⊢
  rcases reply with ⟨rfl, quiet⟩ | ⟨z, zero, whole, room, mine, reply⟩
  · refine .inl ⟨rfl, quiet.imp_right (.imp_right (.imp_right ?_))⟩
    rintro ⟨z, zero, mine | ⟨clock, _, named, _⟩ | ⟨_, quiet⟩⟩
    · exact absurd ⟨rfl, z, zero, mine⟩ own
    · rw [takenFor4_free free] at named
      cases named
    · rw [free] at quiet
      exact ⟨z, zero, quiet.imp_right fun no ⟨fs, reply⟩ =>
        no ⟨fs, (orderedExpire4ReplyOk_nil_iff _ _ _ _ _ _ _).mpr reply⟩⟩
  · exact .inr ⟨z, zero, whole, room, mine, (orderedExpire4ReplyOk_nil_iff _ _ _ _ _ _ _).mp reply⟩

/-- So is a run. -/
theorem runs_free {es : List IpNativeRoutedEv} (events : ∀ e ∈ es, Arrived6 now e) (free : st.routes4 = [])
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') :
    ∃ fs, Alike c₀ es fs ∧ Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) fs st' ∧ st'.routes4 = [] := by
  induction run with
  | nil same => exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, .nil same, same ▸ free⟩
  | snoc _ step ih =>
    obtain ⟨fs, alike, run, routes⟩ := ih fun e inside => events e (List.mem_append_left _ inside)
    obtain ⟨e', same, step, routes⟩ := step_free (events _ (by simp)) routes step
    exact ⟨fs ++ [e'], alike.append same, run.snoc step, routes⟩

#print axioms IpLayerTop.Fragment6.events
#print axioms step_free
#print axioms runs_free

end StackGlue.Poll
