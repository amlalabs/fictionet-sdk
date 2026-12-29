import IpLayer.Top.Runs.AnyStart
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import StackProofs.Top.Glue.PollReceivePrep

/-! Exact IP history and stack fields after native route configuration. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip IpLayerSend
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- A related native IP clock lies below the time sentinel. -/
theorem IpEvolvedRel.now_below_max
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpEvolvedRel c e4 g4 g6 six ctor ip log h) :
    ip.host.now.val < U64.max := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := related
  exact atIp.inv.nowBelowMax

open Machines.Calls in
/-- Append an arbitrary event suffix `es` and call suffix `xs` to `Kept`,
given that the new trace runs to `st'` and the four I/O channels match. -/
theorem kept_evolved_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {l es : List IpEvolvedEv} {h xs : List IpEv} {st' : IpEvolvedState}
    (hRun' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hKept : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hB : es.flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (hA : es.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (hU : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipEvolvedUp c₀)))
    (hD : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipEvolvedDown c₀))) :
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) := by
  have forall2_append : ∀ {α β : Type} {P : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β},
      List.Forall₂ P a₁ b₁ → List.Forall₂ P a₂ b₂ → List.Forall₂ P (a₁ ++ a₂) (b₁ ++ b₂) := by
    intro α β P a₁ a₂ b₁ b₂ h1 h2
    induction h1 with
    | nil => exact h2
    | cons hp _ ih => exact .cons hp ih
  refine ⟨⟨st', hRun'⟩, ?_, ?_, ?_, ?_⟩
  · change (l ++ es).flatMap (ipEvolvedBelow c₀) = _
    have hkb : l.flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading [] h := hKept.below
    rw [List.flatMap_append, tookBelow_append, List.nil_append, hkb, hB]
  · change (l ++ es).flatMap (ipEvolvedAbove c₀) = _
    have hka : l.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading [] h := hKept.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, hka, hA]
  · change List.Forall₂ _ (ups (h ++ xs)) ((l ++ es).flatMap (ipEvolvedUp c₀))
    rw [List.flatMap_append, ups_append]; exact forall2_append hKept.up hU
  · change List.Forall₂ _ (downs (h ++ xs)) ((l ++ es).flatMap (ipEvolvedDown c₀))
    rw [List.flatMap_append, downs_append]; exact forall2_append hKept.down hD

/-- IP's clock reaches the time of a call: one event, which ages the learned path MTUs. -/
theorem IpEvolvedAt.after_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before : stackOn! lm im} {c : Config} {e4 : List Cidr4} {e6 : IpLayerHost.Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    ∃ keep4 keep6 q, IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 (clocked before).ip
      (l ++ [.normal (.age (clocked before).ip.host.now.val keep4 keep6)]) h { st with q := q } := by
  obtain ⟨host, ran, -, -, -, moved⟩ := atSt.inv.with_set_now_later before.last_now
  obtain rfl := Library.ok_inj ((IpLayerHost.set_now_route_cache_eq _ _ _).symm.trans ran)
  have onward : before.ip.host.now.val ≤ (clocked before).ip.host.now.val := clocked_now before ▸ Nat.le_max_left _ _
  obtain ⟨keep4, keep6, q, step, inv, shape⟩ := moved.age_step _ (atSt.aged ▸ onward) le_rfl
  have runs := atSt.snoc_normal step (by simp [Whole.Ev.Reconfig])
  have init : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ _ _ := IpLayerTop.runs_any_start runs
  exact ⟨keep4, keep6, q, { atSt with
    places := atSt.places.kept rfl, runs, inv
    v6_entries := by rw [shape]; exact atSt.v6_entries
    kept := by simpa using kept_evolved_append (xs := []) init atSt.kept rfl rfl .nil .nil
    now_eq := by
      rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl, ← atSt.now_eq]
      exact (Nat.max_eq_right onward).symm
    aged := by rw [shape] }⟩

/-- An accepted configuration is `commitEvents`. -/
theorem IpEvolvedRel.commit_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {l : List IpEvolvedEv} {h : List IpEv}
    (hcfg : Stack.configure lm.mem im.mem before addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out))
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h) :
    IpConfiguredPostCommit (clocked before) addrs6 addrs6_len routing out ∧
      ∃ keep4 keep6, IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ commitEvents before out keep4 keep6) h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨keep4, keep6, _, reached⟩ := atSt.after_clock
  obtain ⟨post, after⟩ := reached.commit_staged stages
  exact ⟨post, keep4, keep6, _, _, _, _, _, _, by
    simpa only [commitEvents, List.append_assoc, List.cons_append, List.nil_append] using after⟩

/-- Replay either returned configuration result on the evolved IP relation. A
commit is `commitEvents`: the clock, and the change the native call made. Rejection returns
the original stack and adds no IP events. -/
theorem IpEvolvedRel.configure_result
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {applied : Bool}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {log : List IpEvolvedEv} {h : List IpEv}
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out))
    (related : IpEvolvedRel c e4 g4 g6 six ctor before.ip log h) :
    (applied = false → out = before) ∧
    (applied = true → IpConfiguredPostCommit (clocked before) addrs6 addrs6Len routing out) ∧
    out.last_now = before.last_now ∧ out.turn = before.turn ∧
    ∃ keep4 keep6, IpEvolvedRel c e4 g4 g6 six ctor out.ip
      (log ++ if applied then commitEvents before out keep4 keep6 else []) h := by
  have fields := stack_configure_return_fields returned
  cases applied with
  | false =>
    have same := fields.1 rfl
    subst out
    refine ⟨fun _ => rfl, ?_, rfl, rfl, ?_⟩
    · intro rejected
      cases rejected
    · exact ⟨fun _ => true, fun _ => true, by simpa using related⟩
  | true =>
    obtain ⟨post, after⟩ := related.commit_step returned
    have frame := fields.2 rfl
    refine ⟨?_, fun _ => post, frame.2.1, frame.1, ?_⟩
    · intro rejected
      cases rejected
    · exact after

#print axioms stack_configure_return_fields
#print axioms IpEvolvedRel.now_below_max
#print axioms IpEvolvedRel.commit_step
#print axioms IpEvolvedRel.configure_result

end StackGlue.Poll
