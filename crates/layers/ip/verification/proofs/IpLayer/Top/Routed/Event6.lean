import IpLayer.Top.ReadsNoIds4
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.Runs.EvolvedStep
import IpLayer.Top.Runs.TakenState
import IpLayer.Top.Runs.TakenStep

/-! # The event of IP's record for an IPv6 packet

`routedEv_step`: a step of the rules, on the host that counts the address it takes in as its own, is the step
`routedEv` names in IP's record. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st : IpEvolvedState} {ev : Whole.Ev} {now : U64} {p : List UInt8} {router : Option U128}

/-- The event of the rules in `routedEv`, and the address it counts as the host's. -/
theorem routedEv_reads (address : TakenAddress) : (routedEv ev now address router).rule =
    some (ev, if address.v6.isSome then address else {}) := by
  unfold routedEv
  split <;> [rfl; (cases router <;> rfl)]

theorem routedEv_rule : (routedEv ev now (st.takenFor6 c₀ now p) router).rule = some (ev, st.takenFor6 c₀ now p) := by
  rw [routedEv_reads]
  unfold IpEvolvedState.takenFor6
  dsimp only
  split <;> rfl

/-- The event that `routedEv` is came from the link or went there, so the host sees it with its own settings. -/
theorem routedEv_seen (ev : Whole.Ev) (now : U64) (address : TakenAddress) (router : Option U128) (cfg : HostConfig) :
    (routedEv ev now address router).seen cfg = cfg := by
  unfold routedEv
  split <;> [rfl; (cases router <;> rfl)]

/-- `routedEv` shows what the event of the rules shows, whatever is taken in and by whatever router. -/
theorem routedEv_shows (ev : Whole.Ev) (now : U64) (address : TakenAddress) (router : Option U128) :
    ipNativeRoutedBelow c₀ (routedEv ev now address router) = ipNativeRoutedBelow c₀ (.evolved (.normal ev)) ∧
    ipNativeRoutedAbove c₀ (routedEv ev now address router) = ipNativeRoutedAbove c₀ (.evolved (.normal ev)) ∧
    ipNativeRoutedUp c₀ (routedEv ev now address router) = ipNativeRoutedUp c₀ (.evolved (.normal ev)) ∧
    ipNativeRoutedDown c₀ (routedEv ev now address router) = ipNativeRoutedDown c₀ (.evolved (.normal ev)) ∧
    ipNativeRoutedTime c₀ (routedEv ev now address router) = ipNativeRoutedTime c₀ (.evolved (.normal ev)) := by
  unfold routedEv
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases router <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem routedEv_step {destination : U128} (to_ : destination6 p = natBytes 16 destination.val)
    (quiet : ¬ ev.SetsHost) (ordinary : ¬ ev.Reconfig) (other : endsReasm4 ev = false)
    (clock : (st.takenFor6 c₀ now p).v6.isSome = true ∨ router.isSome = true →
      now.val = st.q.aged ∨ ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some now.val)
    (selected : ∀ gw, router = some gw →
      ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst now.val (some gw.bv))
    {q : Whole.State}
    (step : TakenStep (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none router) (st.takenFor6 c₀ now p))
      (hostConfigWithStatic (st.hostConfig c₀) none router) ipChoices st.q ev q) (stays : st.after ev q = { st with q } := by rfl) :
    IpNativeRoutedStep c₀ st (routedEv ev now (st.takenFor6 c₀ now p) router) { st with q } := by
  have there : (⟨addr6 (destination6 p)⟩ : U128) = destination := by rw [to_, addr6_natBytes]
  rw [← stays]
  unfold routedEv
  unfold IpEvolvedState.takenFor6 at step clock ⊢
  dsimp only at step clock ⊢
  rw [there] at step clock ⊢
  split at step
  · rename_i taken
    rw [ite_eq_left taken] at clock ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at taken
    replace taken := And.intro taken.1.2 taken.2
    rw [to_] at taken
    refine ⟨⟨quiet, ordinary, clock (.inl rfl), ⟨nofun, fun _ named => ?_, nofun⟩, nofun, selected, q,
      .of_taken step, rfl⟩,
      IpEvolvedEv.noEnd4 other⟩
    cases named
    exact taken
  · rename_i free
    rw [ite_eq_right free] at clock ⊢
    rw [hostConfigTaking_none, takenStep_self] at step
    cases router with
    | none => exact ⟨IpEvolvedStep.normal quiet q ordinary step, IpEvolvedEv.noEnd4 other⟩
    | some gw => exact ⟨⟨quiet, ordinary, clock (.inr rfl) |>.imp_left id, nofun, selected, q, .of_step step, rfl⟩,
        IpEvolvedEv.noEnd4 other⟩

/-- The step of the rules inside such an event, when it sends no error. -/
theorem routedEv_own_step {address : TakenAddress} {st' : IpEvolvedState}
    (step : IpNativeRoutedStep c₀ st (routedEv ev now address router) st') (ordinary : ¬ ev.Reconfig)
    (plain : sendsError6 ev = false := by rfl) (silent : ev.readsIds4 = false := by reads_no_ids4) :
    Whole.Step (hostConfigWithStatic (hostConfigTaking (st.hostConfig c₀) (if address.v6.isSome then address else {}))
      none router) ipChoices st.q ev st'.q := by
  unfold routedEv at step
  split at step
  · rename_i taken
    obtain ⟨⟨_, _, _, _, _, _, _, went, rfl⟩, -⟩ := step
    rw [ite_eq_left taken]
    exact (went.plain plain).silentStep ordinary silent
  · rename_i free
    rw [ite_eq_right free, hostConfigTaking_none]
    cases router with
    | none =>
      obtain ⟨⟨⟨_, _, went, rfl⟩, -⟩, -⟩ := step
      rw [show hostConfigWithStatic (st.hostConfig c₀) none none = st.hostConfig c₀ by simp [hostConfigWithStatic]]
      exact (Whole.hostStep_iff ordinary).1 (went.silentHost silent)
    | some _ =>
      obtain ⟨⟨_, _, _, _, _, _, went, rfl⟩, -⟩ := step
      exact went.silentStep ordinary silent

/-- An event that owes nothing owes each message by its own route. -/
theorem owedByRoute_none {st' : IpEvolvedState} {e : IpNativeRoutedEv} (same : st'.q.owed = st.q.owed) :
    OwedByRoute c₀ st st' e := by
  intro _ _ _ more owed f member
  rw [same] at owed
  obtain rfl : more = [] := by simpa using owed
  cases member

end IpLayerTop
