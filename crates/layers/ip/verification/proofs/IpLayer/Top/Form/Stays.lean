import IpLayer.Top.Form.EvolvedStep

/-! # What moves the default route in use

Only a word of the link that a router was silent does (`IpEvolvedState.after`), and that comes from below. -/

open fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

/-- An event that takes no word of a silent router from below leaves the default route in use. -/
theorem IpEvolvedState.after_of_below (c₀ : Config) {st : IpEvolvedState} {ev : Whole.Ev} {q : Whole.State}
    {took : List Whole.Below} (below : ipEvolvedBelow c₀ (.normal ev) = took)
    (told : ∀ hop, .unreachable hop true ∉ took := by simp) : st.after ev q = { st with q := q } := by
  subst below
  cases ev with
  | linkUnreachable hop silent =>
    cases silent with
    | false => rfl
    | true => exact absurd (List.mem_singleton_self _) (told hop)
  | _ => rfl

/-- `IpEvolvedStep.counted` for an event that leaves the default route in use. -/
theorem IpEvolvedStep.counted_stays {c₀ : Config} {st : IpEvolvedState} {ev : Whole.Ev}
    (quiet : ¬ ev.SetsHost) (q' : Whole.State) (ordinary : ¬ ev.Reconfig)
    (step : CountedIds4 c₀ (Whole.Step ((st.hosts c₀).now st.q) ipChoices) st.q ev q')
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    IpEvolvedStep c₀ st (.normal ev) { st with q := q' } :=
  stays ▸ .counted quiet q' ordinary step

/-- `IpEvolvedStep.normal` for an event that leaves the default route in use. -/
theorem IpEvolvedStep.normal_stays {c₀ : Config} {st : IpEvolvedState} {ev : Whole.Ev}
    (quiet : ¬ ev.SetsHost) (q' : Whole.State) (ordinary : ¬ ev.Reconfig)
    (step : Whole.Step ((st.hosts c₀).now st.q) ipChoices st.q ev q')
    (silent : ev.readsIds4 = false := by reads_no_ids4) (stays : st.after ev q' = { st with q := q' } := by rfl) :
    IpEvolvedStep c₀ st (.normal ev) { st with q := q' } :=
  .counted_stays quiet q' ordinary (.quiet step silent) stays

end IpLayerTop
