import LinkLayer.Lemmas.Asks
import LinkLayer.Top.Form.Agree

/-! # When the link leaves a frame alone

`arrive` leaves a frame alone only while the link's queue is full, and only a frame that asks for one more answer. The rules
then owe the answers in the queue, so the history is not finished (`LinkLeaves.of_runs`). -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {cs : LinkConfigState} {b : _root_.Link.Calls.Below}

/-- After `l` the link may leave `b`: the history is not finished, the eight places for answers are taken, and `b` asks for
one more. -/
def LinkLeaves (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (b : _root_.Link.Calls.Below) : Prop :=
  ¬ (linkConfigRfc c₀).Finished l ∧ ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
    cs.state.NoPlaceFor 8 b

/-- Without IPv6 no advertisement is owed, so a history whose places are all taken is not finished. -/
theorem LinkLeaves.of_runs (runs : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (off : cs.state.nd.ipv6Disabled = true → cs.state.nd.owedNa = []) (full : cs.state.NoPlaceFor 8 b) :
    LinkLeaves c₀ l b := by
  refine ⟨?_, cs, runs, full⟩
  rintro ⟨_, runs', done⟩
  obtain ⟨⟨replies, -⟩, -, -, six⟩ := done_agree (linkConfigRuns_agree runs' runs).2 done
  have advertisements : cs.state.nd.owedNa = [] := by
    cases disabled : cs.state.nd.ipv6Disabled with
    | true => exact off disabled
    | false => exact (six disabled).1
  have count := full.1
  rw [replies, advertisements] at count
  exact absurd count (by decide)

end LinkLayerForm
