import IpLayer.Top.Form.Rfc

/-! # A step inside the host, as the steps of the other events are read

`IpNativeRoutedStep.inside` reads the event `.inHost` as a step of the RFC host (`InsideMove`). `ipNativeRoutedTakes` is
what an event takes in, from the link or from the host itself. -/

open Aeneas.Std
open fictionet_layer_ip
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- What the event takes in: what came from the link, or a datagram that the host sent to itself. -/
def ipNativeRoutedTakes (c₀ : Config) : IpNativeRoutedEv → List Whole.Below
  | .inHost _ ev _ => ipEvolvedBelow c₀ (.normal ev)
  | e => ipNativeRoutedBelow c₀ e

/-- The event sends fragments inside the host, or takes one that crossed there. -/
def IpNativeRoutedEv.partInside : IpNativeRoutedEv → Bool
  | .inHost _ (.send4 _ _ _ _ (_ :: _ :: _) _) _ | .inHost _ (.send6 _ _ (_ :: _ :: _) _) _ => true
  | .inHost _ (.frag4 ..) _ | .inHost _ (.frag6 ..) _ | .inHost _ (.completeReasmFrag6 ..) _ => true
  | _ => false

/-- What a step inside the host starts from in place of the host's own: the messages owed and the sizes learned of links and paths.
The messages `behind` wait until it is done. -/
structure InsideStart where
  owed : List StackBoundary.Frame
  behind : List StackBoundary.Frame
  linkMtu6 : Option Nat
  pmtu4 : Pmtu4Cache
  estimates : List PathEntry

/-- The state `q` with these. -/
abbrev InsideStart.state (start : InsideStart) (q : Whole.State) : Whole.State :=
  { q with owed := start.owed, linkMtu6 := start.linkMtu6, pmtu4 := start.pmtu4
           paths := { q.paths with paths := start.estimates } }

/-- `ev`, about a datagram to an address of the host (`self`, when it was owed), leads from `st` to the RFC state `q`, but for the
list of the IPv4 datagrams that left and the sizes the host learned. It is a step from `start`. -/
structure InsideMove (c₀ : Config) (st : IpEvolvedState) (now : Nat) (ev : Whole.Ev) (taken : TakenAddress)
    (start : InsideStart) (q : Whole.State) : Prop where
  step : TakenStep (sizesInside ev st.q (insideHost (hostConfigTaking (st.hostConfig c₀) taken)))
    (sizesInside ev st.q (insideHost (st.hostConfig c₀))) ipChoices
    { start.state st.q with sent4 := [] } ev q
  first : st.LeavesFirst c₀ now ev (start.state st.q) start.behind
  paths : sentTo ev ≠ none → q.paths = (start.state st.q).paths
  about : sentTo ev ≠ none ∨ cameTo ev ≠ none
  self : ∀ t f, ev = .out t f → st.ToSelf c₀ now (frameKey f).destination
  taking : ∃ at_ : U64, st.Taking c₀ at_ taken none

variable {c₀ : Config} {st st' : IpEvolvedState} {now : Nat} {ev : Whole.Ev} {taken : TakenAddress}
  {start : InsideStart} {q : Whole.State}

theorem IpNativeRoutedStep.inside (step : IpNativeRoutedStep c₀ st (.inHost now ev taken) st') :
    ∃ start q, InsideMove c₀ st now ev taken start q ∧
      st' = { st with q := { q with
        sent4 := st.q.sent4 ++ q.sent4, owed := q.owed ++ start.behind, linkMtu6 := st.q.linkMtu6
        pmtu4 := if sentTo ev = none then q.pmtu4 else st.q.pmtu4
        paths := { q.paths with paths := if sentTo ev = none then q.paths.paths else st.q.paths.paths } } } := by
  obtain ⟨-, -, ⟨at_, -, taking⟩, ⟨_, self, about⟩, from_, _, behind, first, ⟨q, step, rfl⟩, paths, rfl⟩ := step
  have starts : ∃ start : InsideStart, from_ = start.state st.q ∧ behind = start.behind := by
    cases ev
    case out => obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := first; exact ⟨⟨_, _, _, _, _⟩, rfl, rfl⟩
    all_goals obtain ⟨rfl, -⟩ := first; exact ⟨⟨_, _, _, _, _⟩, rfl, rfl⟩
  obtain ⟨start, rfl, rfl⟩ := starts
  refine ⟨start, q, ⟨step, first, paths, ?_, ?_, at_, taking⟩, ?_⟩
  · rcases about with sent | ⟨came, -⟩
    · exact .inl (by rw [sent]; nofun)
    · exact .inr (by rw [came]; nofun)
  · rintro _ _ rfl
    rcases about with sent | ⟨came, -⟩
    · cases sent; exact self
    · cases came
  · split
    · rfl
    · rename_i sent
      rw [show q.paths = _ from paths sent]

/-- The step is from the messages owed, or a message leaves: that one alone, for its own destination. -/
theorem IpEvolvedState.LeavesFirst.cases (first : st.LeavesFirst c₀ now ev (start.state st.q) start.behind) :
    (start.owed = st.q.owed ∧ start.behind = []) ∨ (∃ now f, ev = .out now f) ∧ ∃ older f frames newer,
      st.q.owed = older ++ frames ++ newer ∧ IsDatagram (st.hostConfig c₀) f frames ∧
      start.owed = [{ f with nextHop := (frameKey f).destination }] ∧ start.behind = older ++ newer := by
  cases ev
  case out =>
    obtain ⟨older, f, frames, newer, queue, datagram, -, is, behind⟩ := first
    exact .inr ⟨⟨_, _, rfl⟩, older, f, frames, newer, queue, datagram, congrArg (·.owed) is, behind⟩
  all_goals exact .inl (first.imp_left fun is => (congrArg Whole.State.owed is).trans (by split <;> rfl))

/-- No such event sets the host. -/
theorem InsideMove.ordinary (move : InsideMove c₀ st now ev taken start q) : ¬ ev.Reconfig := by
  have about := move.about
  cases ev <;> first | exact id | exact absurd about (by simp [sentTo, cameTo])

/-- Every event but a message that leaves finds the messages owed as they are. -/
theorem InsideMove.stays (move : InsideMove c₀ st now ev taken start q) (other : ∀ t f, ev ≠ .out t f) :
    start.owed = st.q.owed ∧ start.behind = [] :=
  move.first.cases.resolve_right fun ⟨⟨_, _, is⟩, _⟩ => other _ _ is

/-- What arrives inside the host finds its state as it is. -/
theorem InsideMove.arrives (move : InsideMove c₀ st now ev taken start q) (came : sentTo ev = none) :
    start.state st.q = st.q ∧ start.behind = [] := by
  have first := move.first
  cases ev <;> first | exact first | cases came

/-- And it reads the sizes of the host as they are. -/
theorem sizesInside_came {q : Whole.State} {cfg : HostConfig} (came : sentTo ev = none) : sizesInside ev q cfg = cfg := by
  cases ev <;> first | rfl | cases came

end IpLayerTop
