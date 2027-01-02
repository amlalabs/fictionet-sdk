import Ip.Facts.EncodeUnique
import IpLayer.Top.Runs.FirstFragment
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.SentTwice
import StackProofs.Acceptance.ControlOwed
import StackProofs.Acceptance.Inside

/-! # Hosts that lose, repeat or invent a control message do not meet the rules

Six wrong hosts, each beside what a program and the device see: one that sends nothing for a
datagram to a closed port, also when it says that errors to itself used up the rate, one that sends the
error twice, one that sends a message for no event, one that leaves a packet alone though it owes nothing,
and one that leaves a Redirect alone. No record explains them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerTop.SentTwice
open RfcFormIpReading (ipHostChoices)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-- The event changes no setting of the host. -/
def KeepsSettings : IpNativeRoutedEv → Prop
  | .evolved (.commit _) | .evolved (.setting _) => False
  | _ => True

/-- Nothing came to the host in `e`, and no setting changed. -/
structure Quiet (c₀ : Config) (e : IpNativeRoutedEv) : Prop where
  below : ipNativeRoutedBelow c₀ e = []
  above : ipNativeRoutedAbove c₀ e = []
  settings : KeepsSettings e

/-- What a quiet event leaves of the state. -/
structure Same (q q' : Whole.State) : Prop where
  ring : q'.ring = q.ring
  six : q'.six = q.six
  loopback : q'.loopback = q.loopback
  timeout4 : q'.timeout4 = q.timeout4
  gateway4 : q'.gateway4 = q.gateway4
  reasm : q'.reasm = []

theorem Same.trans {a b c : Whole.State} (ab : Same a b) (bc : Same b c) : Same a c :=
  ⟨bc.ring.trans ab.ring, bc.six.trans ab.six, bc.loopback.trans ab.loopback, bc.timeout4.trans ab.timeout4,
    bc.gateway4.trans ab.gateway4, bc.reasm⟩

/-- The IPv4 datagrams sent are no part of what a quiet event leaves. -/
theorem Same.sent4 {q q₁ : Whole.State} {before after : List (Nat × Nat × Ipv4Datagram)}
    (same : Same { q with sent4 := before } q₁) : Same q { q₁ with sent4 := after } :=
  ⟨same.ring, same.six, same.loopback, same.timeout4, same.gateway4, same.reasm⟩

/-- What a quiet event does with the owed messages: nothing, or the first one leaves, or it is
an IPv6 one that became too long for its path, and goes with the rest of its datagram. -/
inductive OwedMoves : List StackBoundary.Frame → List StackBoundary.Frame → List Whole.Down → Prop
  | none (owed) : OwedMoves owed owed []
  | sent (f rest) : OwedMoves (f :: rest) rest [.frame f]
  | tooBig (f rest) (v6 : byteAt f.bytes 0 / 16 = 6) : OwedMoves (f :: rest) (rest.dropWhile laterFragment) []

abbrev rules (H : Whole.Hosts) := Whole.whole H ipHostChoices

theorem step_quiet {cfg : HostConfig} {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.Step cfg ipHostChoices q ev q') (below : (rules H).below ev = []) (above : (rules H).above ev = [])
    (none : q.reasm = []) : Same q q' ∧ OwedMoves q.owed q'.owed ((rules H).down ev) := by
  cases ev
  case out now f =>
    obtain ⟨rest, paths, owed, step⟩ := step
    obtain ⟨-, -, -, -, -, step⟩ := step
    split at step
    · subst step; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, none⟩, by rw [owed]; exact .sent f rest⟩
    · obtain ⟨d, -, -, step⟩ := step
      subst step; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, none⟩, by rw [owed]; exact .sent f rest⟩
  case outTooBig now f =>
    obtain ⟨rest, owed, v6, -, step⟩ := step
    subst step
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, none⟩, by rw [owed]; exact .tooBig f rest (of_decide_eq_true v6).2⟩
  case refused => exact step.elim
  all_goals first
    | exact absurd below (List.cons_ne_nil _ _)
    | exact absurd above (List.cons_ne_nil _ _)
    | (simp only [Whole.Step, none, List.not_mem_nil, false_and, exists_false] at step; done)
    | (obtain ⟨paths, -, step⟩ := step; subst step; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, none⟩, .none _⟩)

/-- With nothing to put together, a message is lost only about a packet or a datagram that came. -/
private theorem loses_none {cfg : HostConfig} {H : Whole.Hosts} {q q' : Whole.State} {lost : Lost} {no : Machines.Storage.Refusal}
    (loses : Loses cfg ipHostChoices q no lost q') (below : (rules H).below (.refused lost no) = [])
    (above : (rules H).above (.refused lost no) = []) (none : q.reasm = []) : False := by
  cases lost with
  | answer => exact absurd below (List.cons_ne_nil _ _)
  | handedBack => exact absurd above (List.cons_ne_nil _ _)
  | completed => obtain ⟨-, -, ⟨_, _, _, inside, -⟩, -⟩ := loses; simp [none] at inside
  | ended => obtain ⟨-, ⟨_, _, inside, -⟩, -⟩ := loses; simp [none] at inside

theorem hostStep_quiet {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.HostStep H ipHostChoices q ev q') (below : (rules H).below ev = []) (above : (rules H).above ev = [])
    (none : q.reasm = []) : Same q q' ∧ OwedMoves q.owed q'.owed ((rules H).down ev) := by
  cases ev
  case linkMtu | linkAddress => exact absurd below (List.cons_ne_nil _ _)
  case setGateway4 => exact absurd above (List.cons_ne_nil _ _)
  case refused => exact (loses_none step.2 below above none).elim
  all_goals exact step_quiet (cfg := H.now q) (H := H) step below above none

theorem takenStep_quiet {wide cfg : HostConfig} {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ipHostChoices q ev q') (below : (rules H).below ev = []) (above : (rules H).above ev = [])
    (none : q.reasm = []) : Same q q' ∧ OwedMoves q.owed q'.owed ((rules H).down ev) := by
  cases ev
  case reject6 => exact absurd below (List.cons_ne_nil _ _)
  case handBack6 => exact absurd above (List.cons_ne_nil _ _)
  case completeReasmReject6 =>
    simp only [TakenStep, none, List.not_mem_nil, false_and, exists_false] at step
  case refused => exact (loses_none step below above none).elim
  all_goals exact step_quiet (cfg := wide) (H := H) step below above none

/-- The host is as it was but for its book. -/
structure SameHost (st st' : IpEvolvedState) : Prop where
  rest : st' = { st with q := st'.q }
  book : Same st.q st'.q

theorem SameHost.due {st st' : IpEvolvedState} (same : SameHost st st') : st'.due = st.due :=
  (congrArg IpEvolvedState.due same.rest :)


/-- What it owes is no part of that. -/
theorem SameHost.owing {a b : IpEvolvedState} (still : SameHost a b) (owed : List StackBoundary.Frame) :
    SameHost a { b with q := { b.q with owed } } :=
  ⟨by rw [still.rest], still.book.ring, still.book.six, still.book.loopback, still.book.timeout4, still.book.gateway4,
    still.book.reasm⟩

theorem SameHost.trans {a b c : IpEvolvedState} (ab : SameHost a b) (bc : SameHost b c) : SameHost a c := by
  refine ⟨?_, ab.book.trans bc.book⟩
  rw [bc.rest, ab.rest]

/-- An event that takes nothing from below leaves the host as it was but for its book. -/
theorem after_quiet {H : Whole.Hosts} {st : IpEvolvedState} {ev : Whole.Ev} {q' : Whole.State}
    (below : (rules H).below ev = []) : st.after ev q' = { st with q := q' } := by
  cases ev <;> first | rfl | exact absurd below (List.cons_ne_nil _ _)

/-- When nothing is on its way inside the host, and nothing it owes is for itself, an event that is no send is not about a datagram
that crosses no link. -/
theorem on_link {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {last : Turning}
    (step : IpNativeRoutedStep c₀ st e st') (turn : Turn c₀ .none e last)
    (away : ∀ f ∈ st.q.owed, ∀ now, ¬ st.ToSelf c₀ now (frameKey f).destination)
    (asks : ipNativeRoutedAbove c₀ e = [] ∨ ∃ p link why, ipNativeRoutedAbove c₀ e = [.handBack p link why]) :
    insideOnly e = false ∧ last = .none := by
  cases turn with
  | other _ link =>
    cases e with
    | inHost now ev taken => exact absurd rfl (link now ev taken)
    | _ => exact ⟨rfl, rfl⟩
  | @refused _ _ ev _ _ _ no =>
    cases ev <;> simp [ipNativeRoutedAbove, ipEvolvedAbove, ipEvolvedUp, Whole.whole, Rfc.ofSteps] at asks no
    all_goals split at no <;> cases no
  | @sent _ _ ev _ _ _ _ went =>
    cases ev <;> simp [ipNativeRoutedAbove, ipEvolvedAbove, ipEvolvedDown, Whole.whole, Rfc.ofSteps] at asks went
    case out =>
      obtain ⟨_, _, move, -⟩ := step.inside
      obtain ⟨older, _, frames, newer, owed, datagram, -, is, -⟩ := move.first
      have goes := takenStep_out_owed move.step
      obtain ⟨rfl, -⟩ := List.cons.inj ((congrArg State.owed is).symm.trans goes)
      obtain ⟨g, _, rfl, starts⟩ := datagram.first
      exact (away g (by simp [owed]) _ (starts.key ▸ move.self _ _ rfl)).elim

/-- A quiet event sends at most the first owed message. -/
theorem quiet {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (link : insideOnly e = false) (still : Quiet c₀ e) (none : st.q.reasm = []) (settled : st.due = []) :
    SameHost st st' ∧ OwedMoves st.q.owed st'.q.owed (ipNativeRoutedDown c₀ e) := by
  obtain ⟨below, above, settings⟩ := still
  cases e with
  | orderedExpire4 => simp only [IpNativeRoutedStep, RoutedOver, none, List.not_mem_nil, false_and, exists_false] at step
  | routedRedirect4 now k =>
    cases k with
    | none => exact absurd below (List.cons_ne_nil _ _)
    | some k => simp only [IpNativeRoutedStep, RoutedOver, none, List.not_mem_nil, false_and, exists_false] at step
  | inHost => cases link
  | evolved ev =>
    obtain ⟨step, -, -⟩ := step
    cases ev with
    | normal ev =>
      obtain ⟨⟨-, _, ⟨q', step, rfl⟩, rfl⟩, -⟩ := step
      obtain ⟨same, moves⟩ := hostStep_quiet step below above none
      exact ⟨⟨after_quiet (H := st.hosts c₀) below, same.sent4⟩, moves⟩
    | routed ev =>
      obtain ⟨-, -, -, -, -, _, ⟨q', step, rfl⟩, rfl⟩ := step
      obtain ⟨same, moves⟩ := step_quiet (H := st.hosts c₀) step below above none
      exact ⟨⟨after_quiet (H := st.hosts c₀) below, same.sent4⟩, moves⟩
    | taken ev =>
      obtain ⟨-, -, -, -, -, -, _, ⟨q', step, rfl⟩, rfl⟩ := step
      obtain ⟨same, moves⟩ := takenStep_quiet (H := st.hosts c₀) step below above none
      exact ⟨⟨after_quiet (H := st.hosts c₀) below, same.sent4⟩, moves⟩
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
      exact absurd above (List.cons_ne_nil _ _)
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, -⟩ := step
      exact absurd above (List.cons_ne_nil _ _)
    | commit | setting => exact settings.elim
    | configuredOut now f =>
      obtain ⟨rest, owed, -, -, -, -, rfl⟩ := step
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, none⟩, by rw [owed]; exact .sent f rest⟩
    | groupOut now _ f =>
      obtain ⟨_, ⟨due, -⟩, -⟩ := step
      cases settled.symm.trans due
    | configuredOutUnsent | groupOutUnsent => exact absurd below (List.cons_ne_nil _ _)
    | configuredExpire4 =>
      obtain ⟨_, member, -⟩ := step
      rw [none] at member
      cases member
    | configuredReconfig6 =>
      obtain ⟨-, -, -, -, step⟩ := step
      rcases step with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;>
        rw [report] at below <;> exact absurd below (List.cons_ne_nil _ _)

/-- An event that hands an IPv4 datagram back is IP's own rule for it, unless the memory refused the error its octets. -/
theorem handedBack {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {past : List Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {why : HandBack} (step : IpNativeRoutedStep c₀ st e st')
    (crosses : insideOnly e = false) (above : ipNativeRoutedAbove c₀ e = [.handBack p link why])
        (explained : Explained c₀ past st e)
    (settings : KeepsSettings e) (kept : refusalOf e = none) (v4 : version p = 4) :
    ∃ now owe cfg, wholeEvent e = some (.handBack4 now p link why owe) ∧
      HandBack4 cfg st.q.paths p link why owe ∧ ipNativeRoutedDown c₀ e = [] ∧
      st' = { st with q := { st.q with owed := st.q.owed ++ owe } } := by
  have six {now why' owe} (known : wholeEvent e = some (.handBack6 now p link why' owe)) : False := by
    rw [Explained, known] at explained
    exact absurd (v4.symm.trans explained.1) (by decide)
  cases e with
  | orderedExpire4 => exact absurd above.symm (List.cons_ne_nil _ _)
  | routedRedirect4 => exact absurd above.symm (List.cons_ne_nil _ _)
  | inHost => cases crosses
  | evolved ev =>
    obtain ⟨step, -, -⟩ := step
    cases ev with
    | commit | setting => exact settings.elim
    | configuredOut | configuredOutUnsent | groupOut | groupOutUnsent | configuredExpire4 | configuredReconfig6 =>
      exact absurd above.symm (List.cons_ne_nil _ _)
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
      simp [ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps] at above
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, -⟩ := step
      simp [ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps] at above
    | normal ev =>
      obtain ⟨⟨-, _, ⟨q', step, rfl⟩, rfl⟩, -⟩ := step
      cases ev <;> simp [ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps] at above
      case refused => cases kept
      case handBack4 =>
        obtain ⟨rfl, rfl, rfl⟩ := above
        obtain ⟨owes, rfl⟩ := step
        exact ⟨_, _, _, rfl, owes, rfl, by simp [IpEvolvedState.passed4, IpEvolvedState.passed6]⟩
      case handBack6 =>
        obtain ⟨rfl, rfl, rfl⟩ := above
        exact (six rfl).elim
    | routed ev =>
      obtain ⟨-, -, -, -, -, _, ⟨q', step, rfl⟩, rfl⟩ := step
      cases ev <;> simp [ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps] at above
      case refused => cases kept
      case handBack4 =>
        obtain ⟨rfl, rfl, rfl⟩ := above
        obtain ⟨owes, rfl⟩ := step
        exact ⟨_, _, _, rfl, owes, rfl, by simp [IpEvolvedState.passed4, IpEvolvedState.passed6]⟩
      case handBack6 =>
        obtain ⟨rfl, rfl, rfl⟩ := above
        exact (six rfl).elim
    | taken ev =>
      obtain ⟨-, -, -, -, -, -, _, ⟨q', step, rfl⟩, rfl⟩ := step
      cases ev <;> simp [ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps] at above
      case refused => cases kept
      case handBack4 =>
        obtain ⟨rfl, rfl, rfl⟩ := above
        obtain ⟨owes, rfl⟩ := step
        exact ⟨_, _, _, rfl, owes, rfl, by simp [IpEvolvedState.passed4, IpEvolvedState.passed6]⟩
      case handBack6 =>
        obtain ⟨rfl, rfl, rfl⟩ := above
        exact (six rfl).elim

/-- An event the transports had no part in is no refused datagram. -/
theorem not_error4 {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st') (above : ipNativeRoutedAbove c₀ e = []) (past : List IpNativeRoutedEv) :
    errors4 (past ++ [e]) = errors4 past := by
  rw [errors4, List.filterMap_append, ← errors4]
  suffices h : ∀ now p link why owe, wholeEvent e ≠ some (.handBack4 now p link why owe) by
    refine (congrArg _ (List.filterMap_cons_none ?_)).trans (List.append_nil _)
    split
    · rfl
    · split
      · exact (h _ _ _ _ _ ‹_›).elim
      · rfl
  intro now p link why owe known
  cases e with
  | orderedExpire4 | routedRedirect4 => cases known
  | inHost =>
    simp only [wholeEvent, Option.some.injEq] at known
    subst known; exact absurd above (List.cons_ne_nil _ _)
  | evolved ev =>
    cases ev <;> simp only [wholeEvent, Option.some.injEq, reduceCtorEq] at known
    case configuredReconfig6 =>
      obtain ⟨⟨-, -, -, -, step⟩, -, -⟩ := step
      rcases step with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;> rw [report] at known <;> cases known
    all_goals subst known; exact absurd above (List.cons_ne_nil _ _)

theorem nothing_turns {c₀ : Config} {last : Turning} (turns : Rfc.Runs (· = Turning.none) (Turn c₀) [] last) : last = .none := by
  generalize is : [] = log at turns
  cases turns with
  | nil start => exact start
  | snoc => simp at is

/-- Nothing came to a host at rest: it stays at rest and sends nothing. -/
theorem idle_run {c₀ : Config} {st₀ st : IpEvolvedState} {log : List IpNativeRoutedEv} {last : Turning}
    (run : ControlRun c₀ (· = st₀) log st) (turns : Rfc.Runs (· = Turning.none) (Turn c₀) log last)
    (owed : st₀.q.owed = []) (none : st₀.q.reasm = []) (settled : st₀.due = [])
    (still : ∀ e ∈ log, Quiet c₀ e) :
    SameHost st₀ st ∧ st.q.owed = [] ∧ log.flatMap (ipNativeRoutedDown c₀) = [] ∧ errors4 log = [] ∧
      last = .none := by
  induction run generalizing last with
  | nil made => subst made; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, none⟩, owed, rfl, rfl, nothing_turns turns⟩
  | @next log st st' e run step _ _ _ ih =>
    obtain ⟨_, before, turn⟩ := runs_last turns
    obtain ⟨same, empty, down, errors, rfl⟩ := ih before fun e h => still e (List.mem_append_left _ h)
    have here := still e (List.mem_append_right _ (List.mem_singleton_self e))
    obtain ⟨link, over⟩ := on_link step turn (by simp [empty]) (.inl here.above)
    obtain ⟨more, moves⟩ := quiet step link here same.book.reasm (same.due.trans settled)
    rw [empty] at moves
    have ⟨left, out⟩ : st'.q.owed = [] ∧ ipNativeRoutedDown c₀ e = [] := by
      generalize st'.q.owed = a, ipNativeRoutedDown c₀ e = b at moves
      cases moves; exact ⟨rfl, rfl⟩
    exact ⟨same.trans more, left, by simp [down, out], (not_error4 step here.above log).trans errors, over⟩

/-- What is left of the messages `owe` after quiet events, and what was sent. -/
theorem drained {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {owe sent : List StackBoundary.Frame}
    (v4 : ∀ f ∈ owe, byteAt f.bytes 0 / 16 ≠ 6) (before : owe = sent ++ st.q.owed)
    (moves : OwedMoves st.q.owed st'.q.owed (ipNativeRoutedDown c₀ e)) :
    ∃ more : List StackBoundary.Frame, ipNativeRoutedDown c₀ e = more.map .frame ∧
      owe = (sent ++ more) ++ st'.q.owed := by
  subst before
  generalize st.q.owed = a, st'.q.owed = b, ipNativeRoutedDown c₀ e = d at *
  cases moves with
  | none => exact ⟨[], rfl, by simp⟩
  | sent f rest => exact ⟨[f], rfl, by simp⟩
  | tooBig f rest v6 => exact absurd v6 (v4 f (by simp))

/-! ## What a frame says of the datagram it carries -/

theorem address_read {b : List UInt8} (i : Nat) (long : i + 4 ≤ b.length) :
    natBytes 4 (BitVec.ofNat 32 (be32 b i)).toNat = slice b i 4 := by
  have h : addr4 (slice b i 4) = BitVec.ofNat 32 (be32 b i) := by unfold addr4; rw [beNat_slice4]
  rw [← h]
  exact natBytes_addr4 _ (by simp [slice]; omega)

/-- What a frame says of the datagram it carries. -/
theorem carried_reads {d : Ipv4Datagram} {f : StackBoundary.Frame} (h : Carries4 d f) :
    natBytes 4 d.header.src.toNat = source4 f.bytes ∧ natBytes 4 d.header.dst.toNat = destination4 f.bytes ∧
      f.tos = v4Tos f.bytes ∧ d.payload = payload4 f.bytes ∧ d.payload.length + 20 ≤ f.bytes.length := by
  obtain ⟨⟨-, -, -, -, meaning⟩, tos⟩ := h
  unfold ipv4Meaning at meaning
  simp only at meaning
  split at meaning
  · next ok =>
    split at meaning
    · injection meaning with meaning
      subst meaning
      refine ⟨address_read 12 (by omega), address_read 16 (by omega), ?_, rfl, ?_⟩
      · rw [tos]
        exact Nat.mod_eq_of_lt (FictionetSpec.Ip.Witness.byteAt_lt _ _)
      · have : v4HeaderLen f.bytes = v4Ihl f.bytes * 4 := rfl
        simp only [slice, List.length_take, List.length_drop]
        omega
    · cases meaning
  · cases meaning

/-- The sender of the IPv4 datagram `p`. -/
abbrev sender (p : List UInt8) : List UInt8 := natBytes 4 (BitVec.ofNat 32 (v4Src (datagram4 p))).toNat

/-- Each frame of an answer to `p` carries a datagram from an address of the host to the sender. -/
theorem answer_carries {cfg : HostConfig} {paths : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    {owe : List StackBoundary.Frame} (owes : HandBack4 cfg paths p link why owe) : ∀ f ∈ owe, ∃ d : Ipv4Datagram, Carries4 d f ∧
      cfg.local4 (natBytes 4 d.header.src.toNat) = true ∧ natBytes 4 d.header.dst.toNat = sender p := by
  intro f mem
  rcases owes with rfl | ⟨full, out, _, cut, carries, response⟩
  · cases mem
  obtain ⟨-, -, -, -, ownSource, -, -, -, -, toSender, -⟩ := response
  have ends : out.header.src = full.header.src ∧ out.header.dst = full.header.dst := by
    rcases cut with rfl | ⟨-, -, -, header⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨congrArg (·.src) header, congrArg (·.dst) header⟩
  obtain ⟨d, src, dst, carry⟩ : ∃ d : Ipv4Datagram, d.header.src = out.header.src ∧ d.header.dst = out.header.dst ∧
      Carries4 d f := by
    rcases carries with ⟨g, rfl, carry, -⟩ | ⟨-, dgs, parts, len, all⟩
    · rw [List.mem_singleton] at mem; subst mem; exact ⟨out, rfl, rfl, carry⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
      have part := parts.2.2.2.2.2 i (dgs[i]'(len ▸ hi)) (List.getElem?_eq_getElem _)
      exact ⟨dgs[i]'(len ▸ hi), part.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, part.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (all (dgs[i]'(len ▸ hi), owe[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [hi, ← len], by simp⟩)).1⟩
  exact ⟨d, carry, by rw [src, ends.1]; exact ownSource, by rw [dst, ends.2, toSender]⟩

theorem owes4 {cfg : HostConfig} {paths : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    {owe : List StackBoundary.Frame} (owes : HandBack4 cfg paths p link why owe) :
    ∀ f ∈ owe, byteAt f.bytes 0 / 16 ≠ 6 := by
  intro f mem v6
  obtain ⟨d, ⟨encodes, -⟩, -⟩ := answer_carries owes f mem
  have long : 20 ≤ f.bytes.length := by
    have meaning := encodes.2.2.2.2
    unfold ipv4Meaning at meaning
    simp only at meaning
    split at meaning
    · next ok => exact ok.1
    · cases meaning
  exact encodes.1 .badVersion ⟨by omega, by unfold v4Version; omega⟩

/-- An answer goes to the sender. -/
theorem answer_to {cfg : HostConfig} {paths : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    {owe : List StackBoundary.Frame} (owes : HandBack4 cfg paths p link why owe) :
    ∀ f ∈ owe, (frameKey f).destination = sender p := by
  intro f mem
  obtain ⟨d, carry, -, to_⟩ := answer_carries owes f mem
  rw [frameKey, ite_eq_right (fun six => owes4 owes f mem (of_decide_eq_true six).2)]
  exact (carried_reads carry).2.1.symm.trans to_

/-- A host at rest is handed one refused IPv4 datagram: what it sends and still owes is one answer
to it by IP's rule, and no answer has its reason. -/
theorem answered_run {c₀ : Config} {st₀ st : IpEvolvedState} {log : List IpNativeRoutedEv} {last : Turning} {p : List UInt8}
    {link : StackBoundary.LinkCast} {why : HandBack} (run : ControlRun c₀ (· = st₀) log st)
    (turns : Rfc.Runs (· = Turning.none) (Turn c₀) log last)
    (foreign : ∀ {st}, SameHost st₀ st → ∀ now, ¬ st.ToSelf c₀ now (sender p))
    (owed : st₀.q.owed = []) (none : st₀.q.reasm = []) (settled : st₀.due = []) (v4 : version p = 4)
    (below : ∀ e ∈ log, ipNativeRoutedBelow c₀ e = []) (settings : ∀ e ∈ log, KeepsSettings e)
    (kept : ∀ e ∈ log, refusalOf e = .none)
    (above : log.flatMap (ipNativeRoutedAbove c₀) = [.handBack p link why]) :
    ∃ st₁ owe sent cfg, SameHost st₀ st₁ ∧ st₁.q.owed = [] ∧ HandBack4 cfg st₁.q.paths p link why owe ∧
      (owe = [] → ∃ at_ : U64, QuietRefusal4 c₀ (hostConfigTaking (st₁.hostConfig c₀) (st₁.takenFor4 at_ p)) st₁ [] at_ p link) ∧
      SameHost st₀ st ∧ owe = sent ++ st.q.owed ∧ log.flatMap (ipNativeRoutedDown c₀) = sent.map .frame ∧ last = .none := by
  induction run generalizing last with
  | nil => cases above
  | @next log st st' e run step explained _ _ ih =>
    have below' := fun e h => below e (List.mem_append_left _ h)
    have settings' := fun e h => settings e (List.mem_append_left _ h)
    have kept' := fun e h => kept e (List.mem_append_left _ h)
    have here := List.mem_append_right log (List.mem_singleton_self e)
    obtain ⟨_, early, turn⟩ := runs_last turns
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at above ⊢
    rcases List.append_eq_singleton_iff.mp above with ⟨before, now⟩ | ⟨before, now⟩
    · obtain ⟨still, empty, down, errors, rfl⟩ := idle_run run early owed none settled fun e h =>
        ⟨below' e h, List.flatMap_eq_nil_iff.mp before e h, settings' e h⟩
      obtain ⟨crosses, over⟩ := on_link step turn (by simp [empty]) (.inr ⟨_, _, _, now⟩)
      rw [errors] at explained
      obtain ⟨at_, owe, cfg, known, owes, quietly, rfl⟩ := handedBack step crosses now explained (settings e here) (kept e here) v4
      refine ⟨st, owe, [], cfg, still, empty, owes, ?_, still.owing _, by simp [empty], by simp [down, quietly], over⟩
      intro nothing
      rw [Explained, known] at explained
      simp only [seenBy, crosses, Bool.false_eq_true, ↓reduceIte] at explained
      obtain ⟨clock, -, reason⟩ := explained.2 nothing
      exact ⟨clock, reason⟩
    · obtain ⟨st₁, owe, sent, cfg, still, empty, owes, reason, same, split, down, rfl⟩ := ih early below' settings' kept' before
      obtain ⟨crosses, over⟩ := on_link step turn
        (fun f mem at_ => by rw [answer_to owes f (split ▸ List.mem_append_right _ mem)]; exact foreign same at_) (.inl now)
      obtain ⟨more, moves⟩ := quiet step crosses ⟨below e here, now, settings e here⟩ same.book.reasm (same.due.trans settled)
      obtain ⟨gone, out, split'⟩ := drained (owes4 owes) split moves
      exact ⟨st₁, owe, sent ++ gone, cfg, still, empty, owes, reason, same.trans more, split', by simp [down, out], over⟩

/-! ## The wrong hosts -/

/-- A record explains that the host, at rest in `st₀`, was handed `above` by the transports and
nothing else, sent `sent`, and is at rest again, and that its memory refused no message its octets (`without_asking` says when).
`ProgramMeetsRfc` asks for such a record of every
stretch between two polls that send all (`ControlRun`, `TurnedBack`, `CallShows`, `PollDoes`). -/
def Recorded (c₀ : Config) (st₀ : IpEvolvedState) (above : List Whole.FromTransport)
    (sent : List StackBoundary.Frame) : Prop :=
  ∃ log st, ControlRun c₀ (· = st₀) log st ∧ TurnedBack c₀ log ∧ (∀ e ∈ log, ipNativeRoutedBelow c₀ e = []) ∧
    (∀ e ∈ log, KeepsSettings e) ∧ (∀ e ∈ log, refusalOf e = none) ∧ log.flatMap (ipNativeRoutedAbove c₀) = above ∧
    log.flatMap (ipNativeRoutedDown c₀) = sent.map .frame ∧ st.q.owed = []

/-- The host 10.0.0.2/24, at rest. -/
def host : IpEvolvedState where
  anyIp := false
  groups4 := []
  groups6 := []
  places6 := 4
  timeout4 := 60000#u64
  gateway4 := 0#u32
  due := []
  addrs4 := [⟨167772162#u32, 24#u8⟩]
  routes4 := []
  default4 := 0
  routes6 := []
  default6 := 0
  q := { paths := ⟨[], [], [], []⟩, owed := [], errors6 := [], sent4 := [], sent6 := [], sent6Frag := [], reasm := [],
         slots := 4, ring := 4, timeout4 := 60000 }

/-- 10.0.0.2 is its only address. -/
theorem not_its_own {c₀ : Config} {st : IpEvolvedState} (still : SameHost host st) {last : UInt8} (other : last ≠ 2) (now : Nat) :
    ¬ st.ToSelf c₀ now [10, 0, 0, last] := by
  obtain ⟨rest, -, six, -⟩ := still
  rw [rest]
  rintro (own | own | ⟨_, -, ⟨_, -, takes, -⟩ | ⟨_, -, takes, -⟩⟩)
  · have own : ([10, 0, 0, last] == natBytes 4 (167772162#u32 : U32).val || false) = true := own
    rw [Bool.or_false, beq_iff_eq] at own
    have own : [10, 0, 0, last] = [10, 0, 0, 2] := own
    exact other (by simpa using own)
  · have own : (st.q.six.held.any fun e => [10, 0, 0, last] == e.1) = true := own
    rw [six] at own
    cases own
  · cases takes
  · cases takes

/-- A UDP datagram from 10.0.0.9 to 10.0.0.2, to a port that is closed. -/
def toClosedPort : List UInt8 :=
  [0x45, 0, 0, 32, 0, 0, 0, 0, 64, 17, 0x66, 0xc3, 10, 0, 0, 9, 10, 0, 0, 2, 0x9c, 0x40, 0, 9, 0, 12, 0, 0, 1, 2, 3, 4]

abbrev refused : Whole.FromTransport := .handBack toClosedPort .unicast .noPort

/-- RFC 1122 3.2.2 lets a host answer it. -/
theorem may_answer {cfg : HostConfig} (cast : ∀ a, cfg.broadcast4 a = (a == [10, 0, 0, 255])) :
    ¬ (Icmp4ErrorForbidden (errorContext4 cfg cfg.upper4).srcIsBroadcast
          ⟨datagram4 toClosedPort, .unicast, broadcastTo4 cfg (destination4 toClosedPort)⟩ ∨
        (errorContext4 cfg cfg.upper4).host.directedBroadcast (addr4 (destination4 toClosedPort))) := by
  rintro (h | h)
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd (show _ ∧ _ ∧ icmp4IsErrorType (byteAt (datagram4 toClosedPort) (v4HeaderLen (datagram4 toClosedPort))) = true from h).1
        (show ¬ v4Protocol (datagram4 toClosedPort) = 1 by decide)
    · have h : broadcastTo4 cfg (destination4 toClosedPort) = true := h
      rw [broadcastTo4, cast] at h
      exact absurd h (by decide)
    · exact absurd (show v4IsMulticast (BitVec.ofNat 32 (v4Dst (datagram4 toClosedPort))) from h) (by unfold v4IsMulticast; decide)
    · exact absurd (show v4IsLimitedBroadcast (BitVec.ofNat 32 (v4Dst (datagram4 toClosedPort))) from h) (by unfold v4IsLimitedBroadcast; decide)
    · exact absurd (show v4IsThisNetwork (BitVec.ofNat 32 (v4Dst (datagram4 toClosedPort))) from h) (by unfold v4IsThisNetwork; decide)
    · exact absurd (show (StackBoundary.LinkCast.unicast == .broadcast) = true from h) (by decide)
    · exact absurd (show v4FragmentOffset (datagram4 toClosedPort) ≠ 0 from h) (by decide)
    · exact absurd (show v4IsThisNetwork (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))) from h) (by unfold v4IsThisNetwork; decide)
    · exact absurd (show v4IsLoopback (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))) from h) (by unfold v4IsLoopback; decide)
    · have h : (cfg.broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))).toNat) ||
          linkLocalBroadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))).toNat)) = true := h
      rw [cast] at h
      exact absurd h (by decide)
    · exact absurd (show v4IsLimitedBroadcast (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))) from h) (by unfold v4IsLimitedBroadcast; decide)
    · exact absurd (show v4IsMulticast (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))) from h) (by unfold v4IsMulticast; decide)
    · exact absurd (show v4IsClassE (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))) from h) (by unfold v4IsClassE v4IsLimitedBroadcast; decide)
  · have h : cfg.broadcast4 (natBytes 4 (addr4 (destination4 toClosedPort)).toNat) = true := h
    rw [cast] at h
    exact absurd h (by decide)

/-- One error is within the rate. -/
theorem one_within_rate (now : Nat) : ¬ ErrorLimit [] now := fun over => over fun t w => by
  simp only [List.nil_append, List.map_cons, List.map_nil]
  exact (List.length_filter_le _ _).trans (by simp [ipHostChoices]; omega)

/-- The host has no reason to say nothing about it. -/
theorem no_reason {c₀ : Config} (mtu : c₀.mtu.val = 1500) {st : IpEvolvedState} (still : SameHost host st)
    (empty : st.q.owed = []) (at_ : U64) :
    ¬ QuietRefusal4 c₀ (hostConfigTaking (st.hostConfig c₀) (st.takenFor4 at_ toClosedPort)) st [] at_ toClosedPort .unicast := by
  obtain ⟨rest, ring, six, loopback, timeout, gateway, -⟩ := still
  have wide : st.takenFor4 at_ toClosedPort = {} := by
    rw [rest]
    unfold IpEvolvedState.takenFor4 IpEvolvedState.takes4
    simp [host]
  rw [wide]
  intro quiet
  cases quiet with
  | forbidden h =>
    rw [rest] at h
    exact may_answer (fun a => by
      show (a == natBytes 4 _ || false) = _
      rw [Bool.or_false]
      exact congrArg (a == ·) (by decide)) h
  | groupFrame h => cases h
  | gone h => rw [rest] at h; exact Bool.noConfusion (show true = false from h)
  | limit h => exact one_within_rate _ h
  | ring h => rw [ring, State.messages, empty] at h; exact absurd h (by decide)
  | noHop h =>
    rw [rest] at h
    exact h ⟨_, .onLink (by rfl)⟩
  | tooLong h => rw [mtu] at h; exact absurd h (by decide)

/-- A host that sends nothing. -/
theorem dropped_refuted {c₀ : Config} (mtu : c₀.mtu.val = 1500) : ¬ Recorded c₀ host [refused] [] := by
  rintro ⟨log, st, run, ⟨_, turns, -⟩, below, settings, kept, above, down, empty⟩
  obtain ⟨st₁, owe, sent, cfg, still, owed, -, reason, -, split, out, -⟩ :=
    answered_run run turns (fun same => not_its_own (last := 9) same (by decide)) rfl rfl rfl (by decide) below settings kept above
  rw [down] at out
  have : sent = [] := by simpa using out.symm
  obtain ⟨at_, reason⟩ := reason (by rw [split, this, empty]; rfl)
  exact no_reason mtu still owed at_ reason

/-- A host whose errors about datagrams it sent to itself take the places of those for others: nothing but such errors came before,
and it says that the rate leaves none for a neighbor. -/
theorem errorsInside_refuted {c₀ : Config} (mtu : c₀.mtu.val = 1500) {log : List IpNativeRoutedEv} {st : IpEvolvedState} {now : Nat}
    (inside : ∀ e ∈ log, insideOnly e = true) (still : SameHost host st) (empty : st.q.owed = []) :
    ¬ Explained c₀ (errors4 log) st (.evolved (.normal (.handBack4 now toClosedPort .unicast .noPort []))) := by
  rintro ⟨-, reason⟩
  obtain ⟨at_, -, reason⟩ := reason rfl
  rw [show errors4 log = [] from List.filterMap_eq_nil_iff.mpr fun e mem => ite_eq_left (inside e mem)] at reason
  exact no_reason mtu still empty at_ reason

/-- A host that sends its answer twice, whatever the answer is. -/
theorem sendsErrorTwice_refuted {c₀ : Config} (f : StackBoundary.Frame) : ¬ Recorded c₀ host [refused] [f, f] := by
  rintro ⟨log, st, run, ⟨_, turns, -⟩, below, settings, kept, above, down, empty⟩
  obtain ⟨st₁, owe, sent, cfg, still, owed, owes, -, -, split, out, -⟩ :=
    answered_run run turns (fun same => not_its_own (last := 9) same (by decide)) rfl rfl rfl (by decide) below settings kept above
  rw [down] at out
  have : sent = [f, f] := by
    refine (List.map_injective_iff.mpr (fun a b h => ?_) out).symm
    injection h
  rw [this, empty] at split
  subst split
  rcases owes with h | ⟨_, d, _, -, carries, -⟩
  · cases h
  rcases carries with ⟨g, h, -⟩ | ⟨-, dgs, parts, len, all⟩
  · simp at h
  match dgs, len with
  | [a, b], _ =>
    have first := all (a, f) (by simp)
    have second := all (b, f) (by simp)
    have same : a = b := Option.some.inj (first.1.1.2.2.2.2.symm.trans second.1.1.2.2.2.2)
    subst same
    have one := parts.2.2.2.2.2 0 a rfl
    have two := parts.2.2.2.2.2 1 a rfl
    have full : a.payload.length ≠ 0 := by simpa using one.2.1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at one two
    omega

/-- A host that sends a message for no event. -/
theorem invented_refuted {c₀ : Config} (f : StackBoundary.Frame) : ¬ Recorded c₀ host [] [f] := by
  rintro ⟨log, st, run, ⟨_, turns, -⟩, below, settings, -, above, down, -⟩
  obtain ⟨-, -, out, -⟩ := idle_run run turns rfl rfl rfl fun e h => ⟨below e h, List.flatMap_eq_nil_iff.mp above e h, settings e h⟩
  rw [down] at out
  cases out

/-- An Echo Request from 10.0.0.9 to 10.0.0.2. -/
def echoRequest : List UInt8 :=
  [0x45, 0, 0, 28, 0, 0, 0, 0, 64, 1, 0x66, 0xd7, 10, 0, 0, 9, 10, 0, 0, 2, 8, 0, 0xf7, 0xf6, 0, 7, 0, 2]

/-- A host that leaves an Echo Request alone though it owes nothing. -/
theorem ignored_refuted {c₀ : Config} {done : List IpNativeRoutedEv} (still : ∀ e ∈ done, Quiet c₀ e)
    (turned : TurnedBack c₀ done) (link) : ¬ IpBusy c₀ (· = host) done (.input (.ipv4 echoRequest link)) := by
  rintro ⟨st, run, full, -⟩
  obtain ⟨same, empty, -⟩ := idle_run run turned.choose_spec.1 rfl rfl rfl still
  rw [same.book.ring, State.messages, empty] at full
  exact absurd full (by decide)

/-- A host that leaves a Redirect alone, whatever it owes (RFC 1122 3.2.2.2: "A host receiving a Redirect message MUST
update its routing information accordingly"). -/
theorem redirect_left_refuted {c₀ : Config} {start : IpEvolvedState → Prop} {done : List IpNativeRoutedEv} {p : List UInt8}
    (redirect : byteAt (payload4 p) 0 = 5) (link) : ¬ IpBusy c₀ start done (.input (.ipv4 p link)) :=
  fun ⟨_, _, _, echo⟩ => absurd (redirect.symm.trans echo) (by decide)

end StackAccept
