import StackProofs.Acceptance.ControlOwed

/-! # Hosts that lose, repeat or invent a control message do not meet the rules

Five wrong hosts, each beside what a program and the device see: one that sends nothing for a
datagram to a closed port, one that sends the error twice, one that sends a message for no event,
one that leaves a packet alone though it owes nothing, and one that leaves a Redirect alone. No record explains them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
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
an IPv6 one that became too long for its path. -/
inductive OwedMoves : List StackBoundary.Frame → List StackBoundary.Frame → List Whole.Down → Prop
  | none (owed) : OwedMoves owed owed []
  | sent (f rest) : OwedMoves (f :: rest) rest [.frame f]
  | tooBig (f rest) (v6 : byteAt f.bytes 0 / 16 = 6) : OwedMoves (f :: rest) rest []

abbrev rules (H : Whole.Hosts) := Whole.whole H ipHostChoices

theorem step_quiet {cfg : HostConfig} {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.Step cfg ipHostChoices q ev q') (below : (rules H).below ev = []) (above : (rules H).above ev = [])
    (none : q.reasm = []) : Same q q' ∧ OwedMoves q.owed q'.owed ((rules H).down ev) := by
  cases ev
  case out now f =>
    obtain ⟨rest, paths, owed, step⟩ := step
    obtain ⟨-, -, -, -, step⟩ := step
    split at step
    · subst step; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, none⟩, by rw [owed]; exact .sent f rest⟩
    · obtain ⟨d, -, -, step⟩ := step
      subst step; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, none⟩, by rw [owed]; exact .sent f rest⟩
  case outTooBig now f =>
    obtain ⟨rest, owed, v6, -, step⟩ := step
    subst step
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, none⟩, by rw [owed]; exact .tooBig f rest (of_decide_eq_true v6).2⟩
  all_goals first
    | exact absurd below (List.cons_ne_nil _ _)
    | exact absurd above (List.cons_ne_nil _ _)
    | (simp only [Whole.Step, none, List.not_mem_nil, false_and, exists_false] at step; done)
    | (obtain ⟨paths, -, step⟩ := step; subst step; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, none⟩, .none _⟩)

theorem hostStep_quiet {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.HostStep H ipHostChoices q ev q') (below : (rules H).below ev = []) (above : (rules H).above ev = [])
    (none : q.reasm = []) : Same q q' ∧ OwedMoves q.owed q'.owed ((rules H).down ev) := by
  cases ev
  case linkMtu | linkAddress => exact absurd below (List.cons_ne_nil _ _)
  case setGateway4 => exact absurd above (List.cons_ne_nil _ _)
  all_goals exact step_quiet (cfg := H.now q) (H := H) step below above none

theorem takenStep_quiet {wide cfg : HostConfig} {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ipHostChoices q ev q') (below : (rules H).below ev = []) (above : (rules H).above ev = [])
    (none : q.reasm = []) : Same q q' ∧ OwedMoves q.owed q'.owed ((rules H).down ev) := by
  cases ev
  case reject6 => exact absurd below (List.cons_ne_nil _ _)
  case handBack6 => exact absurd above (List.cons_ne_nil _ _)
  case completeReasmReject6 =>
    simp only [TakenStep, none, List.not_mem_nil, false_and, exists_false] at step
  all_goals exact step_quiet (cfg := wide) (H := H) step below above none

/-- The host is as it was but for its book. -/
structure SameHost (st st' : IpEvolvedState) : Prop where
  rest : st' = { st with q := st'.q }
  book : Same st.q st'.q

theorem SameHost.trans {a b c : IpEvolvedState} (ab : SameHost a b) (bc : SameHost b c) : SameHost a c := by
  refine ⟨?_, ab.book.trans bc.book⟩
  rw [bc.rest, ab.rest]

/-- An event that takes nothing from below leaves the host as it was but for its book. -/
theorem after_quiet {H : Whole.Hosts} {st : IpEvolvedState} {ev : Whole.Ev} {q' : Whole.State}
    (below : (rules H).below ev = []) : st.after ev q' = { st with q := q' } := by
  cases ev <;> first | rfl | exact absurd below (List.cons_ne_nil _ _)

/-- A quiet event sends at most the first owed message. -/
theorem quiet {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (still : Quiet c₀ e) (none : st.q.reasm = []) :
    SameHost st st' ∧ OwedMoves st.q.owed st'.q.owed (ipNativeRoutedDown c₀ e) := by
  obtain ⟨below, above, settings⟩ := still
  cases e with
  | orderedExpire4 => simp only [IpNativeRoutedStep, RoutedOver, none, List.not_mem_nil, false_and, exists_false] at step
  | routedRedirect4 now k =>
    cases k with
    | none => exact absurd below (List.cons_ne_nil _ _)
    | some k => simp only [IpNativeRoutedStep, RoutedOver, none, List.not_mem_nil, false_and, exists_false] at step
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
      obtain ⟨rest, owed, -, -, -, rfl⟩ := step
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, none⟩, by rw [owed]; exact .sent f rest⟩
    | configuredOutUnsent => exact absurd below (List.cons_ne_nil _ _)
    | configuredExpire4 =>
      obtain ⟨_, member, -⟩ := step
      rw [none] at member
      cases member
    | configuredReconfig6 =>
      obtain ⟨-, -, -, -, step⟩ := step
      rcases step with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;>
        rw [report] at below <;> exact absurd below (List.cons_ne_nil _ _)

/-- An event that hands an IPv4 datagram back is IP's own rule for it. -/
theorem handedBack {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {past : List Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {why : HandBack} (step : IpNativeRoutedStep c₀ st e st')
    (above : ipNativeRoutedAbove c₀ e = [.handBack p link why]) (explained : Explained c₀ past st e)
    (settings : KeepsSettings e) (v4 : version p = 4) :
    ∃ now owe cfg, wholeEvent e = some (.handBack4 now p link why owe) ∧
      HandBack4 cfg st.q.paths p link why owe ∧ ipNativeRoutedDown c₀ e = [] ∧
      st' = { st with q := { st.q with owed := st.q.owed ++ owe } } := by
  have six {now why' owe} (known : wholeEvent e = some (.handBack6 now p link why' owe)) : False := by
    rw [Explained, known] at explained
    exact absurd (v4.symm.trans explained.1) (by decide)
  cases e with
  | orderedExpire4 => exact absurd above.symm (List.cons_ne_nil _ _)
  | routedRedirect4 => exact absurd above.symm (List.cons_ne_nil _ _)
  | evolved ev =>
    obtain ⟨step, -, -⟩ := step
    cases ev with
    | commit | setting => exact settings.elim
    | configuredOut | configuredOutUnsent | configuredExpire4 | configuredReconfig6 =>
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
    simp only [List.filterMap_cons, List.filterMap_nil]
    split
    · simp
    · next h' =>
      split at h'
      · next h'' => exact (h _ _ _ _ _ h'').elim
      · cases h'
  intro now p link why owe known
  cases e with
  | orderedExpire4 | routedRedirect4 => cases known
  | evolved ev =>
    cases ev <;> simp only [wholeEvent, Option.some.injEq, reduceCtorEq] at known
    case configuredReconfig6 =>
      obtain ⟨⟨-, -, -, -, step⟩, -, -⟩ := step
      rcases step with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;> rw [report] at known <;> cases known
    all_goals subst known; exact absurd above (List.cons_ne_nil _ _)

/-- Nothing came to a host at rest: it stays at rest and sends nothing. -/
theorem idle_run {c₀ : Config} {st₀ st : IpEvolvedState} {log : List IpNativeRoutedEv}
    (run : ControlRun c₀ (· = st₀) log st) (owed : st₀.q.owed = []) (none : st₀.q.reasm = [])
    (still : ∀ e ∈ log, Quiet c₀ e) :
    SameHost st₀ st ∧ st.q.owed = [] ∧ log.flatMap (ipNativeRoutedDown c₀) = [] ∧ errors4 log = [] := by
  induction run with
  | nil made => subst made; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, none⟩, owed, rfl, rfl⟩
  | @next log st st' e run step _ _ _ ih =>
    obtain ⟨same, empty, down, errors⟩ := ih fun e h => still e (List.mem_append_left _ h)
    have here := still e (List.mem_append_right _ (List.mem_singleton_self e))
    obtain ⟨more, moves⟩ := quiet step here same.book.reasm
    rw [empty] at moves
    have ⟨left, out⟩ : st'.q.owed = [] ∧ ipNativeRoutedDown c₀ e = [] := by
      generalize st'.q.owed = a, ipNativeRoutedDown c₀ e = b at moves
      cases moves; exact ⟨rfl, rfl⟩
    exact ⟨same.trans more, left, by simp [down, out], (not_error4 step here.above log).trans errors⟩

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

theorem owes4 {cfg : HostConfig} {paths : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    {owe : List StackBoundary.Frame} (owes : HandBack4 cfg paths p link why owe) :
    ∀ f ∈ owe, byteAt f.bytes 0 / 16 ≠ 6 := by
  have not6 {d : Ipv4Datagram} {b : List UInt8} (h : Ipv4Encodes d b) : byteAt b 0 / 16 ≠ 6 := by
    intro v6
    have long : 20 ≤ b.length := by
      have meaning := h.2.2.2.2
      unfold ipv4Meaning at meaning
      simp only at meaning
      split at meaning
      · next ok => exact ok.1
      · cases meaning
    exact h.1 .badVersion ⟨by omega, by unfold v4Version; omega⟩
  intro f mem
  rcases owes with rfl | ⟨_, out, _, -, carries, -⟩
  · cases mem
  rcases carries with ⟨g, rfl, carry, -⟩ | ⟨-, dgs, -, len, all⟩
  · rw [List.mem_singleton] at mem
    subst mem
    exact not6 carry.1
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    have := all (dgs[i]'(len ▸ hi), owe[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [hi, ← len], by simp⟩)
    exact not6 this.1.1

/-- A host at rest is handed one refused IPv4 datagram: what it sends and still owes is one answer
to it by IP's rule, and no answer has its reason. -/
theorem answered_run {c₀ : Config} {st₀ st : IpEvolvedState} {log : List IpNativeRoutedEv} {p : List UInt8}
    {link : StackBoundary.LinkCast} {why : HandBack} (run : ControlRun c₀ (· = st₀) log st)
    (owed : st₀.q.owed = []) (none : st₀.q.reasm = []) (v4 : version p = 4)
    (below : ∀ e ∈ log, ipNativeRoutedBelow c₀ e = []) (settings : ∀ e ∈ log, KeepsSettings e)
    (above : log.flatMap (ipNativeRoutedAbove c₀) = [.handBack p link why]) :
    ∃ st₁ owe sent cfg, SameHost st₀ st₁ ∧ st₁.q.owed = [] ∧ HandBack4 cfg st₁.q.paths p link why owe ∧
      (owe = [] → ∃ at_ : U64, QuietRefusal4 c₀ st₁ [] at_ p link) ∧ st.q.reasm = [] ∧
      owe = sent ++ st.q.owed ∧ log.flatMap (ipNativeRoutedDown c₀) = sent.map .frame := by
  induction run with
  | nil => cases above
  | @next log st st' e run step explained _ _ ih =>
    have below' := fun e h => below e (List.mem_append_left _ h)
    have settings' := fun e h => settings e (List.mem_append_left _ h)
    have last := List.mem_append_right log (List.mem_singleton_self e)
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at above ⊢
    rcases List.append_eq_singleton_iff.mp above with ⟨before, now⟩ | ⟨before, now⟩
    · obtain ⟨still, empty, down, errors⟩ := idle_run run owed none fun e h =>
        ⟨below' e h, List.flatMap_eq_nil_iff.mp before e h, settings' e h⟩
      rw [errors] at explained
      obtain ⟨at_, owe, cfg, known, owes, quietly, rfl⟩ := handedBack step now explained (settings e last) v4
      refine ⟨st, owe, [], cfg, still, empty, owes, ?_, still.book.reasm, by simp [empty],
        by simp [down, quietly]⟩
      intro nothing
      rw [Explained, known] at explained
      obtain ⟨clock, -, reason⟩ := explained.2 nothing
      exact ⟨clock, reason⟩
    · obtain ⟨st₁, owe, sent, cfg, still, empty, owes, reason, open_, split, down⟩ := ih below' settings' before
      obtain ⟨more, moves⟩ := quiet step ⟨below e last, now, settings e last⟩ open_
      obtain ⟨gone, out, split'⟩ := drained (owes4 owes) split moves
      exact ⟨st₁, owe, sent ++ gone, cfg, still, empty, owes, reason, more.book.reasm, split', by simp [down, out]⟩

/-! ## The wrong hosts -/

/-- A record explains that the host, at rest in `st₀`, was handed `above` by the transports and
nothing else, sent `sent`, and is at rest again. `ProgramMeetsRfc` asks for such a record of every
stretch between two polls that send all (`ControlRun`, `CallShows`, `PollDoes`). -/
def Recorded (c₀ : Config) (st₀ : IpEvolvedState) (above : List Whole.FromTransport)
    (sent : List StackBoundary.Frame) : Prop :=
  ∃ log st, ControlRun c₀ (· = st₀) log st ∧ (∀ e ∈ log, ipNativeRoutedBelow c₀ e = []) ∧
    (∀ e ∈ log, KeepsSettings e) ∧ log.flatMap (ipNativeRoutedAbove c₀) = above ∧
    log.flatMap (ipNativeRoutedDown c₀) = sent.map .frame ∧ st.q.owed = []

/-- The host 10.0.0.2/24, at rest. -/
def host : IpEvolvedState where
  anyIp := false
  groups4 := []
  groups6 := []
  places6 := 4
  timeout4 := 60000#u64
  gateway4 := 0#u32
  addrs4 := [⟨167772162#u32, 24#u8⟩]
  routes4 := []
  default4 := 0
  routes6 := []
  default6 := 0
  q := { paths := ⟨[], [], [], []⟩, owed := [], errors6 := [], sent4 := [], sent6 := [], sent6Frag := [], reasm := [],
         slots := 4, ring := 4, timeout4 := 60000 }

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
    · have h : cfg.broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))).toNat) = true := h
      rw [cast] at h
      exact absurd h (by decide)
    · exact absurd (show v4IsLimitedBroadcast (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))) from h) (by unfold v4IsLimitedBroadcast; decide)
    · exact absurd (show v4IsMulticast (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))) from h) (by unfold v4IsMulticast; decide)
    · exact absurd (show v4IsClassE (BitVec.ofNat 32 (v4Src (datagram4 toClosedPort))) from h) (by unfold v4IsClassE v4IsLimitedBroadcast; decide)
  · have h : cfg.broadcast4 (natBytes 4 (addr4 (destination4 toClosedPort)).toNat) = true := h
    rw [cast] at h
    exact absurd h (by decide)

/-- The host has no reason to say nothing about it. -/
theorem no_reason {c₀ : Config} (mtu : c₀.mtu.val = 1500) {st : IpEvolvedState} (still : SameHost host st)
    (empty : st.q.owed = []) (at_ : U64) : ¬ QuietRefusal4 c₀ st [] at_ toClosedPort .unicast := by
  obtain ⟨rest, ring, six, loopback, timeout, gateway, -⟩ := still
  have wide : st.takenFor4 at_ toClosedPort = {} := by
    rw [rest]
    unfold IpEvolvedState.takenFor4 IpEvolvedState.takes4
    simp [host]
  intro quiet
  cases quiet with
  | forbidden h =>
    rw [wide, rest] at h
    exact may_answer (fun a => by
      show (a == natBytes 4 _ || false) = _
      rw [Bool.or_false]
      exact congrArg (a == ·) (by decide)) h
  | groupFrame h => cases h
  | gone h => rw [wide, rest] at h; exact Bool.noConfusion (show true = false from h)
  | limit h =>
    refine h fun t w => ?_
    simp only [List.nil_append, List.map_cons, List.map_nil]
    exact (List.length_filter_le _ _).trans (by simp [ipHostChoices]; omega)
  | ring h => rw [ring, State.messages, empty] at h; exact absurd h (by decide)
  | noHop h =>
    rw [wide, rest] at h
    exact h ⟨_, .onLink (by rfl)⟩
  | tooLong h => rw [mtu] at h; exact absurd h (by decide)

/-- A host that sends nothing. -/
theorem dropped_refuted {c₀ : Config} (mtu : c₀.mtu.val = 1500) : ¬ Recorded c₀ host [refused] [] := by
  rintro ⟨log, st, run, below, settings, above, down, empty⟩
  obtain ⟨st₁, owe, sent, cfg, still, owed, -, reason, -, split, out⟩ :=
    answered_run run rfl rfl (by decide) below settings above
  rw [down] at out
  have : sent = [] := by simpa using out.symm
  obtain ⟨at_, reason⟩ := reason (by rw [split, this, empty]; rfl)
  exact no_reason mtu still owed at_ reason

/-- A host that sends its answer twice, whatever the answer is. -/
theorem sendsErrorTwice_refuted {c₀ : Config} (f : StackBoundary.Frame) : ¬ Recorded c₀ host [refused] [f, f] := by
  rintro ⟨log, st, run, below, settings, above, down, empty⟩
  obtain ⟨st₁, owe, sent, cfg, still, owed, owes, -, -, split, out⟩ :=
    answered_run run rfl rfl (by decide) below settings above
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
  rintro ⟨log, st, run, below, settings, above, down, -⟩
  obtain ⟨-, -, out, -⟩ := idle_run run rfl rfl fun e h => ⟨below e h, List.flatMap_eq_nil_iff.mp above e h, settings e h⟩
  rw [down] at out
  cases out

/-- An Echo Request from 10.0.0.9 to 10.0.0.2. -/
def echoRequest : List UInt8 :=
  [0x45, 0, 0, 28, 0, 0, 0, 0, 64, 1, 0x66, 0xd7, 10, 0, 0, 9, 10, 0, 0, 2, 8, 0, 0xf7, 0xf6, 0, 7, 0, 2]

/-- A host that leaves an Echo Request alone though it owes nothing. -/
theorem ignored_refuted {c₀ : Config} {done : List IpNativeRoutedEv} (still : ∀ e ∈ done, Quiet c₀ e) (link) :
    ¬ IpBusy c₀ (· = host) done (.input (.ipv4 echoRequest link)) := by
  rintro ⟨st, run, full, -⟩
  obtain ⟨same, empty, -⟩ := idle_run run rfl rfl still
  rw [same.book.ring, State.messages, empty] at full
  exact absurd full (by decide)

/-- A host that leaves a Redirect alone, whatever it owes (RFC 1122 3.2.2.2: "A host receiving a Redirect message MUST
update its routing information accordingly"). -/
theorem redirect_left_refuted {c₀ : Config} {start : IpEvolvedState → Prop} {done : List IpNativeRoutedEv} {p : List UInt8}
    (redirect : byteAt (payload4 p) 0 = 5) (link) : ¬ IpBusy c₀ start done (.input (.ipv4 p link)) :=
  fun ⟨_, _, _, echo⟩ => absurd (redirect.symm.trans echo) (by decide)

end StackAccept
