import Ip.Witnesses.HostPaths
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Form.Draws4
import IpLayer.Top.Runs.TakenStep
import RfcFormIpHostDraws4Refuses

/-! A host that sends one IPv4 Identification twice within a millisecond is refused by the counted
rule, whatever its counters: by `Ipv4IdentificationCounted` itself (`counted_refuses_twice`), by the
host rules with it (`wholeExceptIds4_refuses_twice`) and by the steps of the routed form
(`countedIds4_refuses_twice`). Nothing else is wrong with the two sends of the host rules: each is a step
that every other rule allows, and the first alone is allowed. -/

set_option autoImplicit false

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.AuditR3Witnesses FictionetSpec.Ip.AuditClaudeWitnesses
open Machines

namespace IpLayerTop.SentTwice

/-- One datagram with DF clear sent at 0 ms and again, with the same Identification, at 1 ms, both
to live 120 s: refused for every counter. -/
theorem counted_refuses_twice (counter : BitVec 32 → BitVec 32 → Nat → Nat) {d : Ipv4Datagram}
    (fragments : ¬ Ipv4Atomic d) :
    ¬ Ipv4IdentificationCounted counter [d, d] [(0, 120000, 0), (1, 120000, 1)] := by
  intro holds
  have between := holds.2 0 1 0 1 120000 120000 0 1 d d (by decide) rfl rfl rfl rfl fragments fragments
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩
  simp at between

/-- A host at 192.0.2.2 with the router 192.0.2.1. -/
def oneHost : Hosts := ⟨fun _ _ _ _ _ => gwCfg, ⟨[], [], none, none⟩, none, false, 0, 4, False⟩

/-- It before it sent anything. -/
def before : State :=
  { paths := emptyPaths, owed := [], errors6 := [], sent4 := [], sent6 := [], sent6Frag := [], reasm := [],
    slots := 4, ring := 2 }

/-- It after sending `nonLoopDatagram` at the times `sent`. -/
def after (sent : List Nat) : State :=
  { before with paths := afterNonLoopPaths, sent4 := sent.map (·, 120000, nonLoopDatagram) }

/-- It sends the UDP datagram `nonLoopDatagram`, DF clear, to 198.51.100.1 at `now`. -/
def sends (now : Nat) : Ev :=
  .send4 now 0 nonLoopReq (.sent peerIp4 [nonLoopDatagram]) [⟨peerIp4, nonLoopWire, 0⟩] .sent

theorem nonLoop_fragments : ¬ Ipv4Atomic nonLoopDatagram := by
  unfold Ipv4Atomic
  decide +kernel

theorem nonLoop_built : Ipv4Built gwCfg 0 nonLoopReq nonLoopDatagram := by
  refine ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨[], none, by decide +kernel, ?_⟩, by decide +kernel, ⟨nonLoopWire, nonLoopWire_encodes⟩, ?_⟩
  · rw [nonLoopDatagram_options]
    exact ⟨fun _ h => (nomatch h), rfl, fun _ _ _ h => by simp at h⟩
  · unfold Ipv4HostMaySend hostAddresses v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast v4IsLoopback
    decide +kernel

/-- Each send is one every rule of the host allows, from a state with no datagram on the list. -/
theorem sends_step (ch : Choices) (now : Nat) {q : State}
    (paths : q.paths = emptyPaths ∨ q.paths = afterNonLoopPaths) (cache : q.pmtu4 = Pmtu4Cache.empty 61)
    (none_ : q.sent4 = []) :
    HostStep oneHost ch q (sends now)
      { q with paths := afterNonLoopPaths, sent4 := [(now, 120000, nonLoopDatagram)] } := by
  have remote : direct gwCfg false nonLoopReq.source nonLoopReq.destination = false := by decide +kernel
  have legal : LinkBroadcastLegal gwCfg (sendKey nonLoopReq) peerIp4 := by decide +kernel
  have sendable : Ipv4Sendable (oneHost.now q) q.paths 0 nonLoopReq peerIp4 nonLoopDatagram
      afterNonLoopPaths false := by
    refine ⟨nonLoop_built, ?_, ?_, fun _ => by decide +kernel⟩
    · rcases paths with is | is <;> rw [is]
      · refine .byDefault peerIp4 remote ?_ (show peerIp4 ∈ defaultGateways gwCfg false by decide +kernel) ?_ legal
        · intro e he; simp [HostPaths.route, emptyPaths] at he
        · rintro ⟨-, h, -⟩; simp [emptyPaths] at h
      · refine .cached ⟨sendKey nonLoopReq, peerIp4, none⟩ remote (by simp [HostPaths.route, afterNonLoopPaths]) nofun ?_ legal
        rintro ⟨-, h, -⟩; simp [afterNonLoopPaths] at h
    · rcases paths with is | is <;> rw [is] <;>
        exact ⟨rfl, rfl, rfl, fun e he => by simp [afterNonLoopPaths] at he; exact .inr he,
          fun _ => by simp [HostPaths.route, afterNonLoopPaths, emptyPaths, Option.filter]⟩
  have limit : sendLimit4 gwCfg q.paths q.pmtu4 nonLoopReq = 1500 := by
    rcases paths with is | is <;> rw [is, cache] <;> decide +kernel
  simp only [HostStep, sends, Step]
  refine ⟨by simp, afterNonLoopPaths, ⟨fun _ => true, by simp, nonLoopDatagram, ?_, .inl ⟨?_, rfl⟩⟩, ?_, rfl, ?_, ?_⟩
  · rw [cache]; exact sendable
  · change _ ≤ sendLimit4 gwCfg q.paths q.pmtu4 nonLoopReq
    rw [limit]; decide +kernel
  · refine ⟨rfl, fun p mem => ?_⟩
    obtain rfl : p = (nonLoopDatagram, ⟨peerIp4, nonLoopWire, 0⟩) := by simpa using mem
    exact ⟨rfl, nonLoopWire_encodes, (by decide +kernel : nonLoopWire.length ≤ 1500), by decide +kernel⟩
  · rw [none_]; exact (uniqueEach_single _ _ _).2 (by decide : 0 < 120000)
  · rw [none_]; rfl

theorem before_starts : State.Initial before ∧ oneHost.Start before := by
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl⟩

theorem first_any (ch : Choices) : HostStepAnyIds4 oneHost ch before (sends 0) (after [0]) :=
  ⟨_, sends_step ch 0 (.inl rfl) rfl rfl, rfl⟩

theorem second_any (ch : Choices) : HostStepAnyIds4 oneHost ch (after [0]) (sends 1) (after [0, 1]) :=
  ⟨_, sends_step ch 1 (.inr rfl) rfl rfl, rfl⟩

/-- One datagram sent keeps the counted rule. -/
theorem counted_once (counter : BitVec 32 → BitVec 32 → Nat → Nat) (d : Ipv4Datagram) :
    Ipv4IdentificationCounted counter [d] [(0, 120000, 0)] := by
  refine ⟨fun _ _ _ mem => by simp at mem; omega, fun i j _ _ _ _ _ _ _ _ ne hi hj => ?_⟩
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hj
  simp at hi hj
  omega

theorem runs_last {S E : Type} {start : S → Prop} {step : S → E → S → Prop} {log : List E} {e : E} {q' : S}
    (runs : Rfc.Runs start step (log ++ [e]) q') : ∃ q, Rfc.Runs start step log q ∧ step q e q' := by
  generalize is : log ++ [e] = l at runs
  cases runs with
  | nil => simp at is
  | snoc runs last =>
    obtain ⟨rfl, same⟩ := List.append_inj' is rfl
    obtain rfl : e = _ := by simpa using same
    exact ⟨_, runs, last⟩

/-- The host rules with the counted rule refuse the host that sends one Identification twice within a
millisecond. They allow the first send, and with no rule on Identifications both. -/
theorem wholeExceptIds4_refuses_twice (counter : BitVec 32 → BitVec 32 → Nat → Nat) (ch : Choices) :
    let counted := wholeExceptIds4 Ipv4IdentificationUniqueEach (Ipv4IdentificationCounted counter) oneHost ch
    (wholeAnyIds4 oneHost ch).Allowed [sends 0, sends 1] ∧ counted.Allowed [sends 0] ∧
      ¬ counted.Allowed [sends 0, sends 1] := by
  refine ⟨⟨after [0, 1], ?_⟩, ⟨leftOutIds4_uniqueEach _ _, ?_⟩, ?_⟩
  · have none_ : Rfc.Runs (fun q => State.Initial q ∧ oneHost.Start q) (HostStepAnyIds4 oneHost ch) [] before :=
      .nil before_starts
    exact (none_.snoc (first_any ch)).snoc (second_any ch)
  · have none_ : Rfc.Runs (StartDraws4 oneHost) (StepDraws4 (Whole.CountedIds4 counter) oneHost ch) [] (before, {}) :=
      .nil ⟨before_starts.1, before_starts.2, rfl⟩
    exact ⟨_, none_.snoc (q' := (after [0], _)) ⟨first_any ch, rfl, fun _ => counted_once counter nonLoopDatagram⟩⟩
  · rintro ⟨-, ⟨q₂, a₂⟩, runs⟩
    obtain ⟨⟨q₁, a₁⟩, runs, second⟩ := runs_last (log := [sends 0]) runs
    obtain ⟨⟨q₀, a₀⟩, -, first⟩ := runs_last (log := []) runs
    exact counted_refuses_back_to_back counter first second ⟨rfl, rfl, rfl, rfl⟩ nonLoop_fragments nonLoop_fragments
      (by decide) (by decide : 1 < 0 + 120000)

/-- A datagram that goes to the link draws its number, and leaves at its time, to live the host's MDL. -/
private theorem wrap4_draws {keeps : IdRule4} {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {a a' : Draws4}
    {t c lookup : Nat} {req : Send} {x : List UInt8} {d : Ipv4Datagram} {frames : List StackBoundary.Frame}
    {u : StackBoundary.SendResult} {address : TakenAddress} {selected redirect}
    (step : RoutedDraws4 keeps c₀ (st, a)
      (.evolved (.routedWrap4 (.send4 t c req (.sent x [d]) frames u) lookup address selected redirect)) (st', a')) :
    keeps (a.drawn ++ [d]) (a.sent ++ [(t, (st.hostConfig c₀).mdl, a.drawn.length)]) ∧
      a'.drawn = a.drawn ++ [d] ∧ a'.sent = a.sent ++ [(t, (st.hostConfig c₀).mdl, a.drawn.length)] := by
  obtain ⟨⟨⟨_, _, _, _, _, _, _, is, -, -, -, -, ⟨_, ⟨_, one, rfl⟩, rfl⟩, rfl⟩, -⟩, rfl, kept⟩ := step
  obtain ⟨_, sent⟩ := step_send4_facts one
  obtain rfl := sent.state_eq
  have draws {to_ : IpEvolvedState} (grows : to_.q.sent4 = st.q.sent4 ++ [(t, (st.hostConfig c₀).mdl, d)]) :
      st.routedDraws4 c₀ (.evolved (.routedWrap4 (.send4 t c req (.sent x [d]) frames u) lookup address selected redirect)) to_ a =
        a.send [(t, (st.hostConfig c₀).mdl, d)] :=
    congrArg (a.send ·) (grows ▸ List.drop_left ..)
  rw [draws] at kept ⊢
  · exact ⟨kept, rfl, rfl⟩
  all_goals rfl

/-- The routed form refuses the second of two datagrams to the link in a row with one identity, neither atomic, while the first
may be alive: from every state of the host and every start of its counters. -/
theorem countedIds4_refuses_twice (c₀ : fictionet_layer_ip.Config) {st st₁ st₂ : IpEvolvedState} {a a₁ a₂ : Draws4}
    {t₁ c₁ t₂ c₂ l₁ l₂ : Nat} {req₁ req₂ : Send} {x₁ x₂ : List UInt8} {d₁ d₂ : Ipv4Datagram}
    {fr₁ fr₂ : List StackBoundary.Frame} {u₁ u₂ : StackBoundary.SendResult} {own₁ own₂ : TakenAddress} {by₁ by₂ re₁ re₂}
    (first : RoutedDraws4 (countedIds4 c₀) c₀ (st, a)
      (.evolved (.routedWrap4 (.send4 t₁ c₁ req₁ (.sent x₁ [d₁]) fr₁ u₁) l₁ own₁ by₁ re₁)) (st₁, a₁))
    (second : RoutedDraws4 (countedIds4 c₀) c₀ (st₁, a₁)
      (.evolved (.routedWrap4 (.send4 t₂ c₂ req₂ (.sent x₂ [d₂]) fr₂ u₂) l₂ own₂ by₂ re₂)) (st₂, a₂))
    (same : SameIpv4Datagram d₁ d₂) (fragments₁ : ¬ Ipv4Atomic d₁) (fragments₂ : ¬ Ipv4Atomic d₂) (later : t₁ ≤ t₂) :
    t₁ + (st.hostConfig c₀).mdl ≤ t₂ := by
  obtain ⟨-, drawn, sent⟩ := wrap4_draws first
  have counted := (wrap4_draws second).1.2 a.sent.length (a.sent.length + 1) t₁ t₂ (st.hostConfig c₀).mdl (st₁.hostConfig c₀).mdl
    a.drawn.length (a.drawn.length + 1) d₁ d₂ (Nat.ne_of_lt (Nat.lt_succ_self _)) (by simp [sent]) (by simp [drawn, sent])
    (by simp [drawn]) (by simp [drawn]) fragments₁ fragments₂ later
  exact Nat.le_of_not_lt fun alive => by simpa using counted alive same

end IpLayerTop.SentTwice
