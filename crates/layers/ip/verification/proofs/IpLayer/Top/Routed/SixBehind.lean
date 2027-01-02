import IpLayer.Top.Fragment.HeldTurn6
import IpLayer.Lemmas.Host.OwedSource

/-! # Between two packets only IPv6 messages come behind those owed

While IP puts no IPv4 datagram together. The first messages may go: the IPv6 ones that no longer fit their paths. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {t : Nat} {frames : List StackBoundary.Frame}

/-- An IPv6 packet to one station, not to a group. -/
structure SixToOne (f : StackBoundary.Frame) : Prop where
  long : 40 ≤ f.bytes.length
  version : byteAt f.bytes 0 / 16 = 6
  single : multicast6 (destination6 f.bytes) = false

/-- The messages `frames`, and behind them only IPv6 packets to one station each. -/
def SixBehind (frames owed : List StackBoundary.Frame) : Prop :=
  ∃ more, owed = frames ++ more ∧ ∀ f ∈ more, SixToOne f

/-- The rules put no IPv4 datagram together. -/
def NoneOf4 (q : Whole.State) : Prop := ∀ s d protocol id r, (Key.v4 s d protocol id, r) ∉ q.reasm

/-- An ICMPv6 error goes to the station whose packet it is about. -/
private theorem SixToOne.of_report {c : Ipv6Config} {n : Ipv6NodeAddresses} {a : Ipv6Arrival} {cause : Icmp6Cause}
    {required : Prop} {burst perSecond now : Nat} {past : List Nat} {f : StackBoundary.Frame} {x : Icmp6Message}
    (sent : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6)
    (report : Icmp6ReportFor c n a cause required burst perSecond now past (some (f.bytes, x))) : SixToOne f := by
  refine ⟨sent.1, sent.2, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, allowed, _, _, _, to_, _⟩ := report
  rw [IpLayerV6.destination6_eq _ sent.1, IpLayerV6.multicast6_natBytes (v6Dst f.bytes) (beNat_lt f.bytes 24 16), to_]
  exact Bool.eq_false_iff.mpr fun group => allowed (.inr (.inr (.inr (.inr (.inl group)))))

private theorem SixBehind.drop {f : StackBoundary.Frame} {rest : List StackBoundary.Frame} (behind : SixBehind frames (f :: rest))
    (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6) (six : byteAt f.bytes 0 / 16 = 6) :
    SixBehind frames (rest.dropWhile laterFragment) := by
  obtain ⟨more, owed, all⟩ := behind
  cases frames with
  | nil =>
    subst owed
    exact ⟨_, rfl, fun g inside => all g (.tail _ ((List.dropWhile_sublist _).subset inside))⟩
  | cons g _ => cases owed; exact absurd six (four _ (.head _))

private theorem SixBehind.quiet {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} (behind : SixBehind frames q.owed)
    (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6) (none_ : NoneOf4 q) (quiet : QuietEv t ev)
    (step : Whole.Step cfg ipChoices q ev q') : SixBehind frames q'.owed ∧ NoneOf4 q' := by
  rcases quiet with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, owe, rfl⟩
  · obtain ⟨_, _, rfl⟩ := step
    exact ⟨behind, none_⟩
  · obtain ⟨_, owed, six, _, rfl⟩ := step
    exact ⟨(owed ▸ behind).drop four (of_decide_eq_true six).2, none_⟩
  · obtain ⟨_, inside, ⟨_, _, _, _, rfl⟩, -⟩ := step
    exact absurd inside (none_ _ _ _ _ _)
  · obtain ⟨_, _, _, _, _, made, rfl⟩ := step
    refine ⟨?_, fun _ _ _ _ _ inside => none_ _ _ _ _ _ (List.mem_filter.mp inside).1⟩
    obtain ⟨more, owed, all⟩ := behind
    refine ⟨more ++ owe.toList, by simp [Whole.State.owe, owed], List.forall_mem_append.mpr ⟨all, ?_⟩⟩
    cases owe with
    | none => nofun
    | some f =>
      obtain ⟨_, _, _, _, _, _, report, rfl, bytes, _⟩ := made
      have sent := report6_sent (cfg := cfg) rfl report bytes
      exact List.forall_mem_singleton.mpr (.of_report ⟨sent.long, sent.version⟩ (bytes ▸ report))

/-- One event between two packets. -/
private theorem SixBehind.step (behind : SixBehind frames st.q.owed) (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6)
    (none_ : NoneOf4 st.q) {e : IpNativeRoutedEv} (between : Between t e) (step : IpNativeRoutedStep c₀ st e st') :
    SixBehind frames st'.q.owed ∧ NoneOf4 st'.q := by
  cases e with
  | routedRedirect4 | inHost => exact between.elim
  | orderedExpire4 =>
    obtain ⟨_, inside, ⟨_, _, _, _, rfl⟩, -⟩ := step
    exact absurd inside (none_ _ _ _ _ _)
  | evolved ev =>
    obtain ⟨step, -, -⟩ := step
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, q', went, rfl⟩, -⟩ := step
      rcases between.quietEv (.inl rfl) with quiet | ⟨_, _, is⟩
      · rw [quiet.after]
        exact behind.quiet four none_ quiet (takenStep_plain quiet.ordinary.2.1
          ((went.silentHost quiet.ordinary.2.2).taken quiet.ordinary.1))
      · cases is
        obtain ⟨-, -, -, rfl⟩ := went.silentHost rfl
        exact ⟨behind, fun _ _ _ _ _ inside => none_ _ _ _ _ _ (List.mem_filter.mp inside).1⟩
    | routed ev =>
      obtain ⟨_, ordinary, _, _, _, q', went, rfl⟩ := step
      have quiet := (between.quietEv (.inr (.inr ⟨_, _, _, rfl⟩))).resolve_right nofun
      rw [quiet.after]
      exact behind.quiet four none_ quiet (went.silentStep ordinary quiet.ordinary.2.2)
    | taken ev =>
      obtain ⟨_, ordinary, _, _, _, _, q', went, rfl⟩ := step
      have quiet := (between.quietEv (.inr (.inl ⟨_, _, _, _, rfl⟩))).resolve_right nofun
      rw [quiet.after]
      exact behind.quiet four none_ quiet ((went.plain quiet.ordinary.2.1).silentStep ordinary quiet.ordinary.2.2)
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; exact between.elim
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; exact between.elim
    | _ => exact between.elim

/-- **What happens between two packets** keeps the messages `frames` of IPv4 first. -/
theorem SixBehind.run (behind : SixBehind frames st.q.owed) (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6)
    (none_ : NoneOf4 st.q) {i i' : Ids4} {es : List IpNativeRoutedEv} (run : ReasonedRun c₀ st i es st' i')
    (between : ∀ e ∈ es, Between t e) : SixBehind frames st'.q.owed := by
  suffices SixBehind frames st'.q.owed ∧ NoneOf4 st'.q from this.1
  induction run with
  | nil => exact ⟨behind, none_⟩
  | snoc _ step _ ih =>
    obtain ⟨behind, none_⟩ := ih fun e inside => between e (List.mem_append_left _ inside)
    exact behind.step four none_ (between _ (List.mem_append_right _ List.mem_cons_self)) step.1
  | idle _ _ ih => exact ih between

end IpLayerTop
