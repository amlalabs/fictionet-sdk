import IpLayer.Lemmas.Send.PlainSize4
import IpLayer.Top.Runs.LinkRefused
import IpLayer.Top.Runs.Routed
import IpLayer.Top.Runs.Setting
import IpLayer.Top.Runs.TakenStep

/-! # What IP refuses for its size over IPv4 is long

"Every internet module must be able to forward a datagram of 68 octets without further fragmentation" (RFC 791 3.2), so
no estimate of a path is ever lower (`ipNativeRoutedRuns_atLeast68`; RFC 1191 3). A SEND without options that IP itself
refuses as too large has then more than 48 octets, and one that the link refused was asked of it with 20 octets more
(`IpNativeRoutedStep.too_large4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines

set_option autoImplicit false

namespace IpLayerTop

/-- No estimate that `cache` holds of an IPv4 path is below 68 octets. -/
def AtLeast68 (cache : Whole.Pmtu4Cache) : Prop :=
  ∀ i tag mtu, cache.entry i = some (tag, mtu) → 68 ≤ mtu

section

variable {cache : Whole.Pmtu4Cache} {link : Nat} {destination : BitVec 32}

theorem AtLeast68.limit (held : AtLeast68 cache) (least : 68 ≤ link) : 68 ≤ cache.limit link destination := by
  unfold Whole.Pmtu4Cache.limit
  split
  · exact least
  · split
    · rename_i tag mtu found
      have := held _ tag mtu found
      split <;> omega
    · exact least

private theorem AtLeast68.lower (held : AtLeast68 cache) (least : 68 ≤ link) {mtu : Nat} (named : 68 ≤ mtu) :
    AtLeast68 (cache.lower link destination mtu) := by
  have current := held.limit (destination := destination) least
  unfold Whole.Pmtu4Cache.lower
  dsimp only
  split
  · intro i tag mtu' found
    dsimp only at found
    split at found
    · cases found
      unfold Whole.Pmtu4Cache.candidate
      split <;> omega
    · exact held i tag mtu' found
  · exact held

private theorem AtLeast68.learnAt (held : AtLeast68 cache) (least : 68 ≤ link) {reported total header now : Nat} :
    AtLeast68 (cache.learnAt link destination reported total header now) := by
  change AtLeast68 (cache.learn link destination reported total header)
  unfold Whole.Pmtu4Cache.learn
  dsimp only
  split
  · exact held
  split
  · refine held.lower least ?_
    cases found : List.find? _ [32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296] with
    | none => exact le_rfl
    | some plateau =>
      have among := List.mem_of_find?_eq_some found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      simp only [Option.getD_some]
      omega
  split
  · exact held.lower least (Nat.le_max_left ..)
  · exact held

end

private theorem wholeStep_atLeast68 {cfg : HostConfig} {q q' : Whole.State} {e : Whole.Ev} (least : 68 ≤ cfg.mtu4)
    (step : Whole.Step cfg IpLayerHost.ipChoices q e q') (held : AtLeast68 q.pmtu4) : AtLeast68 q'.pmtu4 := by
  cases e with
  | pathTooBig =>
    obtain ⟨_, _, reported, rfl⟩ := step
    unfold Whole.PathReported at reported
    split at reported
    · exact reported.1 ▸ held
    · rw [reported.2]
      split
      · exact held.learnAt least
      · exact held
  | age =>
    obtain ⟨-, -, rfl⟩ := step
    intro i tag mtu found
    dsimp only [Whole.Pmtu4Cache.keep] at found
    split at found
    · exact held i tag mtu found
    · cases found
  | releaseHeld => obtain ⟨-, _, _, _, _, _, -, -, -, same, rfl⟩ := step; exact same ▸ held
  | _ =>
    have same : q'.pmtu4 = q.pmtu4 := by
      simp only [Whole.Step, Whole.State.owe] at step
      repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step | (rcases step with step | step))
      all_goals first | rfl | (rename_i branch; rw [branch.2])
    exact same ▸ held

theorem ipNativeRoutedStep_atLeast68 {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (least : 68 ≤ c₀.mtu.val) (step : IpNativeRoutedStep c₀ st e st') (held : AtLeast68 st.q.pmtu4) :
    AtLeast68 st'.q.pmtu4 := by
  cases e with
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact held
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact held
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact held
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, q', host, rfl⟩, -⟩ := step
      by_cases settings : ev.Reconfig
      · have frame := Whole.HostStepAnyIds4.reconfig_frame host.1 settings
        exact frame.2.2.2.2.2.2.2.2.2.2.2.1 ▸ held
      · obtain ⟨⟨_, one, rfl⟩, -⟩ := host
        exact (wholeStep_atLeast68 (q := { st.q with sent4 := [] }) least ((Whole.hostStep_iff settings).1 one) held :)
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨⟨_, one, rfl⟩, -⟩, rfl⟩ := step
      exact (wholeStep_atLeast68 (q := { st.q with sent4 := [] }) least one held :)
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, _, ⟨⟨_, one, rfl⟩, -⟩, rfl⟩ := step
      cases error : sendsError6 ev with
      | false => exact (wholeStep_atLeast68 (q := { st.q with sent4 := [] }) least (takenStep_plain error one) held :)
      | true =>
        cases ev with
        | reject6 _ _ _ _ owe | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := one; cases owe <;> exact held
        | completeReasmReject6 => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := one; exact held
        | _ => cases error
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨⟨_, one, rfl⟩, -⟩, rfl⟩, rfl⟩ := step
      exact (wholeStep_atLeast68 (q := { st.q with sent4 := [], paths := _ }) least one held :)
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      exact (wholeStep_atLeast68 (q := { st.q with paths := _ }) least one held :)
    | commit => obtain ⟨_, rfl⟩ := step; exact held
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨_, rfl⟩ := step; exact held
      | group => obtain ⟨_, _, _, rfl⟩ := step; exact held
      | timeout => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.mp step; split <;> exact held
    | configuredOut => obtain ⟨_, _, _, _, _, rfl⟩ := step; exact held
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact held
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact held
    | configuredReconfig6 =>
      obtain ⟨_, _, _, _, cases⟩ := step
      rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact held

/-- **In every run** no estimate of an IPv4 path is below 68 octets. -/
theorem ipNativeRoutedRuns_atLeast68 {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {st : IpEvolvedState} (least : 68 ≤ c₀.mtu.val)
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) : AtLeast68 st.q.pmtu4 := by
  induction runs with
  | nil start => rw [start.2.2.2.2.1.fields.pmtu4_empty]; exact fun _ _ _ found => nomatch found
  | snoc _ step ih => exact ipNativeRoutedStep_atLeast68 least step ih

/-! ## The refusal -/

/-- A SEND over IPv4 without options that is too large for its path has more than 48 octets. -/
private theorem refused_long {cfg : HostConfig} {paths : HostPaths} {cache : Whole.Pmtu4Cache} {now clock : Nat} {req : Send}
    (least : 68 ≤ cfg.mtu4) (searches : cfg.discover4 = false) (held : AtLeast68 cache) (plain : req.options = [])
    (refused : Whole.SendAtCachedLimit4 cfg paths cache now clock req .refused paths)
    (told : SendResultUp4 cfg paths clock req .refused (.refused .tooLarge)) : 48 < req.payload.length := by
  obtain ⟨d, built⟩ | ⟨big, -⟩ := (told.resolve_left (nomatch ·.1)).resolve_left (nomatch ·.1) |>.2.1
  · obtain ⟨hop, first⟩ := (told.resolve_left (nomatch ·.1)).resolve_left (nomatch ·.1) |>.2.2
    by_contra short
    refine refused.2 ⟨hop, d, { paths with routes := [⟨sendKey req, hop⟩] }, ⟨built, first,
      ⟨rfl, rfl, rfl, fun _ here => .inr (List.mem_singleton.mp here), fun _ => by simp [HostPaths.route]⟩,
      fun on => absurd on (by simp [searches])⟩, ?_⟩
    have limit : 68 ≤ Whole.sendLimit4 cfg paths cache req := by
      have four : (sendKey req).ipv6 = false := built.1
      unfold Whole.sendLimit4
      simp only [searches, Bool.false_eq_true, ite_false]
      exact held.limit (by simpa [HostPaths.sendLimit, discovers, four, searches] using least)
    rw [IpLayerSend.built4_size built plain]
    omega
  · omega

/-- What a SEND over IPv4 without options, refused as too large, says of its size: it is above, with more than 48
octets, or the link refused it with its header. -/
def TooLarge4 (above : List Whole.FromTransport) (down : List Whole.Down) (below : List Whole.Below) : Prop :=
  (∃ req, above = [.send req] ∧ (req.ipv6 = false → req.options = [] → 48 < req.payload.length)) ∨
  (∃ req, above = [.request req] ∧ (req.ipv6 = false → req.options = [] → 48 < req.length)) ∨
  ∃ req hop bytes tos, above = [.request req] ∧ down = [.request hop bytes tos] ∧ below = [.unsent .tooLarge] ∧
    (req.ipv6 = false → req.options = [] → bytes = 20 + req.length)

private theorem wholeStep_too_large4 {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {e : Whole.Ev}
    {H : Whole.Hosts} (least : 68 ≤ cfg.mtu4) (searches : cfg.discover4 = false) (held : AtLeast68 q.pmtu4)
    (step : Whole.Step cfg ch q e q') (up : .refused .tooLarge ∈ (Whole.whole H ch).up e) :
    TooLarge4 ((Whole.whole H ch).above e) ((Whole.whole H ch).down e) ((Whole.whole H ch).below e) := by
  have some_ := of_refused up
  cases e <;> try exact some_.elim
  case send4 req r _ u =>
    cases u with
    | sent => cases up
    | refused why =>
      obtain rfl : StackBoundary.SendRefusal.tooLarge = why := by simpa [Whole.whole, Rfc.ofSteps] using up
      obtain ⟨other, _, sends, -, told, -⟩ := step
      cases r with
      | localError => exact absurd rfl other
      | sent => cases told
      | refused =>
        obtain rfl := sends.1
        exact .inl ⟨req, rfl, fun _ plain => refused_long least searches held plain sends told⟩
  case send4Refused req why =>
    obtain rfl : StackBoundary.SendRefusal.tooLarge = why := by simpa [Whole.whole, Rfc.ofSteps] using up
    obtain ⟨sends, told⟩ := step.1 (List.replicate req.length 0) List.length_replicate
    exact .inr (.inl ⟨req, rfl, fun _ plain =>
      (refused_long least searches held plain sends told).trans_eq List.length_replicate⟩)
  case send4Unsent req why _ _ _ =>
    obtain rfl : StackBoundary.SendRefusal.tooLarge = why := by simpa [Whole.whole, Rfc.ofSteps] using up
    obtain ⟨-, -, -, d, built, size, -⟩ := step.1 (List.replicate req.length 0) List.length_replicate
    exact .inr (.inr ⟨req, _, _, _, rfl, rfl, rfl, fun _ plain =>
      size.trans ((IpLayerSend.built4_size built plain).trans (congrArg (20 + ·) List.length_replicate))⟩)
  case send6 req _ _ =>
    exact .inl ⟨req, rfl, fun four => absurd (step.1.symm.trans four) nofun⟩
  case send6Refused req _ =>
    have six := (step.1 (List.replicate req.length 0) List.length_replicate).1
    exact .inr (.inl ⟨req, rfl, fun four => absurd (six.symm.trans four) nofun⟩)
  case send6Unsent req _ _ _ _ =>
    have six := (step.1 (List.replicate req.length 0) List.length_replicate).1
    exact .inr (.inl ⟨req, rfl, fun four => absurd (six.symm.trans four) nofun⟩)

/-- **A SEND that IP refused as too large**, in a step from estimates of at least 68 octets. -/
theorem IpNativeRoutedStep.too_large4 {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (least : 68 ≤ c₀.mtu.val) (held : AtLeast68 st.q.pmtu4) (step : IpNativeRoutedStep c₀ st e st')
    (up : .refused .tooLarge ∈ ipNativeRoutedUp c₀ e) :
    TooLarge4 (ipNativeRoutedAbove c₀ e) (ipNativeRoutedDown c₀ e) (ipNativeRoutedBelow c₀ e) := by
  cases e with
  | evolved e =>
    obtain ⟨step, -⟩ := step
    cases e with
    | normal e =>
      obtain ⟨⟨-, _, ⟨⟨_, step, -⟩, -⟩, -⟩, -⟩ := step
      have some_ := of_refused up
      cases e <;> first | exact some_.elim | exact wholeStep_too_large4 (q := { st.q with sent4 := [] }) least rfl held step up
    | routed e =>
      obtain ⟨-, -, -, -, -, _, ⟨⟨_, step, -⟩, -⟩, -⟩ := step
      exact wholeStep_too_large4 (q := { st.q with sent4 := [] }) least rfl held step up
    | taken e =>
      obtain ⟨-, -, -, -, -, -, _, ⟨⟨_, step, -⟩, -⟩, -⟩ := step
      have some_ := of_refused up
      cases e <;> first | exact some_.elim | exact wholeStep_too_large4 (q := { st.q with sent4 := [] }) least rfl held step up
    | routedWrap4 e =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
      cases up
    | routedWrap6 e =>
      obtain ⟨_, _, _, _, rfl, -⟩ := step
      cases up
    | setting e => cases e with
      | timeout ms ok => cases ok <;> simp [ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Rfc.ofSteps] at up
      | _ => cases up
    | _ => cases up
  | _ => cases up

#print axioms ipNativeRoutedRuns_atLeast68
#print axioms IpNativeRoutedStep.too_large4

end IpLayerTop
