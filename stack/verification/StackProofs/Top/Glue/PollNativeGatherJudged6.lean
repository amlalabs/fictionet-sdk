import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollNativeCompleted6
import StackProofs.Top.Glue.PollNativeDroppedReasm6
import StackProofs.Top.Glue.PollNativeIcmpMessage6
import StackProofs.Top.Glue.PollNativeHandedUp6
import StackProofs.Top.Glue.PollNativeKeptFragment6
import StackProofs.Top.Glue.PollNativeSilentJudged6

/-! # Each event of gathering an IPv6 fragment is accounted for

What `v6.gather` has checked before an event (`GatherReason6`) is what `ControlRun` asks of it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {st st' : IpEvolvedState}

/-- A fragment dropped for its own sake is one the host may be silent about, on a link where IPv6 runs or
when a packet of 1500 octets has no room for it. -/
theorem GatherReason6.silent {q : Whole.State} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {p : List UInt8} {mc : Bool} {address : Option U128} {ev : Whole.Ev} (mtu : c.mtu = c₀.mtu)
    (covered : Covered6 c₀ ev p) (quiet : silent6 ev = true)
    (reason : GatherReason6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 q (.recv6 p mc .none)) :
    Silent6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) q q.aged p := by
  obtain ⟨⟨position, field, walk, queueable, why⟩, wide, narrow⟩ := reason
  refine .inr (.inr ⟨position, field, walk, queueable, ?_⟩)
  rcases why with empty | far | long
  · exact .inl empty
  · exact .inr (.inl far)
  · by_cases runs : 1280 ≤ c.mtu.val
    · have room := wide runs
      exact .inr (.inr (.inl ⟨long, by unfold room6 at room; omega⟩))
    · have small : c.mtu.val < 1280 := Nat.lt_of_not_le runs
      rcases (covered.silent quiet).room (mtu ▸ small) (narrow small) position field
        ((walked_hostOf c₀ c e4 e6 g4 g6 { v6 := address } p).symm.trans walk) with empty | far | past
      · exact .inl empty
      · exact .inr (.inl far)
      · exact .inr (.inr (.inl ⟨long, past⟩))

/-- **Each event of gathering an IPv6 fragment has what is asked of it.** -/
theorem GatherReason6.judged {ev : Whole.Ev} {t : U64} {address sg6 : Option U128}
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 ev t address sg6) st')
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (reason : GatherReason6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) st.routes4 st.routes6 st.q ev)
    (clean : IpNativeStaticRoutes6Clean st.routes6 st.q.paths) :
    JudgedStep c₀ st (arrivalEv6 ev t address sg6) st' := by
  refine ⟨step, fun known past => ?_⟩
  have event := (arrivalEv6_reading ev t address sg6).1
  have why : GatherReasonAt6 c₀ st (arrivalEv6 ev t address sg6) := fun _ same => by
    cases event.symm.trans same
    rw [(arrivalEv6_reading ev t address sg6).2, host]; exact reason
  cases ev with
  | recv6 p mc out =>
    cases out with
    | none =>
      have mtu : c.mtu = c₀.mtu := (UScalar.eq_of_val_eq (congrArg HostConfig.mtu4 host)).symm
      exact (judgedStep_silent host (fun covered => reason.silent mtu covered rfl) step).2 known past
    | _ => exact reason.elim
  | dropFull6 => exact dropFull6_accounted past step reason
  | frag6 => exact frag6_accounted past step why
  | dropReasm6 => exact dropReasm6_accounted past step why
  | completeReasmReject6 => exact completeReasmReject6_accounted past step why clean
  | completeReasmIcmp6 _ _ full =>
    by_cases echo : EchoRequest6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) full
    · exact completeReasmIcmp6_echo_accounted past step why echo clean
    · exact (completeReasmIcmp6_not_echo_accounted past step echo).2
  | completeReasm6 k full group out =>
    have covered := known _ full event rfl
    cases out with
    | none =>
      refine completeReasm6_silent_accounted past ?_ step
      rw [host]
      by_cases within : ipv6OptionLimitAt Ipv6Walk.C 8 full = none
      swap
      · exact .inr (.inr (.inr (.inl (overPadded6_of_native_limit within))))
      rcases reason with dropped | ⟨_, _, ipsec⟩ | ⟨_, ipsec⟩ | ⟨_, _, again⟩
      · exact dropped
      · exact absurd ipsec ((covered.silent rfl).read within _ _)
      · exact absurd ipsec ((covered.silent rfl).whole within _)
      · exact absurd ((walked_hostOf c₀ c e4 e6 g4 g6 _ full).symm.trans again) (covered.whole _ _ rfl _ _)
    | transport => exact completeReasm6_handed_up_accounted past step
    | error =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, up, _⟩ := arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig])
      exact up.elim
  | _ => exact reason.elim

/-- An ICMPv6 message whose action is to go to an upper layer is no Echo Request. -/
theorem not_echo_of_toUpperLayer {cfg : HostConfig} {ch : Choices} {now : Nat} {paths paths' : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)}
    {frags frags' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {position pr : Nat} {x : Icmp6Message} {owe : List StackBoundary.Frame} {had : Bool} {slots : Nat}
    (answer : Answer6 cfg ch now paths sent6 frags p position (.toUpperLayer pr x) owe frags' paths' had slots)
    {wide : HostConfig} (walk : walked wide p = .upper 58 position) : ¬ EchoRequest6 wide p := by
  rintro ⟨at_, walk', _, right, c, id, sq, data, meaning⟩
  obtain ⟨-, rfl⟩ := Walk.upper.inj (walk.symm.trans walk')
  obtain ⟨x', _, meaning', _, allowed, _⟩ := answer.1 right
  obtain rfl := Option.some.inj (meaning'.symm.trans meaning)
  simp only [Icmp6AllowedAction, Icmp6MessageAction] at allowed
  replace allowed := allowed.2
  split at allowed
  · cases allowed
  · rcases allowed with ⟨_, act, _⟩ | ⟨act, _⟩ <;> cases act

/-- **A reassembly that goes up to the transport is accounted for.** -/
theorem completed6_judged {ev : Whole.Ev} {k : Key} {full : List UInt8} {group : Bool} {t : U64}
    {address : Option U128}
    (kind : (∃ pr record, ev = .completeReasm6 k full group (.transport pr record)) ∨
      ∃ now out pr x, ev = .completeReasmIcmp6 now k full group out (.toUpperLayer pr x) [])
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 ev t address none) st') :
    JudgedStep c₀ st (arrivalEv6 ev t address none) st' := by
  refine ⟨step, fun _ past => ?_⟩
  rcases kind with ⟨pr, record, rfl⟩ | ⟨now, out, pr, x, rfl⟩
  · exact completeReasm6_handed_up_accounted past step
  · obtain ⟨_, _, _, read, answer, _⟩ := completedIcmp6_read (arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig]))
    refine (completeReasmIcmp6_not_echo_accounted past step (not_echo_of_toUpperLayer answer ?_)).2
    rw [← read.2.2]
    rw [walked, walkFrom_same (cfg := hostConfigTaking (st.hostConfig c₀) { v6 := address })
      (other := hostConfigWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) none none) rfl rfl]

#print axioms GatherReason6.silent
#print axioms not_echo_of_toUpperLayer
#print axioms completed6_judged
#print axioms GatherReason6.judged

end StackGlue.Poll
