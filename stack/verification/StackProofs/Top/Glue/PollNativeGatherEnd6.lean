import StackProofs.Top.Glue.PollNativeEchoAnswer6
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollNativeGatherReason6
import StackProofs.Top.Glue.PollNativeRoutedRedirectInv

/-! # The end of an IPv6 reassembly has its reason

What the native end leaves to say gives the reason of its event: why it is dropped, where the message for an
error goes, and what became of the answer to an Echo Request. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}

/-- An ICMPv6 message leaves the paths of the host as they were: the transport checks a Packet Too Big. -/
theorem answer6_keeps_paths {cfg : HostConfig} {now : Nat} {paths paths' : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)}
    {frags frags' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame} {had : Bool} {slots : Nat}
    (answer : Answer6 cfg ipChoices now paths sent6 frags p position act owe frags' paths' had slots) :
    paths' = paths := by
  by_cases wrong : ∃ e, Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p position (limit6 p - position)) e
  · exact (answer.2 wrong).2.2.2
  obtain ⟨x, refused, _, _, _, rest⟩ := answer.1 (not_exists.mp wrong)
  cases act with
  | reply out => exact rest.2
  | toUpperLayer pr y => cases y <;> simpa [ipChoices, RfcFormIpReading.ipHostChoices] using rest.2.2
  | discard => simpa [ipChoices, RfcFormIpReading.ipHostChoices] using rest.2.2
  | _ => exact rest.2.2

/-- A fragment dropped for its own sake has the reason of its event. -/
theorem IpNativeEvolvedInv.drop6_reason {s : StackDriven.IpState R MB} {q : Whole.State} {address : Option U128}
    {p : List UInt8} {mc : Bool} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (fits : ({ v6 := address } : TakenAddress).Fits6 e6)
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) p) (long : 40 ≤ p.length)
    (why : DroppedFragment6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) q p) :
    GatherReason6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 q (.recv6 p mc .none) := by
  refine ⟨why, fun wide => ?_, fun narrow => ?_⟩
  · rw [IpLayerAcceptance.Runs.room6, inv.reassemblyData4, Option.getD_some]
    exact inv.dataRoom.2 wide
  · cases address with
    | none =>
      rw [hostConfigTaking_none] at accepted
      exact addressed6_multicast_of_lt_1280 inv.cfgOk narrow long accepted
    | some _ => exact absurd (inv.cfgOk.e6_nil_of_lt_1280 narrow) (fits.router rfl)

/-- What the native end of a reassembly leaves to say is the reason of its event. -/
theorem EndSaid6.reason {s : StackDriven.IpState R MB} {q q' : Whole.State} {t : Nat} {address sg6 : Option U128}
    {ev : Whole.Ev} (ends : ReasmEnd6 ev) (fits : ({ v6 := address } : TakenAddress).Fits6 e6)
    (said : EndSaid6 c e4 e6 r6 g4 g6 none t (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) q sg6 ev)
    (step : TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) none sg6)
      (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q ev q')
    (timed : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∨
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q') :
    GatherReason6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 q ev := by
  cases ev <;> try exact ends.elim
  case completeReasm6 out => cases out <;> exact said
  case dropReasm6 => exact said
  case completeReasmReject6 now k full group e owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    obtain rfl : now = t := by
      rcases timed with none_ | same
      · cases none_
      · exact Option.some.inj same
    have paths : ConfiguredPaths c (redirOf s.host) q.paths := by
      have kept := inv.paths
      cases owe <;> exact kept
    exact ⟨said.1, fun clean f some_ => ⟨(said.2 f some_).version, (said.2 f some_).firstHop paths clean address⟩⟩
  case completeReasmIcmp6 now k full group out act owe =>
    intro echo clean
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, position, _, _, read, answer, after⟩ := takenStep_plain rfl step
    have accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) full 58 position :=
      ⟨read.1, read.2.1, by
        rw [← read.2.2, walkFrom_same (cfg := hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address })
          (other := hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) none sg6) rfl rfl]⟩
    have same := answer6_keeps_paths answer
    rw [same] at after
    rw [after] at inv
    refine echo6_answer (q := q) (sg6 := sg6) inv.paths clean fits accepted answer rfl echo
      (fun none_ => by subst none_; exact said _ accepted) (fun reply made => ?_) fun some_ => ?_
    · subst made
      obtain ⟨aged, reply⟩ := said _ accepted
      rw [aged]; exact reply
    · have counted := inv.owed.frames_len
      have most := inv.owed.len_le
      have ring := inv.ringFrozen
      have more := List.length_pos_iff.mpr some_
      simp only [List.length_append] at counted
      dsimp only at ring
      omega

#print axioms answer6_keeps_paths
#print axioms EndSaid6.reason

end StackGlue.Poll
