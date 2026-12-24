import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Top.Runs.Answers4
import IpLayer.Top.Runs.Began4
import IpLayer.Top.Runs.Owed
import IpLayer.Top.Runs.TakenState

/-! Each IPv4 message that an event of a run makes answers a packet that the event is about. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerTop

/-- `p` is the IPv4 packet that a host event answers, `came` being the inputs so far: the one that came, a
datagram put together, with the sender and the Identification of the packet that brought its first fragment, or
that packet, when the datagram was never whole. -/
def Answered4 (came : List Whole.Below) (p : List UInt8) : Whole.Ev → Prop
  | .icmp4 _ p' .. | .handBack4 _ p' .. => p = p'
  | .completeReasmIcmp4 _ _ full .. => p = full ∧ ∃ p₀ link, .input (.ipv4 p₀ link) ∈ came ∧
      source4 full = source4 p₀ ∧ v4Identification full = v4Identification p₀
  | .expireReasm4 .. => ∃ link, .input (.ipv4 p link) ∈ came
  | _ => False

/-- An ICMP Information Request (RFC 792). -/
def InformationRequest4 (p : List UInt8) : Prop :=
  FictionetSpec.Ip.v4Protocol p = 1 ∧ byteAt p (v4HeaderLen p) = 15

/-- A host without path MTU discovery cuts an answer only to its link's MTU. -/
theorem reply_limit4 {cfg : HostConfig} {paths : HostPaths} (floor : 34 ≤ cfg.mtu4) (fixed : cfg.discover4 = false)
    (d : Ipv4Datagram) : 34 ≤ min cfg.mtu4 (paths.sendLimit cfg (key4Datagram d)) := by
  simp only [HostPaths.sendLimit, key4Datagram, discovers, fixed]
  simpa using floor

/-- Each IPv4 message that a host event makes answers the packet the event is about. -/
theorem takenStep_answers4 {wide cfg : HostConfig} {came : List Whole.Below} {q q' : Whole.State}
    {e : Whole.Ev} {f : StackBoundary.Frame} (step : TakenStep wide cfg IpLayerHost.ipChoices q e q')
    (floor : 34 ≤ wide.mtu4) (fixed : wide.discover4 = false) (began : Began4 came q) (member : f ∈ owedMadeBy e)
    (version : byteAt f.bytes 0 / 16 ≠ 6) : ∃ p, Answered4 came p e ∧ (¬ InformationRequest4 p → Answers4 p f.bytes) := by
  have limit := fun d => reply_limit4 (paths := q.paths) floor fixed d
  cases e
  case icmp4 =>
    obtain ⟨protocol, ⟨accepted, allowed⟩, _, _, _, answer, _⟩ := step
    exact ⟨_, rfl, fun other => answer4_answers answer accepted.2.2.2 allowed rfl rfl
      (fun h => other ⟨protocol, h⟩) member⟩
  case handBack4 =>
    obtain ⟨rfl | ⟨full, out, x, cut, carries, error⟩, _⟩ := step
    · cases member
    · exact ⟨_, rfl, fun _ => error4_answers error (by split <;> intro _ h <;> cases h) cut (limit full) carries member⟩
  case completeReasmIcmp4 =>
    obtain ⟨r, n, z, body, code, held, v4, finished, _, _, _, rfl, _, protocol, accepted, _, _, _, answer, _⟩ := step
    obtain ⟨first, allowed⟩ := began.reassembled held v4 finished.2.2 n code body
    exact ⟨_, ⟨rfl, first⟩, fun other => answer4_answers answer accepted.2.2.2 allowed rfl rfl
      (fun h => other ⟨protocol, h⟩) member⟩
  case expireReasm4 =>
    obtain ⟨r, held, v4, _, _, ⟨rfl, _⟩ | ⟨_, z, full, out, x, zero, _, _, cut, carries, error⟩, _⟩ := step
    · cases member
    · obtain ⟨_, p, link, input, _, rfl, _⟩ := began _ r z held v4 zero
      exact ⟨p, ⟨link, input⟩, fun _ =>
        error4_answers error (by intro _ h; cases h) cut (limit full) carries member⟩
  case icmp6 =>
    obtain ⟨_, _, _, _, accepted, answer, _⟩ := step
    exact absurd (answer6_held (c := q.cfg6 wide) accepted.1 accepted.2.1 rfl answer f member).version version
  case completeReasmIcmp6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, accepted, answer, _⟩ := step
    exact absurd (answer6_held (c := q.cfg6 wide) accepted.1 accepted.2.1 rfl answer f member).version version
  case reject6 =>
    obtain ⟨⟨_, _, sent, shape⟩ | silent, _⟩ := step
    · exact absurd (report6_version shape sent.2 f member) version
    · rw [silent.1] at member; cases member
  case handBack6 =>
    obtain ⟨⟨_, _, _, _, _, _, _, sent, shape⟩ | silent, _⟩ := step
    · exact absurd (report6_version shape sent f member) version
    · rw [silent.1] at member; cases member
  case completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, sent, shape⟩ | silent, _⟩ := step
    · exact absurd (report6_version shape sent.2 f member) version
    · rw [silent.1] at member; cases member
  case expireReasm6 =>
    obtain ⟨_, _, _, _, _, answer, _⟩ := step
    obtain rfl := Option.mem_toList.mp member
    obtain ⟨_, report, out, x, _, _, sent, rfl, same⟩ := answer
    exact absurd (report6_version (owe := some f) same sent f member) version
  all_goals cases member

/-- The host event of a native one. -/
def hostEvent : IpNativeRoutedEv → Option Whole.Ev
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.taken ev ..) => some ev
  | .orderedExpire4 now k owe => some (.expireReasm4 now k owe)
  | _ => none

/-- Each IPv4 message that an event of a run makes answers a packet, which `Answered4` names: it goes to that
packet's sender, an Echo Reply with the identifier and the sequence number of the request, an error with the
header it is about. A group call's own reports answer nothing, and are left out. -/
theorem ipNativeRoutedRuns_answers4 {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    {e : IpNativeRoutedEv} {f : StackBoundary.Frame} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (step : IpNativeRoutedStep c₀ st e st') (mtu : 34 ≤ c₀.mtu.val) (member : f ∈ owedMade e)
    (called : ∀ change, e ≠ .evolved (.setting (.group change))) (version : byteAt f.bytes 0 / 16 ≠ 6) :
    ∃ ev p, hostEvent e = some ev ∧ Answered4 (log.flatMap (ipNativeRoutedBelow c₀)) p ev ∧
      (¬ InformationRequest4 p → Answers4 p f.bytes) := by
  have began := ipNativeRoutedRuns_began4 runs
  cases e with
  | orderedExpire4 now k owe =>
    obtain ⟨r, held, v4, _, _, ⟨rfl, _⟩ | ⟨z, zero, _, _, _, _, _, full, out, x, error, cut, carries, _⟩, _⟩ := step
    · cases member
    · obtain ⟨_, p, link, input, _, rfl, _⟩ := began k r z held v4 zero
      exact ⟨_, p, rfl, ⟨link, input⟩, fun _ =>
        error4_answers error (by intro _ h; cases h) cut (reply_limit4 mtu rfl full) carries member⟩
  | routedRedirect4 => cases member
  | evolved ev =>
    obtain ⟨step, timed, _⟩ := step
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, q', host, rfl⟩, -⟩ := step
      by_cases settings : ev.Reconfig
      · cases ev <;> first | exact False.elim settings | cases member
      · obtain ⟨p, answered, answers⟩ := takenStep_answers4 (takenStep_self.2 ((Whole.hostStep_iff settings).1 host))
          mtu rfl began member version
        exact ⟨ev, p, rfl, answered, answers⟩
    | routed ev =>
      obtain ⟨_, _, _, _, _, _, whole, rfl⟩ := step
      obtain ⟨p, answered, answers⟩ := takenStep_answers4 (takenStep_self.2 whole) mtu rfl began member version
      exact ⟨ev, p, rfl, answered, answers⟩
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, _, taken, rfl⟩ := step
      obtain ⟨p, answered, answers⟩ := takenStep_answers4 taken mtu rfl began member version
      exact ⟨ev, p, rfl, answered, answers⟩
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; cases member
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; cases member
    | configuredExpire4 => cases timed
    | setting ev =>
      cases ev with
      | group change => exact absurd rfl (called change)
      | _ => cases member
    | _ => cases member

end IpLayerTop
