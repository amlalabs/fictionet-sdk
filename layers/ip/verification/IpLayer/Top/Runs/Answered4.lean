import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Top.Runs.Answers4
import IpLayer.Top.Runs.Began4
import IpLayer.Top.Runs.FirstBlock4
import IpLayer.Top.Runs.Owed
import IpLayer.Top.Runs.TakenState

/-! Each IPv4 message that an event of a run makes answers a packet that came, or reports a datagram that the
transport handed back. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerTop

/-- A host without path MTU discovery cuts an answer only to its link's MTU. -/
theorem reply_limit4 {cfg : HostConfig} {paths : HostPaths} (floor : 34 ≤ cfg.mtu4) (fixed : cfg.discover4 = false)
    (d : Ipv4Datagram) : 34 ≤ min cfg.mtu4 (paths.sendLimit cfg (key4Datagram d)) := by
  simp only [HostPaths.sendLimit, key4Datagram, discovers, fixed]
  simpa using floor

/-- The answer to a message put together answers the fragment that brought its first 8 octets. -/
theorem answer4_answers_fragment {cfg : HostConfig} {now : Nat} {paths paths' : HostPaths} {full p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {owe : List StackBoundary.Frame} {f : StackBoundary.Frame}
    (answer : Answer4 cfg IpLayerHost.ipChoices now paths full link act owe paths') (clean : Clean4 full)
    (allowed : SourceRouteAllowed4 IpLayerHost.ipChoices full) (source : source4 full = source4 p)
    (number : v4Identification full = v4Identification p)
    (kind : FictionetSpec.Ip.v4Protocol full = FictionetSpec.Ip.v4Protocol p)
    (block : (payload4 full).take 8 = (payload4 p).take 8) (protocol : FictionetSpec.Ip.v4Protocol full = 1)
    (member : f ∈ owe) : Answers4 p f.bytes ∨ InformationReply4 p f.bytes := by
  have long : 8 ≤ (payload4 full).length := ((answer.accepted (List.ne_nil_of_mem member)).2.2 none).2.1
  have long' : 8 ≤ (payload4 p).length := by have := congrArg List.length block; simp at this; omega
  have octets : ∀ i < 8, byteAt full (v4HeaderLen full + i) = byteAt p (v4HeaderLen p + i) := by
    intro i small
    rw [payload4_byte List.prefix_rfl (by omega), payload4_byte List.prefix_rfl (by omega), byteAt, byteAt,
      ← List.getElem?_take_of_lt small, block, List.getElem?_take_of_lt small]
  rcases answer4_answers answer clean allowed rfl rfl protocol member with answers | ⟨⟨_, asked⟩, reply⟩
  rotate_left
  · exact .inr ⟨⟨kind ▸ protocol, (octets 0 (by omega)).symm.trans asked⟩, reply⟩
  refine .inl ⟨answers.1.trans source, fun first => ?_⟩
  have same := answers.2 first
  split at same <;> rename_i kind
  · rw [ite_eq_left kind, same]
    unfold be32 beNat
    apply List.foldl_ext
    intro acc i inside
    have small := List.mem_range.mp inside
    rw [Nat.add_assoc, Nat.add_assoc, octets (4 + i) (by omega)]
  · rwa [ite_eq_right kind, ← number]

/-- Each IPv4 message that the host event `e` of the log's event `made` makes answers a packet that came, or
reports the datagram handed back. -/
theorem takenStep_answers4 {wide cfg : HostConfig} {H : Whole.Hosts} {came : List Whole.Below} {q q' : Whole.State}
    {e : Whole.Ev} {f : StackBoundary.Frame} {made : IpNativeRoutedEv} {address : TakenAddress}
    (is_ : made.rule = some (e, address)) (step : TakenStep wide cfg IpLayerHost.ipChoices q e q')
    (block : FirstBlock4 q e) (floor : 34 ≤ wide.mtu4) (fixed : wide.discover4 = false) (began : Began4 came q)
    (member : f ∈ owedMadeBy e) (version : byteAt f.bytes 0 / 16 ≠ 6) :
    (∃ p, Came4 (came ++ (Whole.whole H IpLayerHost.ipChoices).below e) p ∧
        (Answers4 p f.bytes ∨ InformationReply4 p f.bytes)) ∨
      ∃ now p link why owe address,
        made.rule = some (.handBack4 now p link why owe, address) ∧ f ∈ owe ∧ Reports4 p f.bytes := by
  have limit := fun d => reply_limit4 (paths := q.paths) floor fixed d
  cases e
  case icmp4 =>
    obtain ⟨protocol, ⟨accepted, allowed⟩, _, _, _, answer, _⟩ := step
    exact .inl ⟨_, ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩,
      answer4_answers answer accepted.2.2.2 allowed rfl rfl protocol member⟩
  case handBack4 =>
    obtain ⟨rfl | ⟨full, out, x, cut, carries, error⟩, _⟩ := step
    · cases member
    · exact .inr ⟨_, _, _, _, _, _, is_, member,
        error4_reports_packet error (by split <;> intro _ h <;> cases h) cut (limit full) carries member⟩
  case completeReasmIcmp4 owe =>
    obtain ⟨r, n, z, body, code, held, v4, finished, _, _, _, rfl, _, protocol, accepted, _, _, _, answer, _⟩ := step
    obtain ⟨same, allowed⟩ := began.reassembled held v4 finished.2.2 n code body
    cases owe with
    | nil => cases member
    | cons =>
      obtain ⟨r', held', piece, inside, start, block⟩ := block
      obtain ⟨p, link, input, key, rfl⟩ := (began _ r' held' v4).2 piece inside
      obtain ⟨source, number, kind⟩ := same p key
      exact .inl ⟨p, ⟨link, List.mem_append_left _ input⟩,
        answer4_answers_fragment answer accepted.2.2.2 allowed source number kind block protocol member⟩
  case expireReasm4 =>
    obtain ⟨r, held, v4, _, _, ⟨rfl, _⟩ | ⟨_, z, full, out, x, zero, _, _, cut, carries, error⟩, _⟩ := step
    · cases member
    · obtain ⟨_, p, link, input, _, rfl, _⟩ := (began _ r held v4).1 z zero
      exact .inl ⟨p, ⟨link, List.mem_append_left _ input⟩, .inl <|
        (error4_reports_packet error (by intro _ h; cases h) cut (limit full) carries member).answers rfl rfl⟩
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

/-- Each IPv4 message that an event of a run makes answers a packet that came, or is the error about the datagram
that the transport handed back in this event: it goes to that packet's sender, an Echo Reply with the identifier and
the sequence number of the request, an error with the header it is about. A message put together has its first
octets from one packet by `block`, which the rules leave open. Of an Information Reply it says only that
its request came. Not said: a group call's own reports, which answer nothing. -/
theorem ipNativeRoutedRuns_answers4 {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    {e : IpNativeRoutedEv} {f : StackBoundary.Frame} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (step : IpNativeRoutedStep c₀ st e st') (block : e.FirstBlock4 st) (mtu : 34 ≤ c₀.mtu.val) (member : f ∈ owedMade e)
    (called : ∀ change, e ≠ .evolved (.setting (.group change))) (version : byteAt f.bytes 0 / 16 ≠ 6) :
    (∃ p, Came4 ((log ++ [e]).flatMap (ipNativeRoutedBelow c₀)) p ∧
        (Answers4 p f.bytes ∨ InformationReply4 p f.bytes)) ∨
      ∃ now p link why owe address,
        e.rule = some (.handBack4 now p link why owe, address) ∧ f ∈ owe ∧ Reports4 p f.bytes := by
  have began := ipNativeRoutedRuns_began4 runs
  rw [List.flatMap_append, List.flatMap_singleton]
  cases e with
  | orderedExpire4 now k owe =>
    obtain ⟨r, held, v4, _, _, ⟨rfl, _⟩ | ⟨z, zero, _, _, _, _, _, full, out, x, error, cut, carries, _⟩, _⟩ := step
    · cases member
    · obtain ⟨_, p, link, input, _, rfl, _⟩ := (began k r held v4).1 z zero
      exact .inl ⟨p, ⟨link, List.mem_append_left _ input⟩, .inl <|
        (error4_reports_packet error (by intro _ h; cases h) cut (reply_limit4 mtu rfl full) carries member).answers
          rfl rfl⟩
  | routedRedirect4 => cases member
  | evolved ev =>
    obtain ⟨step, timed, _⟩ := step
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, q', host, rfl⟩, -⟩ := step
      by_cases settings : ev.Reconfig
      · cases ev <;> first | exact False.elim settings | cases member
      · exact takenStep_answers4 rfl (takenStep_self.2 ((Whole.hostStep_iff settings).1 host)) (block _ _ rfl) mtu rfl
          began member version
    | routed ev =>
      obtain ⟨_, _, _, _, _, _, whole, rfl⟩ := step
      exact takenStep_answers4 rfl (takenStep_self.2 whole) (block _ _ rfl) mtu rfl began member version
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, _, taken, rfl⟩ := step
      exact takenStep_answers4 rfl taken (block _ _ rfl) mtu rfl began member version
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; cases member
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; cases member
    | configuredExpire4 => cases timed
    | setting ev =>
      cases ev with
      | group change => exact absurd rfl (called change)
      | _ => cases member
    | _ => cases member

end IpLayerTop
