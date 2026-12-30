import IpLayer.Top.Form.UnreachableAbout
import IpLayer.Top.Runs.NotTcp

/-! # The host owes a Destination Unreachable only about a packet that was handed back

When a layer above hands a packet back, the host tells its sender (`HandBack4`, `HandBack6`). It makes no other Destination
Unreachable, so the one it owes names the protocol of such a packet (`ipNativeRoutedRuns_unreachable`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost IpLayerMulticast IpLayerOwedSource IpLayerWireFacts

set_option autoImplicit false

namespace IpLayerTop

/-- A packet was handed back whose header names the protocol `n` and no other. -/
def HandedBackOf (n : Nat) (told : List Whole.FromTransport) : Prop :=
  ∃ p link why, .handBack p link why ∈ told ∧ ∀ protocol, NamesProtocol protocol p → protocol = n

/-- When the message `b` is a Destination Unreachable, the packet it is about was handed back. -/
def UnreachableTold (told : List Whole.FromTransport) (b : List UInt8) : Prop := ∀ n, UnreachableAbout n b → HandedBackOf n told

theorem UnreachableTold.mono {told more : List Whole.FromTransport} {b : List UInt8} (h : UnreachableTold told b)
    (sub : told ⊆ more) :
    UnreachableTold more b := fun n about =>
  let ⟨p, link, why, there, names⟩ := h n about
  ⟨p, link, why, sub there, names⟩

variable {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {f : StackBoundary.Frame} {n limit : Nat}
  {out full : Ipv4Datagram} {owe : List StackBoundary.Frame} {c₀ : Config}

/-- What tells the sender that a datagram stayed incomplete is no Destination Unreachable. -/
private theorem no_timeout4 {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {cap : Nat} {orig : List UInt8} {x : Icmp4Message}
    (told : Unreachable4 n f.bytes) (error : Icmp4ErrorResponse ctx a .reassemblyTimeout full x)
    (cut : out = full ∨ QuoteCut cap orig full out) (carries : Carries4Reply limit out owe) (member : f ∈ owe) : False := by
  obtain ⟨_, _, _, rfl⟩ := (told.quotes error cut carries member).1
  obtain ⟨-, -, _, is⟩ := error.fields.error_for
  cases is

private theorem no_answer4 {ch : Choices} {now : Nat} {paths paths' : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast}
    {act : Icmp4Action} {cache : Pmtu4Cache} {longest : Nat} (told : Unreachable4 n f.bytes)
    (answer : Answer4 cfg ch now paths cache longest p link act owe paths') (member : f ∈ owe) : False := by
  obtain ⟨_, _, _, carries, whole, -, means, other⟩ := answer4_reply answer member
  obtain ⟨_, _, is⟩ := told.message carries whole member means
  exact other _ _ _ is

/-- A datagram that is handed back is an IPv4 one with the protocol the error names. -/
private theorem handBack4_told {paths : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    (told : Unreachable4 n f.bytes) (back : HandBack4 cfg paths p link why owe) (member : f ∈ owe) :
    ∀ protocol, NamesProtocol protocol p → protocol = n := by
  obtain rfl | ⟨_, _, _, cut, carries, error⟩ := back
  · cases member
  have names := (told.quotes error cut carries member).2
  obtain ⟨long, version, -⟩ : V4HeaderTrusted (datagram4 p) := error.1.resolve_right fun bad => by cases why <;> cases bad.1
  have some_ : 20 ≤ v4TotalLength p := long.trans (List.length_take_le ..)
  rw [v4Version, datagram4, byteAt_take _ _ _ (by omega)] at version
  rw [v4Protocol, datagram4, byteAt_take _ _ _ (by omega)] at names
  rintro protocol (⟨-, same⟩ | ⟨_, _, -, six, -⟩)
  · exact same.symm.trans names
  · exact absurd (version.symm.trans six.2.1) (by decide)

/-- An ICMPv6 error that a layer above did not ask for is no Destination Unreachable. -/
private theorem no_report6 {c : Ipv6Config} {addresses : Ipv6NodeAddresses} {a : Ipv6Arrival} {cause : Icmp6Cause} {required : Prop}
    {burst perSecond now : Nat} {past : List Nat} {report : Option (Bytes × Icmp6Message)} {owe : Option StackBoundary.Frame}
    (told : Unreachable6 n f.bytes)
    (shape : match report, owe with
      | none, none => True
      | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
      | _, _ => False)
    (sent : Icmp6ReportFor c addresses a cause required burst perSecond now past report) (member : f ∈ owe.toList)
    (other : (∃ e, cause = .headerError e) ∨ cause = .reassemblyTimeout) : False := by
  obtain rfl := Option.mem_toList.mp member
  obtain _ | ⟨_, _⟩ := report
  · exact shape
  obtain ⟨rfl, -⟩ := shape
  obtain ⟨_, _, about⟩ := (told.quotes sent).1
  rcases other with ⟨e, rfl⟩ | rfl
  · obtain ⟨-, is⟩ := about
    split at is
    · obtain ⟨_, is⟩ := is; cases is
    · exact is
  · obtain ⟨-, _, is⟩ := about; cases is

/-- What a step makes tells of a packet as undelivered only when the step hands it back. -/
private theorem takenStep_unreachable (step : TakenStep wide cfg ipChoices q ev q') (member : f ∈ owedMadeBy ev) :
    UnreachableTold (ipEvolvedAbove c₀ (.normal ev)) f.bytes := by
  rintro n (told | told)
  · by_cases six : touchesHops4 ev = false
    · exact absurd (takenStep_makes6 six step member).version (by rw [told.header]; decide)
    cases ev with
    | icmp4 => obtain ⟨-, -, -, _, _, answer, -⟩ := step; exact (no_answer4 told answer member).elim
    | completeReasmIcmp4 =>
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, -⟩ := step
      exact (no_answer4 told answer member).elim
    | handBack4 => exact ⟨_, _, _, List.mem_singleton_self _, handBack4_told told step.1 member⟩
    | expireReasm4 =>
      obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, cut, carries, error⟩, _⟩ := step
      · cases member
      · exact (no_timeout4 told error cut carries member).elim
    | setGateway4 => cases member
    | _ => exact absurd rfl six
  · by_cases six : touchesHops4 ev = false
    case neg => exact absurd told.version (by rw [(takenStep_makes4 six step member).2]; decide)
    cases ev
    case icmp6 => obtain ⟨_, _, _, _, _, answer, _⟩ := step; exact (let ⟨_, _, _, echo, carries⟩ := answer6_reply answer member; told.no_reply echo carries member).elim
    case completeReasmIcmp6 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, answer, _⟩ := step
      exact (let ⟨_, _, _, echo, carries⟩ := answer6_reply answer member; told.no_reply echo carries member).elim
    case reject6 =>
      obtain ⟨⟨_, _, sent, shape⟩ | silent, _⟩ := step
      · exact (no_report6 told shape sent.2 member (.inl ⟨_, rfl⟩)).elim
      · rw [silent.1] at member; cases member
    case completeReasmReject6 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, sent, shape⟩ | silent, _⟩ := step
      · exact (no_report6 told shape sent.2 member (.inl ⟨_, rfl⟩)).elim
      · rw [silent.1] at member; cases member
    case expireReasm6 =>
      obtain ⟨_, _, _, _, _, answer, _⟩ := step
      obtain rfl := Option.mem_toList.mp member
      obtain ⟨_, _, _, _, _, _, sent, rfl, same⟩ := answer
      exact (no_report6 (owe := some f) told same sent member (.inr rfl)).elim
    case handBack6 =>
      refine ⟨_, _, _, List.mem_singleton_self _, ?_⟩
      obtain ⟨⟨_, _, _, _, report, _, _, sent, shape⟩ | silent, _⟩ := step
      · obtain rfl := Option.mem_toList.mp member
        obtain _ | ⟨_, _⟩ := report
        · exact shape.elim
        obtain ⟨rfl, -⟩ := shape
        exact (told.quotes sent).2
      · rw [silent.1] at member; cases member
    all_goals first | exact (Bool.false_ne_true.symm six).elim | exact (List.not_mem_nil member).elim

/-- A report about a group is no Destination Unreachable. -/
private theorem frameFrom_silent (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6)
    (told : List Whole.FromTransport) :
    UnreachableTold told (call.frameFrom addrs4 addrs6).bytes := by
  rintro n (about | about)
  · have header := about.header
    cases call <;> simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, igmpPacket_eq, mldPacket, byteAt, igmpHeader,
        igmpHdr] at header
      <;> exact absurd header (by decide)
  · have version := about.version
    have next := about.icmp
    cases call <;> simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, igmpPacket_eq, mldPacket, byteAt, igmpHeader, igmpHdr,
      v6NextHeader, nhIcmpv6] at version next
      <;> exact absurd version (by decide)

variable {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

theorem ipNativeRoutedStep_unreachable (step : IpNativeRoutedStep c₀ st e st') (member : f ∈ owedMade e) :
    UnreachableTold (ipNativeRoutedAbove c₀ e) f.bytes := by
  have timeout {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {cap : Nat} {orig : List UInt8} {x : Icmp4Message}
      {full out : Ipv4Datagram} {limit : Nat} {owe : List StackBoundary.Frame} (error : Icmp4ErrorResponse ctx a .reassemblyTimeout
          full x)
      (cut : out = full ∨ QuoteCut cap orig full out) (carries : Carries4Reply limit out owe) (member : f ∈ owe)
      (above : List Whole.FromTransport) : UnreachableTold above f.bytes := by
    rintro n (told | told)
    · exact (no_timeout4 told error cut carries member).elim
    · exact absurd told.version (by rw [(carries4Reply_packet carries f member).2]; decide)
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, error, cut, carries, _⟩, _⟩ := step
    · cases member
    · exact timeout error cut carries member _
  | routedRedirect4 => cases member
  | inHost => obtain ⟨_, _, move, -⟩ := step.inside; exact takenStep_unreachable move.step member
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, _, ⟨_, host, -⟩, -⟩, -⟩ := step
      by_cases settings : ev.Reconfig
      · cases ev <;> first | exact False.elim settings | cases member
      · exact takenStep_unreachable (takenStep_self.2 ((hostStep_iff settings).1 host)) member
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, whole, -⟩, -⟩ := step
      exact takenStep_unreachable (c₀ := c₀) (takenStep_self.2 whole) member
    | taken => obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, -⟩, -⟩ := step; exact takenStep_unreachable (c₀ := c₀) taken member
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; cases member
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; cases member
    | configuredExpire4 =>
      obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, error, cut, carries, _⟩, _⟩ := step
      · cases member
      · exact timeout error cut carries member _
    | setting ev =>
      cases ev with
      | group change =>
        obtain ⟨_, _, born, _⟩ := step
        replace member := Option.mem_toList.mp member
        rw [born, IpGroupCall.bornIn] at member
        split at member <;> cases member
        exact frameFrom_silent _ _ _ _
      | _ => cases member
    | _ => cases member

/-- **A Destination Unreachable that the host owes is about a packet that a layer above handed back.** -/
theorem ipNativeRoutedRuns_unreachable {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    ∀ f ∈ st.q.owed, UnreachableTold (log.flatMap (ipNativeRoutedAbove c₀)) f.bytes := by
  induction runs with
  | nil start => rw [start.2.2.2.2.2.2.1.2.1]; nofun
  | snoc _ step ih =>
    intro f member
    obtain ⟨g, old, same⟩ := List.mem_map.mp ((ipNativeRoutedStep_stays step).subset (List.mem_map_of_mem (f := owedWire) member))
    rw [← show g.bytes = f.bytes from congrArg Prod.fst same, List.flatMap_append, List.flatMap_singleton]
    exact (List.mem_append.mp old).elim (fun before => (ih g before).mono (List.subset_append_left ..))
      fun made => (ipNativeRoutedStep_unreachable step made).mono (List.subset_append_right ..)

end IpLayerTop
