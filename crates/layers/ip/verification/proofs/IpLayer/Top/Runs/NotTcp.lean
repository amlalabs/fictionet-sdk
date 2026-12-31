import IpLayer.Top.Runs.OwnHops

/-! # No message of IP's own is one of TCP or UDP

What IP owes is ICMP, IGMP or a report of MLD, or a fragment of one. So neither its header nor a Fragment header right after it
names TCP or UDP (`ipNativeRoutedRuns_ofNeither`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost IpLayerMulticast IpLayerOwedSource

set_option autoImplicit false

namespace IpLayerTop

/-- The octets are a packet whose header does not name TCP. -/
def NotTcp (b : List UInt8) : Prop := (Packet6 b ∧ v6NextHeader b ≠ 6) ∨ (Packet4 b ∧ v4Protocol b ≠ 6)

/-- The octets are a packet that carries neither TCP nor UDP. -/
def OfNeither (b : List UInt8) : Prop :=
  Packet6 b ∧ (carried6 b ≠ 6 ∧ carried6 b ≠ 17) ∨ Packet4 b ∧ v4Protocol b ≠ 6 ∧ v4Protocol b ≠ 17

theorem OfNeither.notTcp {b : List UInt8} (neither : OfNeither b) : NotTcp b := by
  refine neither.imp (.imp_right fun other tcp => other.1 ?_) (.imp_right And.left)
  rw [carried6, tcp]; rfl

/-- What an IPv6 packet of these carries: the Next Header (octet 6), or the one of a Fragment header (44) right after it. -/
theorem OfNeither.carries6 {b : List UInt8} (neither : OfNeither b) (six : byteAt b 0 / 16 = 6) :
    let carried := if byteAt b 6 = 44 then byteAt b 40 else byteAt b 6
    carried ≠ 6 ∧ carried ≠ 17 :=
  (neither.resolve_right fun four => by have := four.1.2; omega).2

variable {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {f : StackBoundary.Frame}

/-- Each frame of an answer over IPv4 has the protocol of the answer. -/
private theorem carries4Reply_protocol {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carries : Carries4Reply limit out owe) (member : f ∈ owe) : v4Protocol f.bytes = out.header.protocol.toNat := by
  rcases carries with ⟨g, rfl, ⟨encodes, _⟩, _⟩ | ⟨_, dgs, fragments, same, each⟩
  · rw [List.mem_singleton.mp member, (meaning4_kind encodes.2.2.2.2).1]
  · obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have insideD : i < dgs.length := by omega
    have encodes := (each (dgs[i], owe[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)).1.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, protocol, _⟩ :=
      fragments.2.2.2.2.2 i dgs[i] (List.getElem?_eq_getElem insideD)
    rw [← protocol, (meaning4_kind encodes.2.2.2.2).1]

private theorem error4_icmp {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {cause : Icmp4Cause} {full out : Ipv4Datagram}
    {x : Icmp4Message} {limit cap : Nat} {orig : List UInt8} {owe : List StackBoundary.Frame}
    (error : Icmp4ErrorResponse ctx a cause full x) (cut : out = full ∨ QuoteCut cap orig full out)
    (carries : Carries4Reply limit out owe) (member : f ∈ owe) : v4Protocol f.bytes = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, icmp, _⟩ := error
  rw [carries4Reply_protocol carries member, ← icmp]
  rcases cut with rfl | ⟨_, _, _, header⟩
  · rfl
  · rw [header]

/-- A message of the host that answers an ICMPv4 message is a reply, and no Destination Unreachable. -/
theorem answer4_reply {ch : Choices} {now : Nat} {paths paths' : HostPaths} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {owe : List StackBoundary.Frame}
    {cache : Pmtu4Cache} {longest : Nat} (answer : Answer4 cfg ch now paths cache longest p link act owe paths')
    (member : f ∈ owe) : ∃ limit out x, Carries4Reply limit out owe ∧ Ipv4Whole out ∧ out.header.protocol.toNat = 1 ∧
      icmp4Meaning out.payload = some x ∧ ∀ code mtu quote, x ≠ .destinationUnreachable code mtu quote := by
  have some_ : owe ≠ [] := List.ne_nil_of_mem member
  obtain ⟨d, _, sound, bad⟩ := answer.1 (answer.accepted some_)
  by_cases wrong : ∃ e, Icmp4HasError d.payload e
  · exact absurd (bad wrong).2.1 some_
  obtain ⟨x, _, _, _, _, _, _, _, ⟨_, _, _, action⟩, owes⟩ := sound (not_exists.mp wrong)
  cases act with
  | reply out =>
    have carries := owes.1.resolve_right fun silent => some_ silent.1
    cases x <;> dsimp only at action
    case echo =>
      obtain ⟨_, same, _, _, _, whole, _, _, _, _, _, _, _, _, _, _, _, _, _, icmp, encodes, _⟩ := action.resolve_right nofun
      cases same; exact ⟨_, _, _, carries, whole, icmp, encodes.2.1, nofun⟩
    case timestamp =>
      obtain ⟨_, _, same, _, _, _, whole, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, icmp, encodes⟩ :=
        action.resolve_right nofun
      cases same; exact ⟨_, _, _, carries, whole, icmp, encodes.2.1, nofun⟩
    case informationRequest =>
      obtain ⟨_, _, same, _, _, icmp, _, whole, _, encodes⟩ := action.resolve_left nofun
      cases same; exact ⟨_, _, _, carries, whole, icmp, encodes.2.1, nofun⟩
    all_goals exfalso; grind
  | updateRoute _ _ _ => exact absurd owes.1 some_
  | toTransport _ y => cases y <;> exact absurd owes.1 some_
  | _ => exact absurd owes.1 some_

private theorem answer4_icmp {ch : Choices} {now : Nat} {paths paths' : HostPaths} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {owe : List StackBoundary.Frame}
    {cache : Pmtu4Cache} {longest : Nat} (answer : Answer4 cfg ch now paths cache longest p link act owe paths')
    (member : f ∈ owe) : v4Protocol f.bytes = 1 := by
  obtain ⟨_, _, _, carries, _, icmp, _⟩ := answer4_reply answer member
  exact (carries4Reply_protocol carries member).trans icmp

/-- What an event about an IPv4 datagram makes is ICMP. -/
private theorem takenStep_icmp4 (four : touchesHops4 ev ≠ false) (step : TakenStep wide cfg ipChoices q ev q')
    (member : f ∈ owedMadeBy ev) : v4Protocol f.bytes = 1 := by
  cases ev with
  | icmp4 => obtain ⟨-, -, -, _, _, answer, -⟩ := step; exact answer4_icmp answer member
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, -⟩ := step
    exact answer4_icmp answer member
  | handBack4 =>
    obtain ⟨rfl | ⟨_, _, _, cut, carries, error⟩, _⟩ := step
    · cases member
    · exact error4_icmp error cut carries member
  | expireReasm4 =>
    obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, cut, carries, error⟩, _⟩ := step
    · cases member
    · exact error4_icmp error cut carries member
  | setGateway4 => cases member
  | _ => exact absurd rfl four

private theorem OfNeither.icmp4 (packet : Packet4 f.bytes) (icmp : v4Protocol f.bytes = 1) : OfNeither f.bytes :=
  .inr ⟨packet, by rw [icmp]; decide⟩

private theorem takenStep_ofNeither (step : TakenStep wide cfg ipChoices q ev q') (member : f ∈ owedMadeBy ev) :
    OfNeither f.bytes := by
  by_cases six : touchesHops4 ev = false
  · have packet := takenStep_makes6 six step member
    exact .inl ⟨⟨packet.long, packet.version⟩, packet.carries⟩
  · exact .icmp4 (takenStep_makes4 six step member) (takenStep_icmp4 six step member)

/-- No report of a group is one of TCP or UDP. -/
theorem MulticastCall.frameFrom_ofNeither (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    OfNeither (call.frameFrom addrs4 addrs6).bytes := by
  cases call with
  | join4 | leave4 =>
    exact .inr ⟨⟨by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, igmpPacket_length], igmpPacket_version ..⟩, by
      simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, igmpPacket_protocol]⟩
  | join6 | leave6 =>
    exact .inl ⟨⟨by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket_length], by
      simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt]⟩, by
      simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt, v6NextHeader, carried6, nhFragment]⟩

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

/-- No message that an event makes is one of TCP or UDP. -/
theorem ipNativeRoutedStep_ofNeither (step : IpNativeRoutedStep c₀ st e st') (member : f ∈ owedMade e) :
    OfNeither f.bytes := by
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, error, cut, carries, _⟩, _⟩ := step
    · cases member
    · exact .icmp4 (carries4Reply_packet carries f member) (error4_icmp error cut carries member)
  | routedRedirect4 => cases member
  | inHost => obtain ⟨_, _, move, -⟩ := step.inside; exact takenStep_ofNeither move.step member
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, _, ⟨_, host, -⟩, -⟩, -⟩ := step
      by_cases settings : ev.Reconfig
      · cases ev <;> first | exact False.elim settings | cases member
      · exact takenStep_ofNeither (takenStep_self.2 ((hostStep_iff settings).1 host)) member
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, whole, -⟩, -⟩ := step
      exact takenStep_ofNeither (takenStep_self.2 whole) member
    | taken => obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, -⟩, -⟩ := step; exact takenStep_ofNeither taken member
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; cases member
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; cases member
    | configuredExpire4 =>
      obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, error, cut, carries, _⟩, _⟩ := step
      · cases member
      · exact .icmp4 (carries4Reply_packet carries f member) (error4_icmp error cut carries member)
    | setting ev => cases ev <;> cases member
    | _ => cases member

/-- **No message that IP owes is one of TCP or UDP.** -/
theorem ipNativeRoutedRuns_ofNeither {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    ∀ f ∈ st.q.owed, OfNeither f.bytes := by
  induction runs with
  | nil start => rw [start.2.2.2.2.2.2.1.2.1]; nofun
  | snoc _ step ih =>
    intro f member
    have among := (ipNativeRoutedStep_stays step).subset
      (List.mem_map_of_mem (f := owedWire) member)
    obtain ⟨g, old, same⟩ := List.mem_map.mp among
    rw [← show g.bytes = f.bytes from congrArg Prod.fst same]
    exact (List.mem_append.mp old).elim (ih g) (ipNativeRoutedStep_ofNeither step)

theorem ipNativeRoutedRuns_notTcp {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    ∀ f ∈ st.q.owed, NotTcp f.bytes :=
  fun f member => (ipNativeRoutedRuns_ofNeither runs f member).notTcp

end IpLayerTop
