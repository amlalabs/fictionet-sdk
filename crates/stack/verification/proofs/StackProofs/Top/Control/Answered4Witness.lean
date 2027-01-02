import StackProofs.Top.Control.Answered4
import StackProofs.Top.Glue.PollInitialIfaceReadback
import IpLayer.Lemmas.Redirect
import IpLayer.Top.Runs.TakenState

/-! # An answered Echo Request: the answer by its own path, and one by a stranger

A neighbour asks and the host answers, whatever it owes already. The rules take the step whatever next hop the answer has;
`RoutedOwn` takes only the neighbour itself. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop StackAccept
open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll.Echo4

private def own : List UInt8 := [192, 0, 2, 2]
private def peer : List UInt8 := [192, 0, 2, 1]
def built : Config := initStackIpConfig 1500#usize false (Array.repeat 32#usize 0#u8)

/-- The host 192.0.2.2/24, which owes the messages `owed` and has places for sixteen. -/
def host (owed : List StackBoundary.Frame) : IpEvolvedState := {
  anyIp := false, groups4 := [], groups6 := [], due := [], timeout4 := 60000#u64, gateway4 := 0#u32
  addrs4 := [⟨0xc0000202#u32, 24#u8⟩], routes4 := [], default4 := 0, routes6 := [], default6 := 0, places6 := 4
  q := { initialWholeState 4 16 with owed, timeout4 := 60000 } }
private def cfg : HostConfig := (host []).hostConfig built

/-- An Echo Request of eight octets, and its answer, which may not go in fragments, so that the host may send it again with the
same Identification (RFC 6864 4.1). -/
private def question : List UInt8 := withChecksum [8, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8] 2
private def askedHeader : List UInt8 :=
  withChecksum [0x45, 0, 0, 36, 0, 55, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10
private def asked : List UInt8 := askedHeader ++ question
private def answerMessage : List UInt8 := withChecksum [0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8] 2
private def answerHeader : List UInt8 :=
  withChecksum [0x45, 0, 0, 36, 0, 56, 0x40, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10
private def answerBytes : List UInt8 := answerHeader ++ answerMessage
private def answer (hop : List UInt8) : StackBoundary.Frame := ⟨hop, answerBytes, 0⟩

/-- The answer to the neighbour that asks. -/
def reply : StackBoundary.Frame := answer peer

private theorem own_specific : SpecDest cfg false own (some own) := by
  unfold SpecDest
  have plain : (broadcastTo4 cfg own || multicast4 own) = false := by decide +kernel
  simp only [Bool.false_eq_true, ↓reduceIte, plain]

private theorem answer_valid : Ipv4Valid answerBytes true := by
  intro e he
  have area : slice answerBytes 20 (v4HeaderLen answerBytes - 20) = [] := by decide +kernel
  cases e with
  | truncated | badVersion | badIhl | badTotalLength | badChecksum | reservedFlag | fragmentMisaligned =>
    revert he; simp only [Ipv4HasError, V4HeaderTrusted, ChecksumVerifies]; decide +kernel
  | _ =>
    have options := area ▸ he.2
    simp [Ipv4OptionsError, frameIpv4Options] at options

/-- The rules take the step with any next hop. -/
private theorem echo_step (hop : List UInt8) : ∃ out, ∀ owed, Whole.Step cfg ipChoices (host owed).q
    (.icmp4 10 asked .unicast .none (.reply out) [answer hop]) (host (owed ++ [answer hop])).q := by
  cases hmReq : ipv4Meaning asked false ipChoices.timestampOption with
  | none => exfalso; revert hmReq; decide +kernel
  | some dReq =>
  cases hmRep : ipv4Meaning answerBytes true with
  | none => exfalso; revert hmRep; decide +kernel
  | some dRep =>
  refine ⟨dRep, fun owed => ?_⟩
  have hacc : Accepted4 cfg asked .unicast ipChoices.timestampOption := by
    unfold Accepted4 WellFormed4 Host.Whole4 Addressed4 Clean4 optionsFault4 routeOpen4 ChecksumVerifies
    decide +kernel
  have hproto : v4Protocol asked = 1 := by
    decide +kernel
  have hrecvIcmp : RecvIcmp4 cfg asked .unicast .none ipChoices.timestampOption := by
    rintro ⟨_, q, prot, hq, _⟩
    have hnone : errorQuote4 (icmp4Message (payload4 asked)) = none := by
      decide +kernel
    rw [hnone] at hq; cases hq
  have hvalidIcmp : ∀ spec, ValidIcmp (control4 asked spec) := by
    have hck : ChecksumVerifies (payload4 asked) := by
      unfold ChecksumVerifies
      decide +kernel
    have hlen8 : 8 ≤ (payload4 asked).length := by
      decide +kernel
    have ht8 : byteAt (payload4 asked) 0 = 8 := by
      decide +kernel
    intro spec
    exact ⟨hck, hlen8, Or.inr (Or.inr (Or.inl ht8))⟩
  have hiacc : IcmpAccepted4 cfg asked .unicast ipChoices.timestampOption :=
    ⟨hacc, hproto, hvalidIcmp⟩
  have hdst : destination4 asked = own := by
    decide +kernel
  have hrepEnc : Ipv4Encodes dRep answerBytes := by
    refine ⟨?_, ?_, ?_, ?_, hmRep⟩
    · exact answer_valid
    · decide +kernel
    · decide +kernel
    · have hno : dRep.header.options = [] := by
        have h1 : (ipv4Meaning answerBytes true).map (·.header.options.isEmpty) = some true := by
          decide +kernel
        rw [hmRep] at h1
        simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
        exact h1
      rw [hno]; intro _ hm; cases hm
  have hReqProps : dReq.header.src = addr4 peer ∧ dReq.header.dst = addr4 own ∧
      dReq.header.options = [] ∧ dReq.payload = question := by
    have h1 : (ipv4Meaning asked false ipChoices.timestampOption).map
        (fun d => (d.header.src == addr4 peer, d.header.dst == addr4 own,
          d.header.options.isEmpty, d.payload == question)) =
        some (true, true, true, true) := by
      decide +kernel
    rw [hmReq] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq,
      List.isEmpty_iff] at h1
    exact h1
  have hRepProps : dRep.header.src = addr4 own ∧ dRep.header.dst = addr4 peer ∧
      dRep.header.protocol.toNat = 1 ∧ dRep.header.ttl.toNat = 64 ∧
      dRep.header.tos.toNat = 0 ∧ dRep.header.ihl.toNat = 5 ∧
      dRep.header.totalLength.toNat = 36 ∧ dRep.header.mf = false ∧
      dRep.header.fragmentOffset.toNat = 0 ∧ dRep.header.options = [] ∧
      dRep.payload = answerMessage := by
    have h1 : (ipv4Meaning answerBytes true).map
        (fun d => (d.header.src == addr4 own && d.header.dst == addr4 peer &&
          d.header.protocol.toNat == 1 && d.header.ttl.toNat == 64 &&
          d.header.tos.toNat == 0 && d.header.ihl.toNat == 5 &&
          d.header.totalLength.toNat == 36 && d.header.mf == false &&
          d.header.fragmentOffset.toNat == 0 && d.header.options.isEmpty &&
          d.payload == answerMessage)) = some true := by
      decide +kernel
    rw [hmRep] at h1
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
      List.isEmpty_iff] at h1
    exact ⟨h1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2,
      h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2, h1.1.1.1.1.2,
      h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
  have hReqIcmp : icmp4Meaning dReq.payload =
      some (.echo 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8]) := by
    rw [hReqProps.2.2.2]
    decide +kernel
  have hRepIcmpEnc : Icmp4Encodes (.echoReply 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8])
      dRep.payload := by
    rw [hRepProps.2.2.2.2.2.2.2.2.2.2]
    refine ⟨fun e => ?_, by decide +kernel,
      by decide +kernel,
      by decide +kernel, trivial, trivial⟩
    cases e <;> (unfold Icmp4HasError ChecksumVerifies; decide +kernel)
  have hlim2 : min cfg.mtu4 (if cfg.discover4 then (host []).q.paths.sendLimit cfg (key4Datagram dRep)
      else (host []).q.pmtu4.limit ((host []).q.paths.sendLimit cfg (key4Datagram dRep))
        (addr4 (key4Datagram dRep).destination)) = 1500 := by
    have hk : key4Datagram dRep = ⟨false, own, peer, 0⟩ := by
      unfold key4Datagram; rw [hRepProps.1, hRepProps.2.1, hRepProps.2.2.2.2.1]
      decide +kernel
    rw [hk]
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
    decide +kernel
  have hnoErr4 : ∀ e, ¬ Icmp4HasError dReq.payload e := by
    rw [hReqProps.2.2.2]
    intro e; cases e <;> (unfold Icmp4HasError ChecksumVerifies; decide +kernel)
  have hAns : Answer4 cfg ipChoices 10 (host []).q.paths (host []).q.pmtu4 (emtu4Of cfg (host []).q.reassembly_data4 - 20) asked
      .unicast (.reply dRep) [answer hop] (host []).q.paths := by
    refine ⟨fun _ => ?_, fun h => absurd hiacc h⟩
    refine ⟨dReq, hmReq, ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoErr4 e)⟩⟩
    refine ⟨.echo 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8], some own,
      hReqIcmp, by rw [hdst]; exact own_specific,
      none, none, 0, 0, ?_, Or.inl ?_, rfl⟩
    · refine ⟨?_, ?_, hReqIcmp, Or.inl ⟨dRep, rfl, ?_, ?_, ?_⟩⟩
      · intro _; unfold hostAddresses; decide +kernel
      · intro _; exact hReqProps.2.1.symm
      · unfold Ipv4HostMaySend
        rw [hRepProps.1, hRepProps.2.1]
        have httl : dRep.header.ttl.toNat ≠ 0 := by omega
        refine ⟨httl, Or.inl ?_, ?_, (fun _ => ?_), (fun h => nomatch h)⟩
        · unfold hostAddresses v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
          decide +kernel
        · unfold v4IsThisNetwork; decide +kernel
        · unfold v4IsLoopback; decide +kernel
      · rw [hRepProps.2.1]; unfold hostAddresses; decide +kernel
      · refine ⟨⟨answerBytes, hrepEnc⟩,
          ⟨hRepProps.2.2.2.2.2.2.2.2.1, hRepProps.2.2.2.2.2.2.2.1⟩,
          by omega, ?_, ?_, ?_, ?_, ?_,
          0#8, 1#16, 1#16, [1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7, 8],
          hReqIcmp, hRepProps.1, hRepProps.2.2.1, hRepIcmpEnc, ?_, ?_⟩
        · rw [hReqProps.1]; unfold v4IsThisNetwork; decide +kernel
        · rw [hRepProps.2.1]; unfold v4IsThisNetwork; decide +kernel
        · rw [hRepProps.2.1]; unfold v4IsLoopback; decide +kernel
        · rw [hRepProps.2.1]; unfold v4IsLimitedBroadcast; decide +kernel
        · rw [hRepProps.2.1]; unfold v4IsMulticast; decide +kernel
        · trivial
        · unfold ReturnRouteRule
          rw [hReqProps.2.2.1, hRepProps.2.1, hReqProps.1]
          rfl
    · refine Or.inl ⟨answer hop, rfl, ⟨hrepEnc, by rw [hRepProps.2.2.2.2.1]; rfl⟩, ?_⟩
      rw [hlim2]
      change answerBytes.length ≤ 1500; decide +kernel
  have other : icmpType (payload4 asked) ≠ 3 := by decide +kernel
  exact ⟨hproto, ⟨hacc, by unfold SourceRouteAllowed4; decide +kernel⟩, hrecvIcmp, (host []).q.paths, owed, hAns,
    IpLayerRedirect.rerouted_refl .., by
    simp [host, initialWholeState, Pmtu4Cache.observeIcmp, other]⟩

def event (out : Ipv4Datagram) (hop : List UInt8) : IpNativeRoutedEv :=
  .evolved (.normal (.icmp4 10 asked .unicast .none (.reply out) [answer hop]))

private theorem answered (hop : List UInt8) : ∃ out, ∀ owed,
    IpNativeRoutedStep built (host owed) (event out hop) (host (owed ++ [answer hop])) := by
  obtain ⟨out, step⟩ := echo_step hop
  exact ⟨out, fun owed =>
    ⟨IpEvolvedStep.normal (by not_sets_host) _ (by simp [Whole.Ev.Reconfig]) (step owed), IpEvolvedEv.noEnd4 rfl⟩⟩

private theorem neighbour : direct cfg false own peer = true := by decide +kernel

private theorem path_ : Whole.key4 answerBytes = ⟨false, own, peer, 0⟩ := by decide +kernel

/-- The neighbour asks, and is told `reply`. -/
def asks (out : Ipv4Datagram) : IpNativeRoutedEv := event out peer

/-- The answer that goes to the neighbour is explained, and is owed behind the others. -/
theorem echo4_holds : ∃ out, ∀ log owed, IpNativeRoutedStep built (host owed) (asks out) (host (owed ++ [reply])) ∧
    Explained built (errors4 log) (host owed) (asks out) ∧ RoutedOwn built (host owed) (host (owed ++ [reply])) (asks out) ∧
    Arrived built (host owed) (asks out) := by
  obtain ⟨out, step⟩ := answered peer
  refine ⟨out, fun log owed => ⟨step owed, (arrival4_explained log (step owed) rfl (List.cons_ne_nil _ _) ?_).text⟩⟩
  refine ⟨⟨rfl, fun no => nomatch no⟩, fun ev address is_ => ?_⟩
  cases is_
  refine ⟨trivial, .icmp4 (by decide +kernel), fun _ => ⟨10, rfl, fun f inside => ?_⟩, fun _ => ⟨rfl, rfl⟩, trivial⟩
  cases List.mem_singleton.mp inside
  refine ⟨by decide +kernel, (fun no => nomatch no), ?_⟩
  rw [hostConfigTaking_none]
  change OrderedFirstHopWithStatic cfg _ _ _ _ (Whole.key4 answerBytes) peer
  rw [path_]
  exact .onLink neighbour

/-- The rules take the same answer sent to a stranger on the link; `RoutedOwn` does not. -/
theorem echo4_by_a_stranger : ∃ out st', IpNativeRoutedStep built (host []) (event out [192, 0, 2, 9]) st' ∧
    ¬ RoutedOwn built (host []) st' (event out [192, 0, 2, 9]) := by
  obtain ⟨out, step⟩ := answered [192, 0, 2, 9]
  refine ⟨out, _, step [], fun routed => ?_⟩
  obtain ⟨now, -, first⟩ := routed (fun no => nomatch no) [answer [192, 0, 2, 9]] rfl _ (List.mem_singleton.mpr rfl)
  rw [ite_eq_right (by decide +kernel)] at first
  obtain ⟨_, rfl | ⟨six, -⟩, first⟩ := first
  swap
  · exact absurd six (by decide +kernel)
  change OrderedFirstHopWithStatic (hostConfigTaking cfg {}) _ _ _ _ (Whole.key4 answerBytes) [192, 0, 2, 9] at first
  rw [hostConfigTaking_none, path_] at first
  generalize there : ([192, 0, 2, 9] : List UInt8) = hop at first
  cases first with
  | onLink => exact absurd there (by decide)
  | cached _ remote => exact absurd (neighbour.symm.trans remote) (by decide)
  | static4 _ _ remote => exact absurd (neighbour.symm.trans remote) (by decide)
  | static6 _ six => cases six
  | byDefault _ remote => exact absurd (neighbour.symm.trans remote) (by decide)

end StackGlue.Poll.Echo4
