import IpLayer.Top.Runs.Began4
import IpLayer.Top.Runs.TakenStep

/-! # The octets that IP hands to a transport came to it in IPv4 packets

Each octet of a datagram from an IPv4 host stood at its place in a packet that came from that host with that protocol, whole or as
a fragment (`ipNativeRoutedRuns_octets4`). Of a datagram put together, RFC 791 leaves open which of two copies counts, so nothing
more is so of all of its octets at once. Only UDP is given datagrams of a host that has no address yet, which the rules judge
apart; they are left out here. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines

set_option autoImplicit false

namespace IpLayerTop

/-- Each octet of `bytes` stood at its place in an IPv4 packet that came, from `source` and with `protocol`. -/
def OctetsCame4 (came : List Whole.Below) (source : List UInt8) (protocol : Nat) (bytes : List UInt8) : Prop :=
  ∀ (i : Nat) (b : UInt8), bytes[i]? = some b →
    ∃ p, Came4 came p ∧ source4 p = source ∧ v4Protocol p = protocol ∧ (piece4 p).byteAt i = some b

theorem OctetsCame4.mono {came came' : List Whole.Below} {source bytes : List UInt8} {protocol : Nat}
    (all : OctetsCame4 came source protocol bytes) (sub : came ⊆ came') : OctetsCame4 came' source protocol bytes := fun i b at_ =>
  have ⟨p, ⟨link, there⟩, rest⟩ := all i b at_
  ⟨p, ⟨link, sub there⟩, rest⟩

variable {H host : Whole.Hosts} {ch : Whole.Choices} {cfg wide : HostConfig} {q q' : Whole.State} {e : Whole.Ev}
  {came : List Whole.Below} {protocol : Nat} {d : Received}

/-- The data of a datagram put together is what the fragments held. -/
private theorem Began4.octets (began : Began4 came q) {k : Key} {r : Reassembly} {z : Zero} {n code : Nat} {body : List UInt8}
    (held : (k, r) ∈ q.reasm) (v4 : ∃ s d pr i, k = .v4 s d pr i) (zero : r.zero = some z)
    (joined : Reassembles r.fragments n body) :
    OctetsCame4 came (source4 (reassembledEcn4 z.header n code ++ body)) (v4Protocol (reassembledEcn4 z.header n code ++ body))
      (payload4 (reassembledEcn4 z.header n code ++ body)) := by
  intro i b at_
  have same := (began.reassembled held v4 zero n code body).1
  obtain ⟨first, pieces, -⟩ := began k r held v4
  obtain ⟨_, p, link, -, -, rfl, ⟨long, -, ihl, total, whole, -⟩, -⟩ := first z zero
  have width : (header4 p).length = v4Ihl p * 4 := by unfold header4; rw [List.length_take]; omega
  obtain ⟨size, kept⟩ := reassembledEcn4_octets (h := header4 p) (by omega) n code
  change (payload4 (reassembledEcn4 (header4 p) n code ++ body))[i]? = some b at at_
  have ihl' : v4Ihl (reassembledEcn4 (header4 p) n code ++ body) = v4Ihl p := by
    unfold v4Ihl byteAt
    rw [List.getElem?_append_left (by omega), kept 0 (.inl rfl), header4, List.getElem?_take_of_lt (by omega)]
  have inside : body[i]? = some b := by
    unfold payload4 slice at at_
    rw [List.getElem?_take] at at_
    split at at_
    · rwa [List.getElem?_drop, ihl', List.getElem?_append_right (by omega), size, width, Nat.add_sub_cancel_left] at at_
    · cases at_
  obtain ⟨f, among, holds⟩ := joined.2 i b inside
  obtain ⟨p', link', there, key, rfl⟩ := pieces f among
  obtain ⟨source, -, kind⟩ := same p' key
  exact ⟨p', ⟨link', there⟩, source.symm, kind.symm, holds⟩

private theorem step_octets4 (began : Began4 came q) (step : Whole.Step cfg IpLayerHost.ipChoices q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17) (four : d.source.length = 4) :
    OctetsCame4 (came ++ (Whole.whole H ch).below e) d.source protocol d.bytes := by
  have six {p group} (took : Recv6 cfg p group (.transport protocol d)) : False := by
    obtain ⟨_, ⟨⟨long, _⟩, _⟩, _, _, _, _, _, _, _, _, rfl⟩ := took
    simp only [received6, source6, slice, List.length_take, List.length_drop] at four
    omega
  cases e with
  | recv4 p link out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨_, took | ⟨_, udp, _⟩, _⟩ | ⟨_, none_⟩, _⟩ := step
    · obtain ⟨accepted, rfl, -, -, _, _, -, -, rfl⟩ := took
      have start : v4FragmentOffset p = 0 := accepted.2.1.2
      exact fun i b (at_ : (payload4 p)[i]? = some b) => ⟨p, ⟨link, List.mem_append_right _ (List.mem_singleton_self _)⟩, rfl,
          rfl, by
        simpa [Fragment.byteAt, piece4, start] using at_⟩
    · exact (other udp).elim
    · cases none_
  | completeReasm4 k p link out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨facts⟩ := Whole.step_complete_reasm4_facts step
    obtain ⟨-, rfl, -, -, _, _, -, -, rfl⟩ := facts.recv
    have octets := began.octets facts.mem facts.key_v4 facts.finished.2.2 facts.reassembles (code := facts.code)
    rw [← facts.full_eq] at octets
    exact octets.mono (List.subset_append_left ..)
  | recv6 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨took, _⟩ | ⟨_, none_, _⟩, _⟩ := step
    · exact (six took).elim
    · cases none_
  | completeReasm6 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact (six took).elim
  | icmp4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    exact step.2.2.1.elim
  | completeReasmIcmp4 _ _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact took.elim
  | icmp6 _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    cases act <;> first | exact step.1.elim | cases step.1
  | completeReasmIcmp6 _ _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    cases act <;> first | exact took.elim | cases took
  | send4 _ _ _ _ _ result | send6 _ _ _ result => cases result <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | setReassemblyTimeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | _ => obtain _ | ⟨_, ⟨⟩⟩ := up

private theorem takenStep_octets4 (began : Began4 came q) (step : TakenStep wide cfg IpLayerHost.ipChoices q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17) (four : d.source.length = 4) :
    OctetsCame4 (came ++ (Whole.whole H ch).below e) d.source protocol d.bytes := by
  cases plain : sendsError6 e with
  | false => exact step_octets4 began (takenStep_plain plain step) up other four
  | true => cases e <;> cases plain <;> cases up

variable {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState}

private theorem ipNativeRoutedStep_octets4 {e : IpNativeRoutedEv} (began : Began4 came st.q) (step : IpNativeRoutedStep c₀ st e st')
    (up : .upward (.transport protocol d) ∈ ipNativeRoutedUp c₀ e) (other : protocol ≠ 17) (four : d.source.length = 4) :
    OctetsCame4 (came ++ ipNativeRoutedTakes c₀ e) d.source protocol d.bytes := by
  cases e with
  | evolved e =>
    replace step := step.1
    cases e with
    | normal e =>
      obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, -⟩ := step
      have steady : ¬ e.Reconfig := by cases e <;> first | exact id | cases up
      exact step_octets4 (q := { st.q with sent4 := [] }) began ((Whole.hostStep_iff steady).1 step) up other four
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact step_octets4 (q := { st.q with sent4 := [] }) began step up other four
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact takenStep_octets4 (q := { st.q with sent4 := [] }) began step up other four
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step; cases up
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, -⟩ := step; cases up
    | setting change =>
      cases change with
      | timeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
      | _ => cases up
    | _ => cases up
  | inHost =>
    obtain ⟨start, _, move, -⟩ := step.inside
    exact takenStep_octets4 (q := { start.state st.q with sent4 := [] }) began move.step up other four
  | _ => cases up

/-- **In every run, the octets that IP hands to a transport other than UDP from an IPv4 host came in packets of that host**, from
the link or from the host itself. -/
theorem ipNativeRoutedRuns_octets4 {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List Aeneas.Std.U32} {g6 : List Aeneas.Std.U128}
    {six₀ : StartSix} {log : List IpNativeRoutedEv} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (up : .upward (.transport protocol d) ∈ log.flatMap (ipNativeRoutedUp c₀)) (other : protocol ≠ 17)
        (four : d.source.length = 4) :
    OctetsCame4 (log.flatMap (ipNativeRoutedTakes c₀)) d.source protocol d.bytes := by
  induction runs with
  | nil => cases up
  | @snoc log _ _ e before step ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at up ⊢
    rcases List.mem_append.mp up with old | new
    · exact (ih old).mono (List.subset_append_left ..)
    · refine ipNativeRoutedStep_octets4 ((ipNativeRoutedRuns_began4 before).mono fun x there => ?_) step new other four
      obtain ⟨e, inside, gathered⟩ := List.mem_flatMap.mp there
      exact List.mem_flatMap.mpr ⟨e, inside, gathers4_taken c₀ e gathered⟩

end IpLayerTop
