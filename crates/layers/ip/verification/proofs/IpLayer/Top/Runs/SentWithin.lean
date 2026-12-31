import Ip.Facts.EncodeUnique
import IpLayer.Lemmas.SpecFields.ProtoFrag
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Top.Form.InsideMove

/-! # A packet that a SEND hands on is within the size of its way

On the link an IPv4 packet is no longer than the estimate of its path, an IPv6 one no longer than the link takes. Inside the
host none is longer than what the host receives. -/

open fictionet_layer_ip
open IpLayerHost IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {now clock : Nat} {req : Send} {r : Ipv4SendResult}
    {hop : List UInt8}
  {d : Ipv4Datagram} {frames : List StackBoundary.Frame} {f : StackBoundary.Frame} {u : StackBoundary.SendResult}

/-- The rules' step hands on no IPv4 packet that is longer than the interface sends. -/
private theorem sent4_mtu (step : Whole.Step cfg ch q (.send4 now clock req r frames u) q') (inside : f ∈ frames) :
    req.ipv6 = false ∧ f.bytes.length ≤ cfg.mtu4 := by
  obtain ⟨_, facts⟩ := step_send4_facts step
  have hands := facts.hands_link
  cases r with
  | sent _ wire =>
    obtain ⟨_, -, _, sendable, -⟩ := facts.send
    obtain ⟨i, here, rfl⟩ := List.getElem_of_mem inside
    have there : i < wire.length := hands.1 ▸ here
    exact ⟨sendable.1.1, (hands.2 (wire[i], frames[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [here, there], by simp⟩)).2.2.1⟩
  | _ => rw [hands] at inside; cases inside

/-- A whole datagram is within the estimate of its path. -/
private theorem sent4_limit (step : Whole.Step cfg ch q (.send4 now clock req (.sent hop [d]) [f] u) q')
    (plain : cfg.discover4 = false) :
    f.bytes.length ≤ q.pmtu4.limit cfg.mtu4 (addr4 req.destination) := by
  obtain ⟨_, facts⟩ := step_send4_facts step
  obtain ⟨_, -, _, sendable, sizes⟩ := facts.send
  have encoded : Ipv4EncodesFields d f.bytes := (facts.hands_link.2 (d, f) (by simp)).2.1.fields
  obtain ⟨_, _, _, _, _, _, _, same⟩ := Witness.meaning_parts encoded.meaning
  have length : d.header.totalLength.toNat = f.bytes.length := by
    rw [same, encoded.length_eq]; exact Nat.mod_eq_of_lt (Witness.be16_lt _ _)
  have limit : sendLimit4 cfg q.paths q.pmtu4 req = q.pmtu4.limit cfg.mtu4 (addr4 req.destination) := by
    simp [sendLimit4, plain, HostPaths.sendLimit, discovers, sendKey, sendable.1.1]
  rw [← length, ← limit]
  rcases sizes with ⟨within, ⟨⟩⟩ | ⟨finds, -⟩ | ⟨-, parts⟩
  · exact within
  · cases plain.symm.trans finds
  · exact (parts.fields.per_fragment 0 d rfl).2.2.2.2.2.2.1

/-- The rules' step hands on no IPv6 packet that is longer than the link takes. -/
private theorem sent6_mtu (step : Whole.Step cfg ch q (.send6 now req frames u) q') (inside : f ∈ frames) :
    req.ipv6 = true ∧ f.bytes.length ≤ (q.cfg6 cfg).mtu6 := by
  obtain ⟨_, _, facts⟩ := step_send6_facts step
  refine ⟨facts.ipv6, ?_⟩
  rcases facts.frames_sent with ⟨rfl, -⟩ | ⟨_, rfl, -, hands, -⟩ | ⟨-, -, _, _, _, _, packets, -, -, -, same, each, -⟩
  · cases inside
  · cases List.mem_singleton.mp inside
    exact hands.2.2.2.1
  · obtain ⟨i, here, rfl⟩ := List.getElem_of_mem inside
    have there : i < packets.length := same ▸ here
    exact (each (packets[i], frames[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [here, there], by simp⟩)).2.2.2.2.2.1

variable {c₀ : Config} {st st' : IpEvolvedState} {lookup at_ : Nat} {address : TakenAddress}

/-- **An IPv4 SEND by the host's routes hands on one packet, within the estimate of its path.** -/
theorem IpNativeRoutedStep.sent4_within {gateway redirect}
    (step : IpNativeRoutedStep c₀ st (.evolved (.routedWrap4 (.send4 now clock req r frames u) lookup address gateway
        redirect)) st') :
    ∃ f, frames = [f] ∧ req.ipv6 = false ∧
      f.bytes.length ≤ st.q.pmtu4.limit (st.hostConfig c₀).mtu4 (addr4 req.destination) := by
  obtain ⟨_, _, _, _, _, _, _, is_, -, -, -, -, ⟨_, ⟨_, sent, -⟩, -⟩, -⟩ := step.1
  cases is_
  have four := (sent4_mtu sent (List.mem_singleton_self _)).1
  have within := sent4_limit sent rfl
  exact ⟨_, rfl, four, within⟩

/-- **An IPv6 SEND by the host's routes hands on one packet, no longer than the link takes.** -/
theorem IpNativeRoutedStep.sent6_within {gateway}
    (step : IpNativeRoutedStep c₀ st (.evolved (.routedWrap6 (.send6 now req frames u) lookup address gateway)) st') :
    ∃ f, frames = [f] ∧ req.ipv6 = true ∧ f.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 := by
  obtain ⟨_, _, _, _, is_, -, -, -, ⟨_, sent, -⟩, -⟩ := step.1
  cases is_
  have within := sent6_mtu sent (List.mem_singleton_self _)
  exact ⟨_, rfl, within⟩

/-- **An IPv4 SEND inside the host hands on no packet that is longer than the host receives.** -/
theorem IpNativeRoutedStep.inside4_within (step : IpNativeRoutedStep c₀ st
    (.inHost at_ (.send4 now clock req r frames u) address) st')
    (inside : f ∈ frames) : req.ipv6 = false ∧ f.bytes.length ≤ receives4 (st.hostConfig c₀) st.q := by
  obtain ⟨_, _, move, -⟩ := step.inside
  exact sent4_mtu (ch := ipChoices) move.step inside

/-- **An IPv6 SEND inside the host hands on no packet that is longer than the host receives.** -/
theorem IpNativeRoutedStep.inside6_within (step : IpNativeRoutedStep c₀ st (.inHost at_ (.send6 now req frames u) address) st')
    (inside : f ∈ frames) : req.ipv6 = true ∧ f.bytes.length ≤ receives6 (st.hostConfig c₀) st.q := by
  obtain ⟨start, _, move, -⟩ := step.inside
  obtain ⟨six, within⟩ := sent6_mtu (ch := ipChoices) move.step inside
  have none_ : start.linkMtu6 = none := congrArg Whole.State.linkMtu6 move.first.1
  refine ⟨six, show _ ≤ (sizesInside (.send6 now req frames u) st.q (insideHost (hostConfigTaking (st.hostConfig c₀) address))).mtu6
      from ?_⟩
  simpa only [State.cfg6, HostConfig.withLinkMtu6, none_, Option.getD_none] using within

#print axioms IpNativeRoutedStep.sent4_within
#print axioms IpNativeRoutedStep.sent6_within
#print axioms IpNativeRoutedStep.inside4_within
#print axioms IpNativeRoutedStep.inside6_within

end IpLayerTop
