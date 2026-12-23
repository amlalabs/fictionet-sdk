import StackProofs.Top.Glue.PollEntryIpTaken
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import IpLayer.Lemmas.Host.TakenSource4
import IpLayer.Top.Form.EndOwes4

/-! When an IPv4 reassembly that ends by its timeout owes no Time Exceeded (RFC 1122 3.2.2), and
what of the state decides that and the error about an address the host takes in under `any_ip`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st : IpEvolvedState}

/-- About a datagram that RFC 1122 3.2.2 allows no error for, the host owes none, whatever it
takes in. -/
theorem _root_.IpLayerTop.IpEvolvedState.QuietEnd4.of_suppressed {now : Nat} {z : Zero}
    (suppressed : Icmp4ErrorSuppressed false (fun a => (st.hostConfig c₀).broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 (st.hostConfig c₀) (destination4 z.header)⟩) : st.QuietEnd4 c₀ now z := by
  by_cases taken : ∃ at_ : U64, at_.val = now ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true
  · obtain ⟨at_, isNow, taken⟩ := taken
    exact .inr (.inl ⟨at_, isNow, taken, fun ⟨_, _, _, _, _, _, response, _⟩ =>
      response.fields.not_suppressed suppressed⟩)
  · exact .inr (.inr ⟨fun at_ isNow => Option.not_isSome_iff_eq_none.mp fun some_ => taken ⟨at_, isNow, some_⟩,
      .inr fun ⟨_, _, _, _, _, _, response, _⟩ => response.fields.not_suppressed suppressed⟩)

/-- About an ICMP message Linux sends no error about, the host owes none, whatever it takes in. -/
theorem _root_.IpLayerTop.IpEvolvedState.QuietEnd4.of_noErrorAbout {now : Nat} {z : Zero} (none_ : zeroNoErrorAbout4 z) :
    st.QuietEnd4 c₀ now z := by
  by_cases taken : ∃ at_ : U64, at_.val = now ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true
  · obtain ⟨at_, isNow, taken⟩ := taken
    exact .inr (.inl ⟨at_, isNow, taken, fun ⟨_, _, owed, _⟩ => owed none_⟩)
  · exact .inr (.inr ⟨fun at_ isNow => Option.not_isSome_iff_eq_none.mp fun some_ => taken ⟨at_, isNow, some_⟩,
      .inr fun ⟨_, _, owed, _⟩ => owed none_⟩)

/-- Both read only the IPv4 part of the state and the host's configuration. -/
theorem _root_.IpLayerTop.IpEvolvedState.quietEnd4_congr {s1 s2 : IpEvolvedState} (cfg : s1.hostConfig c₀ = s2.hostConfig c₀)
    (anyIp : s1.anyIp = s2.anyIp) (addrs : s1.addrs4 = s2.addrs4) (rows4 : s1.routes4 = s2.routes4)
    (rows6 : s1.routes6 = s2.routes6) (paths : s1.q.paths = s2.q.paths) (now : Nat) (z : Zero) :
    s1.QuietEnd4 c₀ now z ↔ s2.QuietEnd4 c₀ now z := by
  have loop : s1.q.loopback = s2.q.loopback := Bool.not_inj (congrArg HostConfig.rejectOwnSource4 cfg)
  unfold IpEvolvedState.QuietEnd4 IpEvolvedState.takenFor4 IpEvolvedState.takes4 IpEvolvedState.holds4
  rw [cfg, loop, anyIp, addrs, rows4, rows6, paths]

theorem _root_.IpLayerTop.IpEvolvedState.namesEnd4_congr {s1 s2 : IpEvolvedState} (cfg : s1.hostConfig c₀ = s2.hostConfig c₀)
    (anyIp : s1.anyIp = s2.anyIp) (addrs : s1.addrs4 = s2.addrs4) (rows4 : s1.routes4 = s2.routes4)
    (reasm : s1.q.reasm = s2.q.reasm) (paths : s1.q.paths = s2.q.paths)
    (ev : Whole.Ev) (lookup : U64) (address : TakenAddress) (router : Option U32) :
    s1.NamesEnd4 c₀ ev lookup address router ↔ s2.NamesEnd4 c₀ ev lookup address router := by
  have loop : s1.q.loopback = s2.q.loopback := Bool.not_inj (congrArg HostConfig.rejectOwnSource4 cfg)
  unfold IpEvolvedState.NamesEnd4 IpEvolvedState.takenFor4 IpEvolvedState.takes4 IpEvolvedState.holds4
  rw [cfg, loop, anyIp, addrs, rows4, reasm, paths]

#print axioms IpEvolvedState.QuietEnd4.of_suppressed
#print axioms IpEvolvedState.QuietEnd4.of_noErrorAbout

end StackGlue.Poll
