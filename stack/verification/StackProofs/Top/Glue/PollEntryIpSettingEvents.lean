import StackProofs.Top.Glue.PollEntryIpEvolvedState
import StackProofs.Top.Glue.PollPublicMulticastApplicationState
import IpLayer.Top.Form.Settings

/-! The calls that change a setting of a running IP host: `any_ip`, the multicast groups it
has joined, and the IPv4 reassembly timeout. Each is one event of the RFC model; the first two
are silent, the timeout is IP's own setter call (`Whole.Ev.setReassemblyTimeout`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

theorem _root_.IpLayerTop.IpGroupCall.state_owed (change : IpGroupCall) (st : IpEvolvedState) :
    (change.state st).q.owed = st.q.owed ++ (change.bornIn st).toList := by
  simp only [IpGroupCall.state, IpGroupCall.bornIn]
  split <;> rfl

/-- The timeout call: IP answers whether `reassemblyTimeoutOk` takes the timeout, and only a
timeout it takes is stored, in the model's setting and in the RFC state. -/
theorem _root_.IpLayerTop.IpSettingStep.timeout_iff {c₀ : Config} {st st' : IpEvolvedState} {ms : U64} {ok : Bool} :
    IpSettingStep c₀ st (.timeout ms ok) st' ↔
      ok = RfcFormIpReading.reassemblyTimeoutOk ms.val ∧
        st' = if ok then { st with timeout4 := ms, q := { st.q with timeout4 := ms.val } } else st := by
  constructor
  · rintro ⟨q', ⟨answer, ⟨taken, rfl⟩ | ⟨refused, rfl⟩⟩, rfl⟩
    · have yes : ok = true := answer.trans taken
      subst yes
      exact ⟨answer, rfl⟩
    · have no : ok = false := answer.trans refused
      subst no
      exact ⟨answer, rfl⟩
  · rintro ⟨answer, rfl⟩
    subst answer
    cases taken : RfcFormIpReading.reassemblyTimeoutOk ms.val
    · exact ⟨st.q, ⟨taken.symm, .inr ⟨taken, rfl⟩⟩, rfl⟩
    · exact ⟨_, ⟨taken.symm, .inl ⟨taken, rfl⟩⟩, rfl⟩

/-- What no such call touches: addresses, routes, the reassemblies, the IPv6 table, the
loopback setting and the IPv4 default gateway. -/
structure IpSettingKept (st st' : IpEvolvedState) : Prop where
  gateway4 : st'.gateway4 = st.gateway4
  addrs4 : st'.addrs4 = st.addrs4
  routes4 : st'.routes4 = st.routes4
  routes6 : st'.routes6 = st.routes6
  reasm : st'.q.reasm = st.q.reasm
  heldKey : st'.q.held = st.q.held
  six : st'.q.six = st.q.six
  loopback : st'.q.loopback = st.q.loopback
  qGateway4 : st'.q.gateway4 = st.q.gateway4

theorem _root_.IpLayerTop.IpSettingStep.kept {c₀ : Config} {st st' : IpEvolvedState} {ev : IpSettingEv}
    (step : IpSettingStep c₀ st ev st') : IpSettingKept st st' := by
  cases ev with
  | anyIp => obtain ⟨_, rfl⟩ := step; constructor <;> rfl
  | group => obtain ⟨_, _, _, rfl⟩ := step; constructor <;> rfl
  | timeout =>
    obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.mp step
    split <;> constructor <;> rfl

/-- The calls other than the timeout keep the timeout, in the model's setting and in the RFC
state. -/
theorem _root_.IpLayerTop.IpSettingStep.timeout_kept {c₀ : Config} {st st' : IpEvolvedState} {ev : IpSettingEv}
    (step : IpSettingStep c₀ st ev st') (other : ∀ ms ok, ev ≠ .timeout ms ok) :
    st'.timeout4 = st.timeout4 ∧ st'.q.timeout4 = st.q.timeout4 := by
  cases ev with
  | anyIp => obtain ⟨_, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | group => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | timeout ms ok => exact absurd rfl (other ms ok)

#print axioms IpSettingStep.timeout_iff
#print axioms IpSettingStep.kept
#print axioms IpSettingStep.timeout_kept

end StackGlue.Poll
