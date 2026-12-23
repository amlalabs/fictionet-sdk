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

/-- The calls other than the timeout keep the timeout, in the model's setting and in the RFC
state. -/
theorem _root_.IpLayerTop.IpSettingStep.timeout_kept {c₀ : Config} {st st' : IpEvolvedState} {ev : IpSettingEv}
    (step : IpSettingStep c₀ st ev st') (other : ∀ ms ok, ev ≠ .timeout ms ok) :
    st'.timeout4 = st.timeout4 ∧ st'.q.timeout4 = st.q.timeout4 := by
  cases ev with
  | anyIp => obtain ⟨_, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | group => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | timeout ms ok => exact absurd rfl (other ms ok)

#print axioms IpSettingStep.timeout_kept

end StackGlue.Poll
