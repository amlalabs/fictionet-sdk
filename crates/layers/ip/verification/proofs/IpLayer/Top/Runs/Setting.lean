import IpLayer.Top.Form.Settings

/-! What a call that changes a setting leaves as it was, and what the timeout call does. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- The timeout call: IP answers whether `reassemblyTimeoutOk` takes the timeout, and only a
timeout it takes is stored, in the model's setting and in the RFC state. -/
theorem IpSettingStep.timeout_iff {c₀ : Config} {st st' : IpEvolvedState} {ms : U64} {ok : Bool} :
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
loopback setting, the IPv4 default gateway and the link's MTU. -/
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
  linkMtu6 : st'.q.linkMtu6 = st.q.linkMtu6

theorem IpSettingStep.kept {c₀ : Config} {st st' : IpEvolvedState} {ev : IpSettingEv}
    (step : IpSettingStep c₀ st ev st') : IpSettingKept st st' := by
  cases ev with
  | anyIp => obtain ⟨_, rfl⟩ := step; constructor <;> rfl
  | group => obtain ⟨_, rfl⟩ := step; constructor <;> rfl
  | timeout =>
    obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.mp step
    split <;> constructor <;> rfl

#print axioms IpSettingStep.timeout_iff
#print axioms IpSettingStep.kept

end IpLayerTop
