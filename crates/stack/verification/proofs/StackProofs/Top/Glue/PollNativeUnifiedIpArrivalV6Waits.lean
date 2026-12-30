import IpLayer.Top.Fragment.Held6
import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! # An IPv6 control message that waits while the ring is full -/

open Aeneas Aeneas.Std
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- A control message for the host may wait, with the address it takes in for the packet `p` at the last time of the record. -/
theorem IpNativeUnifiedAt.v6_control_waits {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) {t : U64}
    {p : List UInt8} (clock : (st.takenFor6 c₀ t p).v6 = none ∨
      (TimesRise (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l → (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l = t.val)) {b : Whole.Below}
    (control : Whole.controlOnly
      (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) (st.takenFor6 c₀ t p)) [] b) :
    (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).controlOnly l b := by
  refine fun rise => ipNativeRoutedRfc_controlOnly fun reached runs => ?_
  obtain ⟨_, _, _, _, _, _, six⟩ := ipNativeRoutedRuns_det runs atSt.runsInit
  have anyIp := (ipNativeRoutedRuns_settings runs).1.trans (ipNativeRoutedRuns_settings atSt.runsInit).1.symm
  have bare : ({ v6 := (st.takenFor6 c₀ t p).v6 } : TakenAddress) = st.takenFor6 c₀ t p := by
    unfold IpEvolvedState.takenFor6
    dsimp only
    split <;> rfl
  refine ⟨none, (st.takenFor6 c₀ t p).v6, (fun _ no => by cases no), fun d named =>
    ⟨t, (clock.resolve_left (by rw [named]; nofun) rise).symm, ?_⟩, ?_⟩
  · have takes := takenFor6_takes d named
    unfold IpEvolvedState.takes6 at takes ⊢
    rwa [anyIp, (ipNativeRoutedRuns_tried_det runs atSt.runsInit).2, six]
  · rw [ipNativeRoutedRuns_hostConfig_det runs atSt.runsInit, atSt.hostConfig_eq, bare]
    exact control

#print axioms IpNativeUnifiedAt.v6_control_waits

end StackGlue.Poll
