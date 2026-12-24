import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollNativeAccounted6

/-! # A packet left in silence is accounted for when its silence has a reason -/

open Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

theorem judgedStep_silent {c₀ : Config} {st st' : IpEvolvedState} {cfg : HostConfig} {p : List UInt8} {mc : Bool}
    {t : U64} {address sg6 : Option U128} (host : st.hostConfig c₀ = cfg)
    (silent : Covered6 c₀ (.recv6 p mc .none) p →
      IpLayerAcceptance.Runs.Silent6 (hostConfigTaking cfg { v6 := address }) st.q st.q.aged p)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.recv6 p mc .none) t address sg6) st') :
    JudgedStep c₀ st (arrivalEv6 (.recv6 p mc .none) t address sg6) st' :=
  ⟨step, fun known past => silent6_accounted past
    (by rw [host]; exact silent (known _ p (arrivalEv6_reading ..).1 rfl)) step⟩

#print axioms judgedStep_silent

end StackGlue.Poll
