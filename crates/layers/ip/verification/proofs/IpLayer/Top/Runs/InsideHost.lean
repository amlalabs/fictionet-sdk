import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.TakenStep

/-! # Reassemblies across a datagram sent to the host itself -/

open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- When an event inside IP has a plain rule (`hasTakenRule`), an RFC host
takes the same event with the same reassembly tables before and after it. -/
theorem IpNativeRoutedStep.host_reassembly {c : Config} {st st' : IpEvolvedState}
    {now : Nat} {ev : Whole.Ev} {taken : TakenAddress}
    (step : IpNativeRoutedStep c st (.inHost now ev taken) st') (plain : hasTakenRule ev = false) :
    ∃ hosts before after, Whole.HostStepAnyIds4 hosts IpLayerHost.ipChoices before ev after ∧
      before.reasm = st.q.reasm ∧ after.reasm = st'.q.reasm := by
  obtain ⟨start, q, move, rfl⟩ := step.inside
  have host := (Whole.StepAnyIds4.of_empty (takenStep_plain plain move.step)).hostFixed move.ordinary
  exact ⟨_, _, _, host, rfl, rfl⟩

end IpLayerTop
