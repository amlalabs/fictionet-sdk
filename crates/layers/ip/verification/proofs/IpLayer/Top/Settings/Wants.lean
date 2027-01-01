import IpLayer.Step.Send
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Routed.Frame
import IpLayer.Top.Routed.Reads
import IpLayer.Top.Settings.CallsAt

/-! # A transport asks to send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- **A transport wants to send and may have to wait for it**: by the rules nothing happens. -/
theorem CallsAt.want (here : CallsAt mem c₀ limits h k s st) (now : U64)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :
    ∃ s', (ipCompletionNativeLayer mem).LayerInst.want s now request = ok s' ∧
      CallsAt mem c₀ limits h { k with offered := none } s' st := by
  obtain ⟨wake, run⟩ := IpLayerSend.want_of_header mem now (here.at_.inv.header_answers request)
    (here.at_.inv.inside_answers request)
  exact ⟨_, run, { here with
    at_ := { here.at_ with
      inv := routedInv_frame here.at_.inv [.wantWake] [] (by ip_frame_same) (by ip_frame_same) (by routed_frame_rest) }
    reports := here.reports.kept rfl, offered := nofun }⟩

end IpLayerTop
