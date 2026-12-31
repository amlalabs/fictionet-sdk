import IpLayer.Top.Runs.AnyStart
import StackProofs.Acceptance.ControlOwed

/-! # An explained record starts at a state the text allows

The relation of the stack says more of the start of IP's record than the text asks: the start is the one the
constructor made. -/

open fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

variable {c₀ : Config} {start start' : IpEvolvedState → Prop} {log : List IpNativeRoutedEv}

theorem ControlRun.start_imp (imp : ∀ st, start st → start' st) {st : IpEvolvedState} (run : ControlRun c₀ start log st) :
    ControlRun c₀ start' log st := by
  induction run with
  | nil made => exact .nil (imp _ made)
  | next _ step explained routed arrived before => exact .next before step explained routed arrived

/-- An explained record is a run of the rules. -/
theorem ControlRun.runs {st : IpEvolvedState} (run : ControlRun c₀ start log st) :
    Machines.Rfc.Runs start (IpNativeRoutedStep c₀) log st := by
  induction run with
  | nil made => exact .nil made
  | next _ step _ _ _ before => exact .snoc before step

theorem IpBusy.start_imp (imp : ∀ st, start st → start' st) {b : Whole.Below} (busy : IpBusy c₀ start log b) :
    IpBusy c₀ start' log b :=
  busy.imp fun _ => .imp_left (.start_imp imp)

end StackAccept
