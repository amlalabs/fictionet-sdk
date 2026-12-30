import IpLayer.Top.Runs.AnyStart
import StackProofs.Acceptance.ControlOwed

/-! # An explained record starts at a state the text allows

The text asks of the start of IP's record only what the configuration says (`ipStart`). The relation of the stack
says more: the start is the one the constructor made. -/

open fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List Aeneas.Std.U32} {g6 : List Aeneas.Std.U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {log : List IpNativeRoutedEv}

theorem ControlRun.any_start {st : IpEvolvedState}
    (run : ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) log st) :
    ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ fun _ => True) log st := by
  induction run with
  | nil made => exact .nil (ipEvolvedStart_any made)
  | next _ step explained routed arrived before => exact .next before step explained routed arrived

/-- The explained record is a run of the rules. -/
theorem ControlRun.runs {st : IpEvolvedState} (run : ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ fun _ => True) log st) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st := by
  induction run with
  | nil made => exact .nil made
  | next _ step _ _ _ ih => exact .snoc ih step

theorem IpBusy.any_start {b : Whole.Below} (busy : IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) log b) :
    IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ fun _ => True) log b :=
  busy.imp fun _ => .imp_left .any_start

end StackAccept
