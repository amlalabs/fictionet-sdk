import IpLayer.Top.Form.TableMoves
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import StackProofs.Top.Glue.PollEntryIpNativeMinMtu

/-! The evolved form and its native one ask of a log they allow what they would ask of the runs of
the moves (`IpEvolvedMove`), as the routed form does (`IpLayer.Top.Form.TableMoves`): the rule about
the IPv6 table takes no run of an allowed log away from `Finished` or `controlOnly`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {log pre post : List IpEvolvedEv}

/-- The runs of the moves, whatever table a report leads to. -/
abbrev IpEvolvedMoves (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (l : List IpEvolvedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True)) (IpEvolvedMove c₀) l st

/-- The same with the native end of an IPv4 reassembly. -/
abbrev IpNativeEvolvedMoves (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (l : List IpEvolvedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True))
    (NativeExpire4Over (IpEvolvedMove c₀) c₀) l st

/-- On a log the form allows, and on each first part of it, a run of the moves is a run of the steps. -/
theorem ipEvolved_runs_iff (allowed : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Allowed log)
    (part : log = pre ++ post) (st : IpEvolvedState) :
    IpEvolvedRuns c₀ e4₀ g4 g6 six₀ pre st ↔ IpEvolvedMoves c₀ e4₀ g4 g6 six₀ pre st :=
  runs_prefix_iff (strong := IpEvolvedStep c₀) (step := IpEvolvedMove c₀) IpEvolvedStep.move
    ipEvolvedStart_alike IpEvolvedStep.beside allowed part st

theorem ipNativeEvolved_runs_iff (allowed : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Allowed log)
    (part : log = pre ++ post) (st : IpEvolvedState) :
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ pre st ↔ IpNativeEvolvedMoves c₀ e4₀ g4 g6 six₀ pre st :=
  runs_prefix_iff (strong := IpNativeEvolvedStep c₀) (step := NativeExpire4Over (IpEvolvedMove c₀) c₀)
    NativeExpire4Over.weaker ipEvolvedStart_alike NativeExpire4Over.beside allowed part st

theorem ipEvolved_finished_iff (allowed : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Allowed log) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Finished log ↔
      (∃ st, IpEvolvedMoves c₀ e4₀ g4 g6 six₀ log st ∧
        st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none) ∧
      ∀ pre e post st t, log = pre ++ e :: post → IpEvolvedMoves c₀ e4₀ g4 g6 six₀ pre st →
        ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue t := by
  refine and_congr (exists_congr fun st =>
    and_congr_left' (ipEvolved_runs_iff allowed (List.append_nil log).symm st)) ?_
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun st =>
    forall_congr' fun _ => forall_congr' fun part => imp_congr_left (ipEvolved_runs_iff allowed part st)

theorem ipNativeEvolved_finished_iff (allowed : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Allowed log) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Finished log ↔
      (∃ st, IpNativeEvolvedMoves c₀ e4₀ g4 g6 six₀ log st ∧
        st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none) ∧
      ∀ pre e post st t, log = pre ++ e :: post → IpNativeEvolvedMoves c₀ e4₀ g4 g6 six₀ pre st →
        ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue t := by
  refine and_congr (exists_congr fun st =>
    and_congr_left' (ipNativeEvolved_runs_iff allowed (List.append_nil log).symm st)) ?_
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun st =>
    forall_congr' fun _ => forall_congr' fun part =>
      imp_congr_left (ipNativeEvolved_runs_iff allowed part st)

theorem ipEvolved_controlOnly_iff {b : Whole.Below}
    (allowed : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Allowed log) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).controlOnly log b ↔
      ∀ st, IpEvolvedMoves c₀ e4₀ g4 g6 six₀ log st → Whole.controlOnly (st.hostConfig c₀) [] b :=
  forall_congr' fun st => imp_congr_left (ipEvolved_runs_iff allowed (List.append_nil log).symm st)

theorem ipNativeEvolved_controlOnly_iff {b : Whole.Below}
    (allowed : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).Allowed log) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).controlOnly log b ↔
      ∀ st, IpNativeEvolvedMoves c₀ e4₀ g4 g6 six₀ log st →
        Whole.controlOnly (st.hostConfig c₀) [] b :=
  forall_congr' fun st =>
    imp_congr_left (ipNativeEvolved_runs_iff allowed (List.append_nil log).symm st)

end StackGlue.Poll
