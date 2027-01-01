import IpLayer.Top.Routed.Frame
import IpLayer.Top.Routed.ReasonedRun
import IpLayer.Top.Settings.CallsAt

/-! # Whether an IPv4 address is being acquired -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerId4
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- **The program says whether an IPv4 address is being acquired.** -/
theorem CallsAt.set_acquiring4 (here : CallsAt mem c₀ limits h k s st) (acquiring : Bool) :
    let st' := { st with q := { st.q with acquiring4 := acquiring } }
    ∃ s', Ip.set_acquiring4 mem s acquiring = ok s' ∧
      ReasonedRun c₀ st k.ids [.evolved (.normal (.setAcquiring4 acquiring))] st' k.ids ∧
      CallsAt mem c₀ limits h { k with offered := none } s' st' := by
  refine ⟨{ s with host := { s.host with acquiring4 := if acquiring then .OnLink else .No } }, by cases acquiring <;> rfl,
    .one ⟨⟨IpEvolvedStep.normal (by not_sets_host) _ id rfl, IpEvolvedEv.noEnd4 rfl⟩, trivial, .of_no_more le_rfl⟩ (.still rfl),
    { here with
      at_ := { here.at_ with
        inv := routedInv_frame here.at_.inv [.acquiring4] [.acquiring4] (by ip_frame_same) (by ip_frame_same) (by
          routed_frame_rest
          case base.acquiring4 => cases acquiring <;> rfl) }
      offered := nofun, reports := here.reports.kept rfl }⟩

end IpLayerTop
