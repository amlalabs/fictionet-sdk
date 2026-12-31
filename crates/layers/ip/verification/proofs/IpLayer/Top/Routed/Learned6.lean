import IpLayer.Lemmas.V6.Icmp.EchoLearn
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.Frame

/-! # An IPv6 estimate changes without changing any route -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerPathReport IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

theorem RoutedAt.learned6 (at_ : RoutedAt mem c₀ h s st)
    {out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {paths : HostPaths}
    (learned : Learned6 mem s.host st.q out paths) :
    RoutedAt mem c₀ h { s with host := out } { st with q := { st.q with paths } } := by
  obtain ⟨frame, same, shape, cache⟩ := learned
  generalize out.pmtu6 = table, out.has_pmtu6 = flag at frame
  generalize paths.paths = estimates at same
  rw [at_.inv.cfgEq] at shape cache
  subst frame same
  refine { at_ with inv := ?_ }
  refine routedInv_frame at_.inv [.pmtu6, .hasPmtu6] [.paths]
    (by ip_frame_same) (by ip_frame_same) ?_
  routed_frame_rest
  case paths => exact { at_.inv.paths with learned := shape }
  case pmtu => exact cache

end IpLayerTop
