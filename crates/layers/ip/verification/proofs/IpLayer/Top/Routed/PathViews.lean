import IpLayer.Top.Form.EvolvedStep
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.Frame

/-! # The routes that a datagram is sent on -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ c : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- Some of the routes are routes that the host may have, when the one of the Redirect in force is among them. -/
theorem RoutedPaths.filter {redirect : Option (U32 × U32 × U8 × U32)} {router : U32} {paths : HostPaths}
    (valid : RoutedPaths c redirect router paths) {keep : RouteEntry → Bool}
    (kept : ∀ rs rd rt rg, redirect = some (rs, rd, rt, rg) → keep ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩,
      natBytes 4 rg.val, some (natBytes 4 router.val)⟩ = true) :
    RoutedPaths c redirect router { paths with routes := paths.routes.filter keep } where
  failed := valid.failed
  learned := valid.learned
  entries6 := fun e inside => valid.entries6 e (List.mem_filter.mp inside).1
  entries4 := fun e inside => valid.entries4 e (List.mem_filter.mp inside).1
  inForce := fun rs rd rt rg is => by
    obtain ⟨is_, before, after, rows, first⟩ := List.find?_eq_some_iff_append.mp (valid.inForce rs rd rt rg is)
    refine List.find?_eq_some_iff_append.mpr ⟨is_, before.filter keep, after.filter keep, ?_, fun e inside =>
      first e (List.mem_filter.mp inside).1⟩
    simp [rows, kept rs rd rt rg is]

/-- The rules send an IPv4 datagram on the routes that are left when only the Redirect in force stays of the IPv4 ones. -/
theorem RoutedAt.viewed4 (at_ : RoutedAt mem c₀ h s st) :
    RoutedAt mem c₀ h s { st with q := { st.q with paths := routedWrap4PathView st.q.paths (redirOf s.host) } } :=
  { at_ with
    inv := routedInv_frame at_.inv [] [.paths] (by ip_frame_same) (by ip_frame_same) (by
      routed_frame_rest
      case paths => exact at_.inv.paths.filter fun _ _ _ _ is => by simp [is]
      case pmtu => exact at_.inv.pmtu)
    entries4 := fun some_ e inside => at_.entries4 some_ e (List.mem_filter.mp inside).1
    entries6 := fun some_ e inside => at_.entries6 some_ e (List.mem_filter.mp inside).1 }

/-- The rules send an IPv6 packet on no route of the cache. -/
theorem RoutedAt.viewed6 (at_ : RoutedAt mem c₀ h s st) :
    RoutedAt mem c₀ h s { st with q := { st.q with paths := routedWrap6PathView st.q.paths } } :=
  { at_ with
    inv := routedInv_frame at_.inv [] [.paths] (by ip_frame_same) (by ip_frame_same) (by
      routed_frame_rest
      case paths => exact at_.inv.paths.filter fun _ _ _ _ _ => rfl
      case pmtu => exact at_.inv.pmtu)
    entries4 := fun some_ e inside => at_.entries4 some_ e (List.mem_filter.mp inside).1
    entries6 := fun some_ e inside => at_.entries6 some_ e (List.mem_filter.mp inside).1 }

end IpLayerTop
