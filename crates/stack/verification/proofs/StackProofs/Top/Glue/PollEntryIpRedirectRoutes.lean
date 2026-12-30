import StackProofs.Top.Glue.PollEntryIpConfiguredState
import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import IpLayer.Top.Form.Commit

/-! The route entries a configuration leaves: those of the Redirect in force, and no other. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem mem_redirectRoutes {router : U32} {redirect : Option (U32 × U32 × U8 × U32)} {entry : RouteEntry}
    (member : entry ∈ redirectRoutes router redirect) :
    ∃ rs rd rt rg, redirect = some (rs, rd, rt, rg) ∧
      entry.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧ entry.gateway = natBytes 4 rg.val := by
  cases redirect with
  | none => simp [redirectRoutes] at member
  | some r =>
    simp only [redirectRoutes, Option.map_some, Option.toList_some, List.mem_singleton] at member
    subst member
    exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, rfl, rfl, rfl⟩

theorem redirectRoutes_ipv4 {router : U32} {redirect : Option (U32 × U32 × U8 × U32)} {entry : RouteEntry}
    (member : entry ∈ redirectRoutes router redirect) : entry.key.ipv6 = false := by
  obtain ⟨_, _, _, _, _, key, _⟩ := mem_redirectRoutes member
  rw [key]

#print axioms mem_redirectRoutes
#print axioms redirectRoutes_ipv4

end StackGlue.Poll
