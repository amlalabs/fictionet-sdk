import StackProofs.Top.Glue.PollEntryIpEvolvedState
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static

/-! The reading an owed IPv6 message is checked against when the IPv6 addresses or the
IPv6 router of the host change, with `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The host as it reads with the IPv6 addresses `addrs6` and the IPv6 router `gateway6`,
all else as the state has it. The check of an IPv6 message reads no Redirect, so none is
named. -/
def IpEvolvedState.reconfigView (c₀ : Config) (st : IpEvolvedState) (addrs6 : List Cidr6)
    (gateway6 : U128) : IpAdmissionView where
  config := { st.settings c₀ with gateway4 := st.gateway4, gateway6 := gateway6 }
  addresses4 := st.addrs4
  addresses6 := addrs6
  routes4 := st.routes4
  routes6 := st.routes6
  redirect4 := none
  stored := ⟨BitVec.ofNat 64 st.q.aged⟩

/-- The check of an IPv6 message reads `any_ip`, the IPv6 router, addresses and routes, and
the stored clock, and nothing else. -/
theorem IpAdmissionView.recheck_six_congr {view other : IpAdmissionView}
    (any : view.config.any_ip = other.config.any_ip)
    (router : view.config.gateway6 = other.config.gateway6)
    (addresses : view.addresses6 = other.addresses6) (routes : view.routes6 = other.routes6)
    (stored : view.stored = other.stored) (clock : U64) :
    view.recheck .V6 clock = other.recheck .V6 clock := by
  funext frame
  have holds : view.holds6 = other.holds6 := by funext address; simp only [holds6, addresses]
  have admits : view.admits6 frame.bytes ↔ other.admits6 frame.bytes := by
    simp only [admits6, sends6, holds, any, routes, stored]
  have hop : view.hop6 clock frame.bytes = other.hop6 clock frame.bytes := by
    simp only [hop6, router, addresses, routes]
  simp only [recheck]
  split
  · rfl
  · refine Option.ext fun kept => ?_
    rw [recheck6_iff, recheck6_iff, admits, hop]

/-- A message the IPv6 check keeps has the octets and the Type of Service it had. -/
theorem IpAdmissionView.recheck_six_keeps {view : IpAdmissionView} {clock : U64}
    {frame kept : StackBoundary.Frame} (run : view.recheck .V6 clock frame = some kept) :
    kept.bytes = frame.bytes ∧ kept.tos = frame.tos := by
  simp only [recheck] at run
  split at run
  · cases run; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := (view.recheck6_iff clock frame kept).mp run
    exact ⟨rfl, rfl⟩

#print axioms IpAdmissionView.recheck_six_congr
#print axioms IpAdmissionView.recheck_six_keeps

end StackGlue.Poll
