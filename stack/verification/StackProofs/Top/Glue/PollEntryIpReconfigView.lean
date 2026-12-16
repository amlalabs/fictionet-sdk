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

/-- With `any_ip` off it is the old check, from the addresses held. -/
theorem IpAdmissionView.recheck_six_off {view : IpAdmissionView} (off : view.config.any_ip = false)
    (clock : U64) :
    view.recheck .V6 clock =
      revalidate_frame6_static view.config.gateway6 view.addresses6 view.routes6 clock := by
  funext frame
  simp only [recheck, recheck6, revalidate_frame6_static, admits6, sends6, holds6, hop6, off,
    Bool.false_and, Bool.or_false, wireSource6, wireDestination6]
  by_cases four : frame.nextHop.length = 4
  · rw [ite_eq_left four, ite_eq_left four]
  rw [ite_eq_right four, ite_eq_right four]
  split_ifs with whole packet source packet source
  · rfl
  · exact absurd whole.2.2 source
  · exact absurd ⟨whole.1, whole.2.1⟩ packet
  · exact absurd ⟨packet.1, packet.2, source⟩ whole
  · rfl
  · rfl

/-- The same for the reading of a change of the IPv6 addresses or router. -/
theorem IpEvolvedState.reconfigView_off {c₀ : Config} {st : IpEvolvedState} {addrs6 : List Cidr6}
    {gateway6 : U128} (off : st.anyIp = false) (clock : U64) :
    (st.reconfigView c₀ addrs6 gateway6).recheck .V6 clock =
      revalidate_frame6_static gateway6 addrs6 st.routes6 clock :=
  IpAdmissionView.recheck_six_off off clock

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
#print axioms IpAdmissionView.recheck_six_off
#print axioms IpEvolvedState.reconfigView_off
#print axioms IpAdmissionView.recheck_six_keeps

end StackGlue.Poll
