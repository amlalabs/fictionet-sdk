import StackProofs.Top.Glue.PollEntryIpApply6
import StackProofs.Top.Glue.PollEntryIpReconfigView

/-! The owed messages the native address or router change keeps are those the rule keeps:
both check them against one reading of the host, with `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip IpLayerSix IpLayerHost
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The reading of the returned host is the rule's, for the check of an IPv6 message. -/
theorem Apply6StaticTruncPost.recheck_view
    {s s' : StackDriven.IpState im} {six : Configured6} {now : U64} {r6 : List routes.Route6}
    {fs : List StackBoundary.Frame}
    (post : Apply6StaticTruncPost { s with host := { s.host with six := six } } now r6 fs s')
    {c₀ : Config} {st : IpEvolvedState} (any : s.host.config.any_ip = st.anyIp)
    (routes : r6 = st.tried6) (stored : s.host.now.val = st.q.aged) (clock : U64) :
    (ipAdmissionView s'.host).recheck .V6 clock =
      (st.reconfigView c₀ ⟨installedAssigned6 s six, configuredCidrs six, duplicateCidrs six⟩ (gatewayOf six)).recheck .V6 clock := by
  obtain ⟨addresses, read, _, _, held⟩ := post.addresses
  have same : addresses = s'.host.v6.to_slice := Result.ok_injective read.symm
  subst same
  have config : s'.host.config = { s.host.config with gateway6 := gatewayOf six } := by rw [post.shape]
  have table : triedRoutes6 s' = r6 := by
    rw [← post.routes]; unfold triedRoutes6 liveRoutes6; rw [post.shape]
  have now' : s'.host.now = s.host.now := by rw [post.shape]
  refine IpAdmissionView.recheck_six_congr ?_ ?_ ?_ ?_ ?_ clock
  · show s'.host.config.any_ip = st.anyIp
    rw [config]; exact any
  · show s'.host.config.gateway6 = gatewayOf six
    rw [config]
  · rw [Array.val_to_slice] at held
    show (⟨_, _, _⟩ : Addresses6) = ⟨_, _, _⟩
    simp only [Addresses6.mk.injEq]
    exact ⟨held, congrArg (configuredCidrs ·.host.six) post.shape,
      congrArg (duplicateCidrs ·.host.six) post.shape⟩
  · exact table.trans routes
  · refine UScalar.eq_of_val_eq ?_
    show s'.host.now.val = (BitVec.ofNat 64 st.q.aged).toNat
    rw [now', ← stored, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt s.host.now.bv.isLt).symm

#print axioms Apply6StaticTruncPost.recheck_view

end StackGlue.Poll
