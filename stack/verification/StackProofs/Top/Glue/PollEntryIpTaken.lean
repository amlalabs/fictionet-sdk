import StackProofs.Top.Glue.PollEntryIpEvolvedState
import IpLayer.Top.Form.Taken

/-! The RFC host for one step with an address the host only takes in.

Under `any_ip` a host takes in a unicast address it does not hold when that address's longest
live static route names an address it does hold. For the one step that deals with such an
address, it counts as the host's own, as `hostConfigWithStatic` lets a static route's router
count as the default router. An ICMPv6 error about a packet to it goes from an address the
host holds (RFC 4443 2.2 (b)), so there the host is read as it is. With nothing taken in
every rule here is the one there is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

theorem hostConfigWithStatic_timeout (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (k : Key) :
    FictionetSpec.Ip.Host.timeout (hostConfigWithStatic cfg sg4 sg6) k =
      FictionetSpec.Ip.Host.timeout cfg k := by
  cases k <;> rfl

theorem hostConfigTaking_none (cfg : HostConfig) : hostConfigTaking cfg {} = cfg := by
  simp [hostConfigTaking, TakenAddress.names4, TakenAddress.names6]

theorem hostConfigTaking_timeout (cfg : HostConfig) (taken : TakenAddress) (k : Key) :
    FictionetSpec.Ip.Host.timeout (hostConfigTaking cfg taken) k =
      FictionetSpec.Ip.Host.timeout cfg k := by
  cases k <;> rfl

open IpLayerTop.IpEvolvedState in
/-- The host's own reading takes in the same IPv4 addresses. -/
theorem _root_.IpLayerTop.IpEvolvedState.takes4_view {st : IpEvolvedState} {view : IpAdmissionView}
    (anyIp : view.config.any_ip = st.anyIp) (addresses : view.addresses4 = st.addrs4)
    (routes : view.routes4 = st.routes4) (address : U32) :
    st.takes4 view.stored address = view.takes4 address := by
  unfold takes4 IpAdmissionView.takes4
  rw [anyIp, routes, ← addresses]
  rfl

open IpLayerTop.IpEvolvedState in
theorem _root_.IpLayerTop.IpEvolvedState.takes6_view {st : IpEvolvedState} {view : IpAdmissionView}
    (anyIp : view.config.any_ip = st.anyIp)
    (addresses : st.q.six.held = view.addresses6.map cidr6Of)
    (routes : view.routes6 = st.routes6) (address : U128) :
    (view.holds6 address || st.takes6 view.stored address) = view.sends6 address := by
  have fits (a : U128) : a.val < 256 ^ 16 := by have := u128_lt a; norm_num at *; omega
  have names (router : U128) : (st.q.six.held.any fun held => held.1 == natBytes 16 router.val) =
      view.holds6 router := by
    rw [addresses, List.any_map]
    unfold IpAdmissionView.holds6
    congr 1
    funext cidr
    have key : natBytes 16 cidr.address.val = natBytes 16 router.val ↔ cidr.address = router :=
      ⟨fun h => UScalar.eq_of_val_eq (natBytes_inj 16 _ _ (fits _) (fits _) h), fun h => by rw [h]⟩
    show (natBytes 16 cidr.address.val == natBytes 16 router.val) = decide (cidr.address = router)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact key
  unfold takes6 IpAdmissionView.sends6
  rw [anyIp, routes]
  simp only [names]

theorem errorAddresses6_self (cfg : HostConfig) : errorAddresses6 cfg cfg = nodeAddresses cfg := by
  have same : (fun a : BitVec 128 => cfg.anycast6 (natBytes 16 a.toNat) = true ∨
      (cfg.own6 (natBytes 16 a.toNat) = true ∧ cfg.own6 (natBytes 16 a.toNat) = false)) =
      fun a => cfg.anycast6 (natBytes 16 a.toNat) = true := by
    funext a
    cases cfg.own6 (natBytes 16 a.toNat) <;> simp
  unfold errorAddresses6
  rw [same]
  rfl

theorem reject6From_self {cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat}
    {p : List UInt8} {group : Bool} {e : Ipv6Error} {owe : Option StackBoundary.Frame} :
    Reject6From cfg cfg ch now past p group e owe ↔ Whole.Reject6 cfg ch now past p group e owe :=
  Iff.rfl

theorem handBack6From_self {cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat}
    {p : List UInt8} {group : Bool} {why : Whole.HandBack} {owe : Option StackBoundary.Frame} :
    HandBack6From cfg cfg ch now past p group why owe ↔
      Whole.HandBack6 cfg ch now past p group why owe := by
  unfold HandBack6From
  rw [errorAddresses6_self]
  exact Iff.rfl

/-- With nothing taken in it is the step there is. -/
theorem takenStep_self {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State}
    {ev : Whole.Ev} : TakenStep cfg cfg ch q ev q' ↔ Whole.Step cfg ch q ev q' := by
  cases ev with
  | handBack6 _ _ _ _ _ =>
    unfold TakenStep
    simp only [handBack6From_self]
    exact Iff.rfl
  | _ => exact Iff.rfl

theorem _root_.IpLayerTop.IpEvolvedState.controlOnlyAt_held {c₀ : Config} {st : IpEvolvedState} {t : Nat}
    {b : Whole.Below} (control : Whole.controlOnly (st.hostConfig c₀) [] b) :
    st.ControlOnlyAt c₀ t b :=
  ⟨none, (fun _ none => by cases none), by rw [hostConfigTaking_none]; exact control⟩

open IpLayerTop.IpEvolvedState in
/-- With `any_ip` off it is what it was: a control message for the configured host. -/
theorem _root_.IpLayerTop.IpEvolvedState.controlOnlyAt_off {c₀ : Config} {st : IpEvolvedState} {t : Nat}
    {b : Whole.Below} (off : st.anyIp = false) :
    st.ControlOnlyAt c₀ t b ↔ Whole.controlOnly (st.hostConfig c₀) [] b := by
  refine ⟨fun ⟨address, takes, control⟩ => ?_, controlOnlyAt_held⟩
  cases address with
  | none => rwa [hostConfigTaking_none] at control
  | some d =>
    obtain ⟨_, _, taken⟩ := takes d rfl
    simp [takes6, off] at taken

#print axioms IpEvolvedState.controlOnlyAt_off
#print axioms hostConfigTaking_none
#print axioms IpEvolvedState.takes4_view
#print axioms IpEvolvedState.takes6_view
#print axioms takenStep_self

end StackGlue.Poll
