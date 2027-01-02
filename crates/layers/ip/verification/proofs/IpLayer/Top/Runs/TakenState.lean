import IpLayer.Top.Admission.Takes
import IpLayer.Top.Form.EvolvedStep
import IpLayer.Top.Form.TakenSelf

/-! The RFC host for one step with an address the host only takes in.

Under `any_ip` a host takes in a unicast address it does not hold when that address's longest
live static route names an address it does hold. For the one step that deals with such an
address, it counts as the host's own, as `hostConfigWithStatic` lets a static route's router
count as the default router. An ICMPv6 error about a packet to it goes from an address the
host holds (RFC 4443 2.2 (b)), so there the host is read as it is. With nothing taken in
every rule here is the one there is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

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

open IpEvolvedState in
/-- The host's own reading takes in the same IPv4 addresses. -/
theorem IpEvolvedState.takes4_view {st : IpEvolvedState} {view : IpAdmissionView}
    (anyIp : view.config.any_ip = st.anyIp) (addresses : view.addresses4 = st.addrs4)
    (routes : view.tried4 = st.tried4) (address : U32) :
    st.takes4 view.stored address = view.takes4 address := by
  unfold takes4 IpAdmissionView.takes4
  rw [anyIp, routes, ← addresses]
  rfl

open IpEvolvedState in
/-- And the same IPv6 addresses. -/
theorem IpEvolvedState.takes6_view {st : IpEvolvedState} {view : IpAdmissionView}
    (anyIp : view.config.any_ip = st.anyIp)
    (addresses : st.q.six.held = view.addresses6.held.map cidr6Of)
    (dups : ∀ a : U128, (st.q.six.configured.any fun e => decide (e.cidr.1 = natBytes 16 a.val) && e.duplicate) =
      view.addresses6.duplicates.any fun d => decide (d = a))
    (routes : view.tried6 = st.tried6) (address : U128) :
    st.takes6 view.stored address = view.takes6 address := by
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
  unfold takes6 IpAdmissionView.takes6
  rw [anyIp, routes, dups address]
  simp only [names]

/-- Such a step is one of the form, with the settings of the moment. -/
theorem IpEvolvedStep.of_taken {c₀ : Config} {st : IpEvolvedState} {ev : Whole.Ev} (quiet : ¬ ev.SetsHost)
    (q' : Whole.State) (ordinary : ¬ ev.Reconfig)
    (step : TakenStep (st.hostConfig c₀) (st.hostConfig c₀) ipChoices st.q ev q') :
    IpEvolvedStep c₀ st (.normal ev) (st.after ev q') := by
  have kept := takenStep_six step
  exact ⟨⟨quiet, q', .of_host (.of_taken trivial ordinary step), rfl⟩, kept⟩

theorem IpEvolvedState.controlOnlyAt_held {c₀ : Config} {st : IpEvolvedState} {t : Nat}
    {b : Whole.Below} (control : Whole.controlOnly (st.hostConfig c₀) [] b) :
    st.ControlOnlyAt c₀ t b :=
  ⟨none, none, (fun _ no => by cases no), (fun _ no => by cases no), by rw [hostConfigTaking_none]; exact control⟩

open IpEvolvedState in
/-- With `any_ip` off it is what it was: a control message for the configured host. -/
theorem IpEvolvedState.controlOnlyAt_off {c₀ : Config} {st : IpEvolvedState} {t : Nat}
    {b : Whole.Below} (off : st.anyIp = false) :
    st.ControlOnlyAt c₀ t b ↔ Whole.controlOnly (st.hostConfig c₀) [] b := by
  refine ⟨fun ⟨four, six, takes4_, takes6_, control⟩ => ?_, controlOnlyAt_held⟩
  cases four with
  | some d =>
    obtain ⟨_, _, taken⟩ := takes4_ d rfl
    simp [takes4, off] at taken
  | none =>
    cases six with
    | none => rwa [hostConfigTaking_none] at control
    | some d =>
      obtain ⟨_, _, taken⟩ := takes6_ d rfl
      simp [takes6, off] at taken

/-- Of an IPv4 datagram it reads the IPv4 addresses and routes of the state, and no more. -/
theorem IpEvolvedState.controlOnlyAt_ipv4 {c₀ : Config} {st st' : IpEvolvedState} {t : Nat}
    {p : List UInt8} {link} (anyIp : st'.anyIp = st.anyIp)
    (addresses : st'.addrs4 = st.addrs4) (routes : st'.tried4 = st.tried4)
    (control : st.ControlOnlyAt c₀ t (.input (.ipv4 p link))) :
    st'.ControlOnlyAt c₀ t (.input (.ipv4 p link)) := by
  obtain ⟨four, _, takes, _, whole, icmp, long, valid, echo, own⟩ := control
  refine ⟨four, none, fun d named => ?_, (fun _ no => by cases no), whole, icmp, long, valid, echo, ?_⟩
  · obtain ⟨clock, atTime, taken⟩ := takes d named
    refine ⟨clock, atTime, ?_⟩
    unfold IpEvolvedState.takes4 at taken ⊢
    rw [anyIp, addresses, routes]
    exact taken
  · have same : (st'.hostConfig c₀).local4 = (st.hostConfig c₀).local4 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [addresses]
      rfl
    unfold hostConfigTaking at own ⊢
    dsimp only at own ⊢
    rw [same]
    exact own

/-- An IPv4 datagram that may wait carries an Echo Request. -/
theorem IpEvolvedState.ControlOnlyAt.isEcho4 {c₀ : Config} {st : IpEvolvedState} {t : Nat} {p : List UInt8} {link}
    (control : st.ControlOnlyAt c₀ t (.input (.ipv4 p link))) : byteAt (payload4 p) 0 = 8 :=
  let ⟨_, _, _, _, _, _, _, _, echo, _⟩ := control
  echo

end IpLayerTop
