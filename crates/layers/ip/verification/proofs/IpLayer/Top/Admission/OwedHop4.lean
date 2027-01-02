import IpLayer.Lemmas.Host.BroadcastHop4
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Form.Taken
import IpLayer.Top.Routes.Ordered4
import IpLayer.Top.Runs.Learned4

/-! # The next hop of a message the host owes over IPv4

The rules send a message to a first hop of its own path. There is one: the next hop that the host reads from its addresses, its
routes and its default router, or, off the link, a router that Redirects named in its place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The next hop at `clock` of an IPv4 datagram to `dst` from the address `src` that the host holds, with no Redirect in force. -/
def IpEvolvedState.hop4 (c₀ : Config) (st : IpEvolvedState) (clock : U64) (src dst : U32) (tos : U8) : Option U32 :=
  hop4WithStatic { c₀ with gateway4 := st.gateway4 } st.addrs4 none (selectRoute4 st.tried4 dst clock) src dst tos

/-- The router that the routes give for `dst` at `clock`, or the default one. -/
def IpEvolvedState.router4 (st : IpEvolvedState) (clock : U64) (dst : U32) : Option U32 :=
  (selectRoute4 st.tried4 dst clock).or (if st.gateway4 = 0#u32 then none else some st.gateway4)

/-- `hop` is the next hop at `clock` of such a datagram: with no Redirect, or by Redirects that `came`, the
last to no group. -/
def IpEvolvedState.GoesBy4 (c₀ : Config) (st : IpEvolvedState) (came : List Whole.Below) (clock : U64) (src dst : U32) (tos : U8)
    (hop : List UInt8) : Prop :=
  (∃ next, st.hop4 c₀ clock src dst tos = some next ∧ hop = natBytes 4 next.val) ∨
    direct4 (hostOf { c₀ with gateway4 := st.gateway4 } st.addrs4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) =
        false ∧ (hop.headD 0).toNat / 16 ≠ 14 ∧
      ∃ router, st.router4 clock dst = some router ∧
        Relation.TransGen (Redirected4 came (natBytes 4 dst.val)) (natBytes 4 router.val) hop

theorem IpEvolvedState.GoesBy4.mono {c₀ : Config} {st : IpEvolvedState} {came more : List Whole.Below} {clock : U64}
    {src dst : U32} {tos : U8} {hop : List UInt8} (goes : st.GoesBy4 c₀ came clock src dst tos hop) (sub : came ⊆ more) :
    st.GoesBy4 c₀ more clock src dst tos hop :=
  goes.imp_right fun ⟨far, single, router, is, chain⟩ =>
    ⟨far, single, router, is, Relation.TransGen.mono (r := Redirected4 came _) (fun _ _ said => said.mono sub) _ _ chain⟩

/-- The default router of the rules is the host's, and each IPv4 route learned is from Redirects that `came`. -/
structure Routes4From (came : List Whole.Below) (st : IpEvolvedState) : Prop where
  gateway : st.q.gateway4 = RfcFormIpReading.ipGateway4 st.gateway4
  learned : Learned4 came st.q.paths

variable {c₀ : Config} {st : IpEvolvedState} {address : TakenAddress} {came : List Whole.Below} {clock : U64}
  {src dst : U32} {tos : U8} {hop : List UInt8}

/-- **A first hop of a datagram that is neither from the address the host takes in nor to it
is as `IpEvolvedState.GoesBy4` says.** -/
theorem OrderedFirstHopWithStatic.goesBy4
    (first : OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) address) st.tried4 st.tried6 st.q.paths
      clock.val (PathKey.v4 src.val dst.val tos.val) hop)
    (routes : Routes4From came st)
    (own : address.names4 (natBytes 4 src.val) = false) (away : address.names4 (natBytes 4 dst.val) = false) :
    st.GoesBy4 c₀ came clock src dst tos hop := by
  have near : direct4 (hostConfigTaking (st.hostConfig c₀) address) (natBytes 4 src.val)
      (natBytes 4 dst.val) = direct4 (hostOf { c₀ with gateway4 := st.gateway4 } st.addrs4 ⟨[], [], []⟩ [] [])
        (natBytes 4 src.val) (natBytes 4 dst.val) := by
    unfold direct4 connected4 sameNet4
    simp only [hostConfigTaking, own, away, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have router {gateway : U32} (far : direct4 (hostOf { c₀ with gateway4 := st.gateway4 } st.addrs4 ⟨[], [], []⟩ [] [])
        (natBytes 4 src.val) (natBytes 4 dst.val) = false)
      (legal : LinkBroadcastLegal (hostConfigTaking (st.hostConfig c₀) address)
        (PathKey.v4 src.val dst.val tos.val) (natBytes 4 gateway.val))
      (chosen : (selectRoute4 st.tried4 dst clock).getD st.gateway4 = gateway)
      (set_ : selectRoute4 st.tried4 dst clock = none → gateway ≠ 0#u32) :
      ∃ next, st.hop4 c₀ clock src dst tos = some next ∧ natBytes 4 gateway.val = natBytes 4 next.val := by
    have open_ := not_bcastHop4_of_legal { c₀ with gateway4 := st.gateway4 } st.addrs4 ⟨[], [], []⟩ [] []
      (PathKey.v4 src.val dst.val tos.val) rfl far gateway legal
    refine ⟨gateway, ?_, rfl⟩
    unfold IpEvolvedState.hop4 hop4WithStatic
    rw [far]
    change (match selectRoute4 st.tried4 dst clock with
      | none => if st.gateway4 = 0#u32 then none else gatewayHop4 st.addrs4 st.gateway4
      | some gateway => gatewayHop4 st.addrs4 gateway) = some gateway
    cases selected : selectRoute4 st.tried4 dst clock with
    | none =>
      obtain rfl : st.gateway4 = gateway := by rwa [selected] at chosen
      exact (ite_eq_right (set_ selected)).trans (ite_eq_right (by simp [open_]))
    | some _ => rw [selected] at chosen; cases chosen; exact ite_eq_right (by simpa using open_)
  have ordered := selectRoute4_ordered st.tried4 dst clock
  cases first with
  | onLink here => exact .inl ⟨_, ite_eq_left (near.symm.trans here), rfl⟩
  | cached entry far found stands =>
    have key := by simpa using List.find?_some found
    have member := List.mem_of_find?_eq_some found
    have four : entry.key.ipv6 = false := by rw [key]
    obtain ⟨single, own, instead, chain⟩ := routes.learned entry member four
    refine .inr ⟨near.symm.trans far, single, ?_⟩
    rw [key] at chain
    obtain ⟨sg4, _, chosen, by_⟩ := stands
    rw [ite_eq_right (by simp [four])] at chosen
    replace by_ := by_ own instead
    rw [key, addr4_natBytes] at chosen
    rw [four] at by_
    have selected := ordered.unique chosen
    cases sg4 with
    | some gateway =>
      obtain rfl : own = natBytes 4 gateway.val := by simpa [defaultGateways, hostConfigWithStatic] using by_
      exact ⟨gateway, by rw [IpEvolvedState.router4, selected]; rfl, chain⟩
    | none =>
      replace by_ : own ∈ st.q.gateway4.toList := by_
      rw [routes.gateway, RfcFormIpReading.ipGateway4] at by_
      split at by_
      · cases by_
      · rename_i set_
        cases List.mem_singleton.mp by_
        exact ⟨st.gateway4, by rw [IpEvolvedState.router4, selected, ite_eq_right set_]; rfl, chain⟩
  | static4 gateway _ far _ matched legal =>
    rw [addr4_natBytes] at matched
    have selected := ordered.unique matched
    exact .inl (router (near.symm.trans far) legal (by rw [selected]; rfl) (by simp [selected]))
  | static6 _ six => cases six
  | byDefault _ far _ none_ listed _ legal =>
    replace none_ : OrderedRoute4Match st.tried4 (addr4 (natBytes 4 dst.val)) clock.val none := none_
    rw [addr4_natBytes] at none_
    have selected := ordered.unique none_
    replace listed : hop ∈ st.q.gateway4.toList := listed
    rw [routes.gateway, RfcFormIpReading.ipGateway4] at listed
    split at listed
    · cases listed
    · cases List.mem_singleton.mp listed
      exact .inl (router (near.symm.trans far) legal (by rw [selected]; rfl) fun _ => by assumption)

/-- A message to a group goes to the group. -/
theorem OrderedFirstHopWithStatic.group4 {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6} {paths : HostPaths}
    {now : Nat} {bytes hop : List UInt8} (first : OrderedFirstHopWithStatic cfg r4 r6 paths now (Whole.key4 bytes) hop)
    (long : 20 ≤ bytes.length) (group : v4Dst bytes / 2 ^ 28 = 14) : hop = natBytes 4 (v4Dst bytes) := by
  rw [key4_words long] at first
  rw [← wireDestination4_val] at group ⊢
  have near (source : List UInt8) : direct4 cfg source (natBytes 4 (wireDestination4 bytes).val) = true := by
    simp [direct4, (IpLayerV4.multicast4_natBytes _).2 group]
  cases first with
  | onLink => rfl
  | static6 _ six => cases six
  | cached _ far | static4 _ _ far | byDefault _ far => exact (Bool.false_ne_true (far.symm.trans (near _))).elim

end IpLayerTop
