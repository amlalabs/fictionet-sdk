import IpLayer.Lemmas.Host.BroadcastHop4
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Form.Taken
import IpLayer.Top.Routes.Ordered4

/-! # The next hop of a message the host owes over IPv4, with no Redirect in force

The rules send a message to a first hop of its own path. While the only IPv4 routes they learned go by the default
router there is one: the next hop the host reads from its addresses, its routes and its default router. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The next hop at `clock` of an IPv4 datagram from an address the host holds, with no Redirect in force. -/
def IpEvolvedState.hop4 (c₀ : Config) (st : IpEvolvedState) (clock : U64) (bytes : List UInt8) : Option U32 :=
  hop4WithStatic { c₀ with gateway4 := st.gateway4 } st.addrs4 none (selectRoute4 st.tried4 (wireDestination4 bytes) clock)
    (wireSource4 bytes) (wireDestination4 bytes) (wireTos4 bytes)

/-- The IPv4 routes learned go by the default router, and with static routes there is none. -/
structure DefaultRoutes4 (st : IpEvolvedState) : Prop where
  gateway : st.q.gateway4 = RfcFormIpReading.ipGateway4 st.gateway4
  learned : ∀ entry ∈ st.q.paths.routes, entry.key.ipv6 = false →
    st.routes4 = [] ∧ st.gateway4 ≠ 0#u32 ∧ entry.gateway = natBytes 4 st.gateway4.val

variable {c₀ : Config} {st : IpEvolvedState} {address : TakenAddress} {clock : U64} {bytes hop : List UInt8}

/-- **While no Redirect was taken, a first hop of a datagram that is neither from the address the host takes in nor to it
is `IpEvolvedState.hop4`.** -/
theorem OrderedFirstHopWithStatic.hop4
    (first : OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) address) st.tried4 st.tried6 st.q.paths
      clock.val (Whole.key4 bytes) hop)
    (long : 20 ≤ bytes.length) (routes : DefaultRoutes4 st)
    (own : address.names4 (natBytes 4 (wireSource4 bytes).val) = false)
    (away : address.names4 (natBytes 4 (wireDestination4 bytes).val) = false) :
    ∃ next, st.hop4 c₀ clock bytes = some next ∧ hop = natBytes 4 next.val := by
  rw [key4_words long] at first
  have near : direct4 (hostConfigTaking (st.hostConfig c₀) address) (natBytes 4 (wireSource4 bytes).val)
      (natBytes 4 (wireDestination4 bytes).val) = direct4 (hostOf { c₀ with gateway4 := st.gateway4 } st.addrs4 ⟨[], [], []⟩ [] [])
        (natBytes 4 (wireSource4 bytes).val) (natBytes 4 (wireDestination4 bytes).val) := by
    unfold direct4 connected4 sameNet4
    simp only [hostConfigTaking, own, away, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have router {gateway : U32} (far : direct4 (hostOf { c₀ with gateway4 := st.gateway4 } st.addrs4 ⟨[], [], []⟩ [] [])
        (natBytes 4 (wireSource4 bytes).val) (natBytes 4 (wireDestination4 bytes).val) = false)
      (legal : LinkBroadcastLegal (hostConfigTaking (st.hostConfig c₀) address) ⟨false, natBytes 4 (wireSource4 bytes).val,
        natBytes 4 (wireDestination4 bytes).val, (wireTos4 bytes).val⟩ (natBytes 4 gateway.val))
      (chosen : (selectRoute4 st.tried4 (wireDestination4 bytes) clock).getD st.gateway4 = gateway)
      (set_ : selectRoute4 st.tried4 (wireDestination4 bytes) clock = none → gateway ≠ 0#u32) :
      ∃ next, st.hop4 c₀ clock bytes = some next ∧ natBytes 4 gateway.val = natBytes 4 next.val := by
    have open_ := not_bcastHop4_of_legal { c₀ with gateway4 := st.gateway4 } st.addrs4 ⟨[], [], []⟩ [] []
      ⟨false, natBytes 4 (wireSource4 bytes).val, natBytes 4 (wireDestination4 bytes).val, (wireTos4 bytes).val⟩ rfl far gateway legal
    refine ⟨gateway, ?_, rfl⟩
    unfold IpEvolvedState.hop4 hop4WithStatic
    rw [far]
    change (match selectRoute4 st.tried4 (wireDestination4 bytes) clock with
      | none => if st.gateway4 = 0#u32 then none else gatewayHop4 st.addrs4 st.gateway4
      | some gateway => gatewayHop4 st.addrs4 gateway) = some gateway
    cases selected : selectRoute4 st.tried4 (wireDestination4 bytes) clock with
    | none =>
      obtain rfl : st.gateway4 = gateway := by rwa [selected] at chosen
      exact (ite_eq_right (set_ selected)).trans (ite_eq_right (by simp [open_]))
    | some _ => rw [selected] at chosen; cases chosen; exact ite_eq_right (by simpa using open_)
  have ordered := selectRoute4_ordered st.tried4 (wireDestination4 bytes) clock
  cases first with
  | onLink here => exact ⟨_, ite_eq_left (near.symm.trans here), rfl⟩
  | cached entry far found _ _ legal =>
    obtain ⟨empty, set_, same⟩ := routes.learned entry (List.mem_of_find?_eq_some found) (by
      have is := List.find?_some found
      simp at is
      rw [is])
    rw [same] at legal ⊢
    have none_ : selectRoute4 st.tried4 (wireDestination4 bytes) clock = none := by
      rw [IpEvolvedState.tried4, empty, triedOrder_nil]; rfl
    exact router (near.symm.trans far) legal (by rw [none_]; rfl) fun _ => set_
  | static4 gateway _ far _ matched legal =>
    rw [addr4_natBytes] at matched
    have selected := ordered.unique matched
    exact router (near.symm.trans far) legal (by rw [selected]; rfl) (by simp [selected])
  | static6 _ six => cases six
  | byDefault _ far _ none_ listed _ legal =>
    replace none_ : OrderedRoute4Match st.tried4 (addr4 (natBytes 4 (wireDestination4 bytes).val)) clock.val none := none_
    rw [addr4_natBytes] at none_
    have selected := ordered.unique none_
    replace listed : hop ∈ st.q.gateway4.toList := listed
    rw [routes.gateway, RfcFormIpReading.ipGateway4] at listed
    split at listed
    · cases listed
    · cases List.mem_singleton.mp listed
      exact router (near.symm.trans far) legal (by rw [selected]; rfl) fun _ => by assumption

end IpLayerTop
