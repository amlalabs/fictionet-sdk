import IpLayer.Top.Admission.NextHop4
import StackProofs.Top.Glue.PollEntryIpEvolvedState
import StackProofs.Top.Glue.PollAnyIpSend
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop

/-! An IPv4 source the host sends from though it only takes it in.

Under `any_ip` the host sends from an address it does not hold when its route names one it
holds, and the address is no broadcast address of the host's networks (RFC 1122 3.2.1.3 (d),
(e)). For that one send it counts as the host's own: `senderAddress4` is the address taken in
with it, `{}` for every other source, and `senderHop4` is the next hop from it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The host sends from `src` at the clock `clock`, and only takes it in. -/
def takenSender4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (clock : U64) (src : U32) : Bool :=
  (c.any_ip && unicastSource4 src &&
      (selectRoute4 r4 src clock).any fun router => e4.any fun cidr => decide (cidr.address = router)) &&
    !(e4.any fun cidr => decide (cidr.address = src)) && !bcast4 e4 src

/-- The source of a send to `dst` as an address taken in: none when the host holds it or does
not send from it. -/
def senderAddress4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (clock : U64) (src dst : U32) :
    TakenAddress :=
  if takenSender4 c e4 r4 clock src then { v4 := some src, connected := takenDirect4 e4 src dst } else {}

/-- The next hop of a send from any source, with the static route `selected` for `dst`. -/
def senderHop4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (router : U32) (redir : Option (U32 × U32 × U8 × U32)) (clock : U64) (selected : Option U32) (src dst : U32) (tos : U8) :
    Option U32 :=
  if takenSender4 c e4 r4 clock src && takenDirect4 e4 src dst then some dst
  else hop4Routed c e4 router redir selected src dst tos

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {g4 : List U32} {g6 : List U128} {redir : Option (U32 × U32 × U8 × U32)} {clock : U64}
  {selected : Option U32} {router src dst : U32} {tos : U8}

private theorem natBytes4_eq {a b : U32} : natBytes 4 a.val = natBytes 4 b.val ↔ a = b :=
  ⟨fun h => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h), fun h => by rw [h]⟩

/-- What the host holds, it does not only take in. -/
theorem takenSender4_of_held (held : e4.any (fun e => e.address == src) = true) :
    takenSender4 c e4 r4 clock src = false := by
  have same : (e4.any fun cidr => decide (cidr.address = src)) = true := by
    rw [← held]; exact List.any_congr rfl fun e => by by_cases h : e.address = src <;> simp [h]
  simp [takenSender4, same]

/-- Nothing is taken in without a static route. -/
theorem takenSender4_nil : takenSender4 c e4 [] clock src = false := by
  simp [takenSender4, selectRoute4_nil]

/-- An address of `0/8` is never taken in. -/
theorem takenSender4_of_zero (zero : src.val / 2 ^ 24 = 0) : takenSender4 c e4 r4 clock src = false := by
  have no : unicastSource4 src = false := by unfold unicastSource4; rw [zero]; rfl
  simp [takenSender4, no]

theorem senderAddress4_of_no (no : takenSender4 c e4 r4 clock src = false) :
    senderAddress4 c e4 r4 clock src dst = {} := by simp [senderAddress4, no]

theorem senderHop4_of_no (no : takenSender4 c e4 r4 clock src = false) :
    senderHop4 c e4 r4 router redir clock selected src dst tos = hop4Routed c e4 router redir selected src dst tos := by
  simp [senderHop4, no]

structure TakenSender4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (clock : U64) (src : U32) :
    Prop where
  anyIp : c.any_ip = true
  unicast : unicastSource4 src = true
  routed : (selectRoute4 r4 src clock).any (fun router => e4.any fun cidr => decide (cidr.address = router)) = true
  notHeld : (e4.any fun cidr => decide (cidr.address = src)) = false
  notBroadcast : bcast4 e4 src = false

theorem takenSender4_iff : takenSender4 c e4 r4 clock src = true ↔ TakenSender4 c e4 r4 clock src := by
  unfold takenSender4
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩

/-- The host as it is does not count the source among its own. -/
theorem TakenSender4.notLocal (taken : TakenSender4 c e4 r4 clock src) :
    (hostOf c e4 e6 g4 g6).local4 (natBytes 4 src.val) = false := by
  rw [hostOf_local4, List.any_eq_false]
  intro cidr inside same
  rw [beq_iff_eq, natBytes4_eq] at same
  exact List.any_eq_false.mp taken.notHeld cidr inside (decide_eq_true same.symm)

/-- From an address only taken in, itself and the host's networks are on-link. -/
theorem firstHop4_sender_near {paths : HostPaths} {hop : List UInt8}
    (near : (takenSender4 c e4 r4 clock src && takenDirect4 e4 src dst) = true) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
        (senderAddress4 c e4 r4 clock src dst)) paths
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔ hop = natBytes 4 dst.val := by
  obtain ⟨is, near⟩ := Bool.and_eq_true_iff.mp near
  simp only [senderAddress4, is, ↓reduceIte]
  set cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none
  have onLink := direct4_takingSource cfg (source := src) (destination := dst) (takenDirect4 e4 src dst)
  rw [near] at onLink ⊢
  have here : direct4 (hostConfigTaking cfg { v4 := some src, connected := true })
      (natBytes 4 src.val) (natBytes 4 dst.val) = true := by rw [onLink]; simp
  constructor
  · intro first
    cases first with
    | onLink _ => rfl
    | cached _ remote => exact absurd (here.symm.trans remote) (by simp)
    | byDefault _ remote => exact absurd (here.symm.trans remote) (by simp)
  · rintro rfl
    exact .onLink here

/-- Every other send has the first hops it has from an address the host holds. -/
theorem firstHop4_sender_far {paths : HostPaths} {hop : List UInt8}
    (far : (takenSender4 c e4 r4 clock src && takenDirect4 e4 src dst) = false) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
        (senderAddress4 c e4 r4 clock src dst)) paths
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none) paths
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  cases is : takenSender4 c e4 r4 clock src with
  | false => rw [senderAddress4_of_no is, hostConfigTaking_none]
  | true =>
  rw [is, Bool.true_and] at far
  have taken := takenSender4_iff.mp is
  simp only [senderAddress4, is, ↓reduceIte]
  set cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none
  have onLink := direct4_takingSource cfg (source := src) (destination := dst) (takenDirect4 e4 src dst)
  rw [far] at onLink ⊢
  have other : src ≠ dst := by
    rintro rfl
    simp [takenDirect4, taken.notHeld] at far
  have notOwn : cfg.local4 (natBytes 4 src.val) = false :=
    taken.notLocal (e6 := e6) (g4 := g4) (g6 := g6)
  refine firstHop4_congr (cfg := cfg)
    (cfg' := hostConfigTaking cfg { v4 := some src, connected := false }) ?_ rfl rfl
  rw [onLink]
  unfold direct4 connected4
  rw [notOwn]
  simp [other]

/-- The first hop of a send at the host with its source among its own is the hop
`senderHop4`. `asIs` is the same for the host as it is, which its invariant gives. -/
theorem firstHop4_sender {paths : HostPaths} {hop : List UInt8}
    (asIs : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none) paths
        ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
      ∃ next, hop4Routed c e4 router redir selected src dst tos = some next ∧ hop = natBytes 4 next.val) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
        (senderAddress4 c e4 r4 clock src dst)) paths
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
    ∃ next, senderHop4 c e4 r4 router redir clock selected src dst tos = some next ∧ hop = natBytes 4 next.val := by
  unfold senderHop4
  cases near : takenSender4 c e4 r4 clock src && takenDirect4 e4 src dst with
  | true => simpa using firstHop4_sender_near near
  | false => simpa using (firstHop4_sender_far near).trans asIs

/-- The address is one the step may count as the host's own. -/
theorem senderAddress4_taking {c₀ : Config} {st : IpEvolvedState}
    (anyIp : st.anyIp = c.any_ip) (addresses : st.addrs4 = e4) (rows : st.tried4 = r4)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) :
    st.Taking c₀ clock (senderAddress4 c e4 r4 clock src dst) none := by
  cases is : takenSender4 c e4 r4 clock src with
  | false =>
    rw [senderAddress4_of_no is]
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | true =>
    have taken := takenSender4_iff.mp is
    refine ⟨fun address named => ?_, fun _ h => ?_, (fun _ _ h => nomatch h)⟩
    · simp only [senderAddress4, is, ↓reduceIte, Option.some.injEq] at named
      subst named
      refine ⟨?_, by rw [host]; exact taken.notLocal⟩
      unfold IpEvolvedState.takes4
      rw [anyIp, addresses, rows, taken.anyIp, taken.unicast, taken.routed]
      rfl
    · simp [senderAddress4, is] at h

/-- The order of the two overrides does not matter. -/
theorem hostConfigTaking_withStatic (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (taken : TakenAddress) :
    hostConfigWithStatic (hostConfigTaking cfg taken) sg4 sg6 =
      hostConfigTaking (hostConfigWithStatic cfg sg4 sg6) taken := rfl

#print axioms firstHop4_sender
#print axioms senderAddress4_taking

end StackGlue.Poll
