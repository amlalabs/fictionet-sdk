import IpLayer.Top.Routed.StaticHop4
import IpLayer.Top.Runs.TakenState

/-! The IPv4 next hop from any source, with `any_ip` on or off, is the RFC first hop of the
host that counts the source as its own when it takes it in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The source as an address taken in: none when the host holds it or does not take it in.
It reaches itself and every address on a network of the host without a router. -/
def IpAdmissionView.takenFrom4 (view : IpAdmissionView) (source destination : U32) : TakenAddress :=
  if view.takes4 source && !view.holds4 source then
    { v4 := some source, connected := takenDirect4 view.addresses4 source destination }
  else {}

private theorem natBytes4_eq {a b : U32} : natBytes 4 a.val = natBytes 4 b.val ↔ a = b :=
  ⟨fun h => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h), fun h => by rw [h]⟩

/-- On-link from an address counted as the host's own: what was on-link before, all of it
with `connected`, and the address itself. -/
theorem direct4_takingSource (cfg : HostConfig) {source destination : U32} (connected : Bool) :
    direct4 (hostConfigTaking cfg { v4 := some source, connected }) (natBytes 4 source.val)
        (natBytes 4 destination.val) =
      (linkLocal4 (natBytes 4 source.val) || linkLocal4 (natBytes 4 destination.val) ||
        cfg.local4 (natBytes 4 destination.val) || limited4 (natBytes 4 destination.val) ||
        multicast4 (natBytes 4 destination.val) ||
        (connected || decide (source = destination) || broadcastTo4 cfg (natBytes 4 destination.val))) := by
  have word (x : U32) : be32 (natBytes 4 x.val) 0 = x.val := by
    unfold be32; rw [beNat_natBytes]; exact Nat.mod_eq_of_lt (by simpa using u32_lt x)
  have whole (x : U32) : Nat.land x.val (BitVec.allOnes 32).toNat = x.val := by
    change x.val &&& (2 ^ 32 - 1) = x.val
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by simpa using u32_lt x)
  have own : (hostConfigTaking cfg { v4 := some source, connected }).local4 (natBytes 4 source.val) = true := by
    simp [hostConfigTaking, TakenAddress.names4]
  have net : sameNet4 (hostConfigTaking cfg { v4 := some source, connected }) (natBytes 4 source.val)
      (natBytes 4 destination.val) = (connected || decide (source = destination)) := by
    have mask : (hostConfigTaking cfg { v4 := some source, connected }).masks4 (natBytes 4 source.val) =
        [if connected then 0#32 else BitVec.allOnes 32] := by
      simp [hostConfigTaking, TakenAddress.names4]
    unfold sameNet4
    rw [mask, List.any_cons, List.any_nil, Bool.or_false, word, word]
    cases connected with
    | true => simp [Nat.land]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, whole, Bool.false_or]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h => UScalar.eq_of_val_eq h.symm, fun h => by rw [h]⟩
  have held : (hostConfigTaking cfg { v4 := some source, connected }).local4 (natBytes 4 destination.val) =
      (cfg.local4 (natBytes 4 destination.val) || decide (source = destination)) := by
    show (_ || natBytes 4 destination.val == natBytes 4 source.val) = _
    rw [beq_eq_decide, decide_eq_decide.mpr (natBytes4_eq.trans eq_comm)]
  have broadcasts : broadcastTo4 (hostConfigTaking cfg { v4 := some source, connected })
      (natBytes 4 destination.val) = broadcastTo4 cfg (natBytes 4 destination.val) := rfl
  unfold direct4 connected4
  rw [own, net, held, broadcasts]
  cases decide (source = destination) <;> simp

/-- The first hop of an IPv4 path asks of the host only what is on-link, its routers and
which addresses are broadcasts. -/
theorem firstHop4_congr {cfg cfg' : HostConfig} {paths : HostPaths} {source destination : List UInt8}
    {tos : Nat} {hop : List UInt8}
    (onLink : direct4 cfg' source destination = direct4 cfg source destination)
    (routers : cfg'.gateways4 = cfg.gateways4) (broadcasts : cfg'.broadcast4 = cfg.broadcast4) :
    FirstHop cfg' paths ⟨false, source, destination, tos⟩ hop ↔
      FirstHop cfg paths ⟨false, source, destination, tos⟩ hop := by
  have one {a b : HostConfig} (onLink : direct4 b source destination = direct4 a source destination)
      (routers : b.gateways4 = a.gateways4) (broadcasts : b.broadcast4 = a.broadcast4)
      (first : FirstHop a paths ⟨false, source, destination, tos⟩ hop) :
      FirstHop b paths ⟨false, source, destination, tos⟩ hop := by
    have replaceable (router : List UInt8) : Replaceable b paths false router ↔ Replaceable a paths false router := by
      unfold Replaceable; rw [routers]
    have legal (router : List UInt8) : LinkBroadcastLegal b ⟨false, source, destination, tos⟩ router ↔
        LinkBroadcastLegal a ⟨false, source, destination, tos⟩ router := by
      unfold LinkBroadcastLegal linkBroadcastLegal linkBroadcastHop; rw [broadcasts]
    have stands_iff {e : RouteEntry} (found : paths.route ⟨false, source, destination, tos⟩ = some e) :
        e.Stands b ↔ e.Stands a := by
      have key : e.key = ⟨false, source, destination, tos⟩ := by simpa using List.find?_some found
      unfold RouteEntry.Stands defaultGateways
      simp only [key, routers, Bool.false_eq_true, ↓reduceIte]
    cases first with
    | onLink here => exact .onLink (onLink.trans here)
    | cached entry remote found stands usable allowed =>
      exact .cached entry (onLink.trans remote) found ((stands_iff found).mpr stands) (fun h => usable ((replaceable _).mp h)) ((legal _).mpr allowed)
    | byDefault _ remote noEntry listed usable allowed =>
      exact .byDefault _ (onLink.trans remote) (fun e found stands => (replaceable _).mpr (noEntry e found ((stands_iff found).mp stands)))
        (by rw [defaultGateways] at listed ⊢; simpa [routers] using listed)
        (fun h => usable ((replaceable _).mp h)) ((legal _).mpr allowed)
  exact ⟨one onLink.symm routers.symm broadcasts.symm, one onLink routers broadcasts⟩

/-- From every source the host sends from, held or only taken in, the native next hop is the
RFC first hop at the host with the source among its own. `held` is the same for the host as
it is, which its invariant gives. -/
theorem nextHop4_firstHop {view : IpAdmissionView} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {source destination : U32} {tos : U8} {clock : U64} {paths : HostPaths} {hop : List UInt8}
    (held : FirstHop (hostConfigWithStatic (hostOf view.config view.addresses4 e6 g4 g6)
        (selectRoute4 view.tried4 destination clock) none) paths
        ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
      ∃ next, hop4Routed view.config view.addresses4 view.router4 view.redirect4
        (selectRoute4 view.tried4 destination clock) source destination tos = some next ∧
        hop = natBytes 4 next.val) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf view.config view.addresses4 e6 g4 g6)
        (selectRoute4 view.tried4 destination clock) none) (view.takenFrom4 source destination)) paths
      ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
    ∃ next, view.nextHop4 clock source destination tos = some next ∧ hop = natBytes 4 next.val := by
  set cfg := hostConfigWithStatic (hostOf view.config view.addresses4 e6 g4 g6)
    (selectRoute4 view.tried4 destination clock) none with cfgIs
  unfold IpAdmissionView.takenFrom4 IpAdmissionView.nextHop4
  cases takes : view.takes4 source with
  | false => simpa [hostConfigTaking_none, hop4Routed] using held
  | true =>
  cases holds : view.holds4 source with
  | true =>
    have far : takenDirect4 view.addresses4 source destination = false := by
      unfold takenDirect4
      rw [show (view.addresses4.any fun c => decide (c.address = source)) = true from holds]
      rfl
    simpa [far, hostConfigTaking_none, hop4Routed] using held
  | false =>
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.true_and]
  have onLink := direct4_takingSource cfg (source := source) (destination := destination)
    (takenDirect4 view.addresses4 source destination)
  cases near : takenDirect4 view.addresses4 source destination with
  | true =>
    rw [near] at onLink
    have here : direct4 (hostConfigTaking cfg { v4 := some source, connected := true })
        (natBytes 4 source.val) (natBytes 4 destination.val) = true := by rw [onLink]; simp
    simp only [↓reduceIte, Option.some.injEq, exists_eq_left']
    constructor
    · intro first
      cases first with
      | onLink _ => rfl
      | cached _ remote => exact absurd (here.symm.trans remote) (by simp)
      | byDefault _ remote => exact absurd (here.symm.trans remote) (by simp)
    · rintro rfl
      exact .onLink here
  | false =>
    rw [near] at onLink
    have other : source ≠ destination := by
      rintro rfl
      unfold takenDirect4 at near
      rw [show (view.addresses4.any fun c => decide (c.address = source)) = false from holds] at near
      simp at near
    have notOwn : cfg.local4 (natBytes 4 source.val) = false := by
      show (hostOf view.config view.addresses4 e6 g4 g6).local4 (natBytes 4 source.val) = false
      rw [hostOf_local4, List.any_eq_false]
      intro cidr inside same
      rw [beq_iff_eq, natBytes4_eq] at same
      have none_ := List.any_eq_false.mp holds cidr inside
      exact none_ (decide_eq_true same.symm)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (firstHop4_congr (cfg := cfg)
      (cfg' := hostConfigTaking cfg { v4 := some source, connected := false }) ?_ rfl rfl).trans held
    rw [onLink]
    unfold direct4 connected4
    rw [notOwn]
    simp [other]

/-- The source of a message to `destination` that a step with `address` sends: one the host holds, for a destination
that is not `address`, or `address`, on-link where the host is. -/
def IpAdmissionView.SendsFrom4 (view : IpAdmissionView) (address : TakenAddress) (source destination : U32) : Prop :=
  (view.holds4 source = true ∧ address.names4 (natBytes 4 source.val) = false ∧
      address.names4 (natBytes 4 destination.val) = false) ∨
    (address.v4 = some source ∧ view.takes4 source = true ∧ view.holds4 source = false ∧
      address.connected = takenDirect4 view.addresses4 source destination)

/-- `nextHop4_firstHop` for the host with any `address` the step counts as its own. -/
theorem nextHop4_firstHop_taking {view : IpAdmissionView} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {address : TakenAddress} {source destination : U32} {tos : U8} {clock : U64} {paths : HostPaths} {hop : List UInt8}
    (from_ : view.SendsFrom4 address source destination)
    (held : FirstHop (hostConfigWithStatic (hostOf view.config view.addresses4 e6 g4 g6)
        (selectRoute4 view.tried4 destination clock) none) paths
        ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
      ∃ next, hop4Routed view.config view.addresses4 view.router4 view.redirect4
        (selectRoute4 view.tried4 destination clock) source destination tos = some next ∧
        hop = natBytes 4 next.val) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf view.config view.addresses4 e6 g4 g6)
        (selectRoute4 view.tried4 destination clock) none) address) paths
      ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
    ∃ next, view.nextHop4 clock source destination tos = some next ∧ hop = natBytes 4 next.val := by
  have onLink : direct4 (hostConfigTaking (hostConfigWithStatic (hostOf view.config view.addresses4 e6 g4 g6)
      (selectRoute4 view.tried4 destination clock) none) address) (natBytes 4 source.val) (natBytes 4 destination.val) =
    direct4 (hostConfigTaking (hostConfigWithStatic (hostOf view.config view.addresses4 e6 g4 g6)
      (selectRoute4 view.tried4 destination clock) none) (view.takenFrom4 source destination))
      (natBytes 4 source.val) (natBytes 4 destination.val) := by
    rcases from_ with ⟨holds, other, away⟩ | ⟨named, takes, holds, connected⟩
    · have nothing : view.takenFrom4 source destination = {} := by simp [IpAdmissionView.takenFrom4, holds]
      rw [nothing, hostConfigTaking_none]
      unfold direct4 connected4 sameNet4
      simp only [hostConfigTaking, other, away, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · obtain ⟨v4, _, v6⟩ := address
      cases named
      cases connected
      simp only [IpAdmissionView.takenFrom4, takes, holds, Bool.not_false, Bool.and_self, ↓reduceIte]
      rfl
  exact (firstHop4_congr onLink rfl rfl).trans (nextHop4_firstHop held)

end IpLayerTop
