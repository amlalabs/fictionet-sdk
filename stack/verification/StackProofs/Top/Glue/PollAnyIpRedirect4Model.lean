import StackProofs.Top.Glue.PollAnyIpRedirectEvent
import StackProofs.Top.Glue.PollAnyIpNextHop4
import StackProofs.Top.Glue.RedirectLowGateway

/-! # Which IPv4 Redirect the host accepts, with `any_ip` on or off

The host of the event counts three addresses it may only take in: the one the Redirect came
to, the source of the datagram it quotes, and the gateway it names. For that host a Redirect is
acceptable exactly when it passes the tests that native code makes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

private theorem names4_iff {taken : TakenAddress} {address : U32} :
    taken.names4 (natBytes 4 address.val) = true ↔ taken.v4 = some address := by
  unfold TakenAddress.names4
  cases taken.v4 with
  | none => simp
  | some own =>
    simp only [Option.any_some, beq_iff_eq, Option.some.injEq]
    exact ⟨fun h => (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h)).symm, fun h => by rw [h]⟩

private theorem onNet4_taking {cfg : HostConfig} {taken : TakenAddress} {address : U32} :
    (hostConfigTaking cfg taken).onNet4 (natBytes 4 address.val) = true ↔
      cfg.onNet4 (natBytes 4 address.val) = true ∨ taken.v4 = some address := by
  have word : BitVec.ofNat 32 (be32 (natBytes 4 address.val) 0) = address.bv := by
    unfold be32; rw [beNat_natBytes, Nat.mod_eq_of_lt (show address.val < 256 ^ 4 from u32_lt address)]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt address), UScalar.bv_toNat])
  show (_ || taken.v4.any fun own => BitVec.ofNat 32 (be32 (natBytes 4 address.val) 0) == own.bv) = true ↔ _
  rw [word, Bool.or_eq_true]
  cases taken.v4 with
  | none => simp
  | some own =>
    simp only [Option.any_some, beq_iff_eq, Option.some.injEq]
    exact or_congr Iff.rfl ⟨fun h => (UScalar.eq_of_val_eq (congrArg BitVec.toNat h)).symm, fun h => by rw [h]⟩

private theorem local4_taking {cfg : HostConfig} {taken : TakenAddress} {address : U32} :
    (hostConfigTaking cfg taken).local4 (natBytes 4 address.val) = true ↔
      cfg.local4 (natBytes 4 address.val) = true ∨ taken.v4 = some address := by
  rw [← names4_iff]
  exact Bool.or_eq_true _ _ ▸ Iff.rfl

/-- What is on-link from any other source stays so when the host takes an address in. -/
private theorem direct4_other {cfg : HostConfig} {taken : TakenAddress} {source : U32} {destination : List UInt8}
    (other : taken.v4 ≠ some source) :
    direct4 (hostConfigTaking cfg taken) (natBytes 4 source.val) destination =
      direct4 cfg (natBytes 4 source.val) destination := by
  have unnamed : taken.names4 (natBytes 4 source.val) = false := Bool.eq_false_iff.mpr fun h => other (names4_iff.mp h)
  unfold direct4 connected4 sameNet4
  simp only [hostConfigTaking, unnamed, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- What native code finds on-link from `source` is on-link for the host that counts it. -/
theorem direct4_takenFrom {cfg : HostConfig} {view : IpAdmissionView} {source destination : U32}
    (own : cfg.local4 (natBytes 4 source.val) = view.holds4 source) :
    direct4 (hostConfigTaking cfg (view.takenFrom4 source destination)) (natBytes 4 source.val)
        (natBytes 4 destination.val) =
      (direct4 cfg (natBytes 4 source.val) (natBytes 4 destination.val) ||
        (view.takes4 source && takenDirect4 view.addresses4 source destination)) := by
  unfold IpAdmissionView.takenFrom4
  cases takes : view.takes4 source with
  | false => simp [hostConfigTaking_none]
  | true =>
  cases holds : view.holds4 source with
  | true =>
    have far : takenDirect4 view.addresses4 source destination = false := by
      unfold takenDirect4
      rw [show (view.addresses4.any fun c => decide (c.address = source)) = true from holds]
      rfl
    simp [far, hostConfigTaking_none]
  | false =>
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.true_and]
    rw [direct4_takingSource]
    unfold direct4 connected4
    rw [own, holds]
    by_cases same : source = destination
    · subst same
      have near : takenDirect4 view.addresses4 source source = true := by
        unfold takenDirect4
        rw [show (view.addresses4.any fun c => decide (c.address = source)) = false from holds]
        simp
      simp [near]
    · cases takenDirect4 view.addresses4 source destination <;> simp [same]

/-- The Redirects that the host of the event accepts. -/
theorem redirectHost_acceptable {cfg : HostConfig} {view : IpAdmissionView} {taken : RedirectTaking} {paths : HostPaths}
    {source destination sender gateway : U32} {tos : Nat}
    (own : ∀ a : U32, cfg.local4 (natBytes 4 a.val) = view.holds4 a)
    (quiet : direct4 cfg (natBytes 4 source.val) (natBytes 4 destination.val) = false →
      (LinkBroadcastLegal cfg ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos⟩ (natBytes 4 gateway.val) ↔
        bcastHop4 view.addresses4 gateway = false))
    (quoted : taken.quoted = if bcast4 view.addresses4 source then {} else view.takenFrom4 source destination)
    (named : taken.gateway = view.takenFrom4 gateway gateway)
    (asked : ∀ d, taken.asked.v4 = some d → view.holds4 d = false ∧ view.sends4 d = true) :
    RedirectAcceptable4 (redirectHost cfg taken) paths (natBytes 4 sender.val)
        ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos⟩ (natBytes 4 gateway.val) ↔
      cfg.onNet4 (natBytes 4 gateway.val) = true ∧ gateway.val / 2 ^ 24 ≠ 0 ∧ gateway.val / 2 ^ 28 ≠ 14 ∧
      bcastHop4 view.addresses4 gateway = false ∧ gateway ≠ sender ∧ view.sends4 gateway = false ∧
      view.sends4 source = true ∧
      (direct4 cfg (natBytes 4 source.val) (natBytes 4 destination.val) ||
        (view.takes4 source && takenDirect4 view.addresses4 source destination)) = false ∧
      FirstHop (hostConfigTaking cfg (view.takenFrom4 source destination)) paths
        ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos⟩ (natBytes 4 sender.val) := by
  have fromIs {a b d : U32} (is : (view.takenFrom4 a b).v4 = some d) :
      d = a ∧ view.takes4 a = true ∧ view.holds4 a = false := by
    unfold IpAdmissionView.takenFrom4 at is
    split at is
    · rename_i both
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
      exact ⟨(Option.some.inj is).symm, both⟩
    · cases is
  have quotedIs {d : U32} (is : taken.quoted.v4 = some d) :
      d = source ∧ view.holds4 source = false ∧ view.sends4 source = true := by
    rw [quoted] at is
    split at is
    · cases is
    · rename_i narrow
      obtain ⟨same, takes, free⟩ := fromIs is
      exact ⟨same, free, by unfold IpAdmissionView.sends4; simp [takes, narrow]⟩
  have gatewayIs {d : U32} (is : taken.gateway.v4 = some d) : d = gateway ∧ view.holds4 gateway = false := by
    rw [named] at is
    obtain ⟨same, _, free⟩ := fromIs is
    exact ⟨same, free⟩
  have locals (a : U32) : (redirectHost cfg taken).local4 (natBytes 4 a.val) = true ↔
      ((view.holds4 a = true ∨ taken.asked.v4 = some a) ∨ taken.gateway.v4 = some a) ∨ taken.quoted.v4 = some a := by
    unfold redirectHost
    rw [local4_taking, local4_taking, local4_taking, own]
  have nets : (redirectHost cfg taken).onNet4 (natBytes 4 gateway.val) = true ↔
      ((cfg.onNet4 (natBytes 4 gateway.val) = true ∨ taken.asked.v4 = some gateway) ∨
        taken.gateway.v4 = some gateway) ∨ taken.quoted.v4 = some gateway := by
    unfold redirectHost
    rw [onNet4_taking, onNet4_taking, onNet4_taking]
  -- From a source the host sends from, the event's host has the same on-link addresses.
  have onLink (sends : view.sends4 source = true) :
      direct4 (redirectHost cfg taken) (natBytes 4 source.val) (natBytes 4 destination.val) =
        direct4 (hostConfigTaking cfg (view.takenFrom4 source destination)) (natBytes 4 source.val)
          (natBytes 4 destination.val) := by
    unfold redirectHost
    cases holds : view.holds4 source with
    | true =>
      have other {t : TakenAddress} (free : ∀ d, t.v4 = some d → view.holds4 d = false) : t.v4 ≠ some source :=
        fun is => by rw [free _ is] at holds; cases holds
      rw [direct4_other (other fun d is => by obtain ⟨rfl, free, _⟩ := quotedIs is; exact free),
        direct4_other (other fun d is => by obtain ⟨rfl, free⟩ := gatewayIs is; exact free),
        direct4_other (other fun d is => (asked d is).1),
        direct4_other (other fun d is => by obtain ⟨rfl, _, free⟩ := fromIs is; exact free)]
    | false =>
      unfold IpAdmissionView.sends4 at sends
      simp only [holds, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at sends
      have is : view.takenFrom4 source destination =
          { v4 := some source, connected := takenDirect4 view.addresses4 source destination } := by
        unfold IpAdmissionView.takenFrom4; simp [sends.1, holds]
      rw [quoted, sends.2, is]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [direct4_takingSource, direct4_takingSource]
      rfl
  have firstHops (sends : view.sends4 source = true) : FirstHop (redirectHost cfg taken) paths
        ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos⟩ (natBytes 4 sender.val) ↔
      FirstHop (hostConfigTaking cfg (view.takenFrom4 source destination)) paths
        ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos⟩ (natBytes 4 sender.val) :=
    firstHop4_congr (onLink sends) rfl rfl
  have low : (gateway.val / 2 ^ 24 ≠ 0 ∧ gateway.val / 2 ^ 28 ≠ 14) ↔
      (((natBytes 4 gateway.val).headD 0).toNat ≠ 0 ∧ ((natBytes 4 gateway.val).headD 0).toNat / 16 ≠ 14) := by
    rw [StackGlue.Redirect.natBytes4_head _ (u32_lt gateway), Nat.div_div_eq_div_mul, show 2 ^ 24 * 16 = 2 ^ 28 by decide]
  have apart : natBytes 4 gateway.val ≠ natBytes 4 sender.val ↔ gateway ≠ sender :=
    not_congr ⟨fun h => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h), fun h => by rw [h]⟩
  have farIs := direct4_takenFrom (view := view) (destination := destination) (own source)
  constructor
  · rintro ⟨_, near, far, first, legal, zero, multicast, fromOurs, notOurs, notSender⟩
    have none_ := mt (locals gateway).mpr (Bool.eq_false_iff.mp notOurs)
    simp only [not_or] at none_
    obtain ⟨⟨⟨free, notAsked⟩, notTaken⟩, notQuoted⟩ := none_
    have sends : view.sends4 source = true := by
      rcases (locals source).mp fromOurs with ((held | is) | is) | is
      · unfold IpAdmissionView.sends4; rw [held]; rfl
      · exact (asked _ is).2
      · obtain ⟨rfl, _⟩ := gatewayIs is; exact absurd is notTaken
      · exact (quotedIs is).2.2
    have near' := ((nets.mp near).resolve_right notQuoted).resolve_right notTaken |>.resolve_right notAsked
    have far' : direct4 (redirectHost cfg taken) (natBytes 4 source.val) (natBytes 4 destination.val) = false := far
    rw [onLink sends, farIs] at far'
    have heldFar := (Bool.or_eq_false_iff.mp far').1
    have gone : view.sends4 gateway = false := by
      unfold IpAdmissionView.sends4
      rw [Bool.eq_false_iff.mpr free, Bool.false_or]
      cases takes : view.takes4 gateway with
      | false => rfl
      | true => exact absurd (by rw [named]; unfold IpAdmissionView.takenFrom4; simp [takes, free]) notTaken
    exact ⟨near', (low.mpr ⟨zero, multicast⟩).1, (low.mpr ⟨zero, multicast⟩).2, (quiet heldFar).mp legal,
      apart.mp notSender, gone, sends, far', (firstHops sends).mp first⟩
  · rintro ⟨near, zero, multicast, narrow, notSender, gone, sends, far, first⟩
    have heldFar := (Bool.or_eq_false_iff.mp far).1
    have notOurs : (redirectHost cfg taken).local4 (natBytes 4 gateway.val) = false := by
      refine Bool.eq_false_iff.mpr fun ours => ?_
      unfold IpAdmissionView.sends4 at gone
      rcases (locals gateway).mp ours with ((held | is) | is) | is
      · rw [held] at gone; cases gone
      · have sent := (asked _ is).2
        unfold IpAdmissionView.sends4 at sent
        rw [gone] at sent; cases sent
      · rw [named] at is
        obtain ⟨_, takes, _⟩ := fromIs is
        have notBroadcast : bcast4 view.addresses4 gateway = false := by
          unfold bcastHop4 at narrow
          exact (Bool.or_eq_false_iff.mp narrow).2
        rw [takes, notBroadcast] at gone; simp at gone
      · obtain ⟨rfl, _, sent⟩ := quotedIs is
        unfold IpAdmissionView.sends4 at sent
        rw [gone] at sent; cases sent
    have ours : (redirectHost cfg taken).local4 (natBytes 4 source.val) = true := by
      refine (locals source).mpr ?_
      cases holds : view.holds4 source with
      | true => exact .inl (.inl (.inl rfl))
      | false =>
        unfold IpAdmissionView.sends4 at sends
        simp only [holds, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at sends
        refine .inr ?_
        rw [quoted, sends.2]
        unfold IpAdmissionView.takenFrom4; simp [sends.1, holds]
    exact ⟨rfl, nets.mpr (.inl (.inl (.inl near))), (onLink sends).trans (farIs.trans far), (firstHops sends).mpr first,
      (quiet heldFar).mpr narrow, (low.mp ⟨zero, multicast⟩).1, (low.mp ⟨zero, multicast⟩).2, ours, notOurs,
      apart.mpr notSender⟩

#print axioms direct4_takenFrom
#print axioms redirectHost_acceptable

end StackGlue.Poll
