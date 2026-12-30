import IpLayer.Top.Admission.Taken4AsHeld
import IpLayer.Top.Runs.TakenState

/-! # The host as a datagram to itself finds it

A datagram that stays inside the host goes to an IPv4 address that the host holds, or that it takes in by its routes.
Either way the host is a configured one that holds the address and accepts its own addresses as sources. So what is
known of the arrivals of the configured hosts is known of this one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {d : U32}

open scoped Classical in
/-- The addresses of the host, with `d` among them. -/
noncomputable def heldInside4 (e4 : List Cidr4) (d : U32) : List Cidr4 := if IsLocal4 e4 d then e4 else withTaken4 e4 d

open scoped Classical in
/-- The address the host only takes in, for a datagram to `d`: `d`, unless the host holds it. -/
noncomputable def takenInside4 (e4 : List Cidr4) (d : U32) : TakenAddress := if IsLocal4 e4 d then {} else { v4 := some d }

theorem isLocal4_heldInside4 : IsLocal4 (heldInside4 e4 d) d := by
  unfold heldInside4
  split
  · assumption
  · exact isLocal4_withTaken4.mpr (.inr rfl)

theorem hostOf_heldInside4 : hostOf (ownSources c) (heldInside4 e4 d) e6 g4 g6 =
    { hostConfigTaking (hostOf c e4 e6 g4 g6) (takenInside4 e4 d) with loopback := true, rejectOwnSource4 := false } := by
  unfold heldInside4 takenInside4
  split
  · rw [hostConfigTaking_none]; rfl
  · rename_i free
    rw [hostOf_withTaken4 (Bool.eq_false_iff.mpr fun held => free ((local4_hostOf_iff ..).mp held))]
    unfold hostConfigTaking
    simp only [Option.isNone_some, Bool.and_false]

/-- With the address it takes in, the host has `d`. -/
theorem local4_takenInside4 :
    (hostConfigTaking (hostOf c e4 e6 g4 g6) (takenInside4 e4 d)).local4 (natBytes 4 d.val) = true := by
  have here := (local4_hostOf_iff (ownSources c) _ e6 g4 g6 d).mpr (isLocal4_heldInside4 (e4 := e4))
  rw [hostOf_heldInside4] at here
  exact here

theorem configOk_heldInside4 (valid : ConfigOk c e4 e6 g4 g6)
    (may : IsLocal4 e4 d ∨ unicastSource4 d = true ∧ bcast4 e4 d = false) :
    ConfigOk (ownSources c) (heldInside4 e4 d) e6 g4 g6 := by
  unfold heldInside4
  split
  · exact { valid with }
  · rename_i free
    obtain ⟨unicast, quiet⟩ := may.resolve_left free
    exact configOk_withTaken4 valid unicast quiet

/-- The addresses taken in reject no source: `d` is alone on its network. -/
theorem srcBad4_heldInside4 {source : U32} : SrcBad4 (heldInside4 e4 d) true source d ↔ SrcBad4 e4 true source d := by
  unfold heldInside4
  split
  · rfl
  · simp [SrcBad4, withTaken4, PrefixRejects4, or_and_right, exists_or]

end IpLayerTop
