import FictionetRouter.Groups.router_copy
import FictionetRouter.Groups.router_keep
import RouterProofs.Effect.Router.Basic

/-! # Totality and postconditions of `router::copy` and `router::keep`

Given totality of `header.read` (producing `s.octets` from a non-empty `bytes`)
and `memory.Slot.fill` (for slices of length `≤ MTU`), `router.copy` and
`router.keep` always return without panicking. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

theorem copy_ok {MTU : Usize} (slot : memory.Slot MTU) (bytes : Slice U8)
    (version : U8) (isForOne : Bool)
    (hread : ∃ o, header.read bytes = ok o ∧ ∀ s, o = some s → 0 < bytes.length)
    (hfill : ∀ octets : Slice U8, octets.length ≤ MTU.val →
      ∃ slot1, memory.Slot.fill slot octets = ok slot1) :
    ∃ came slot1, router.copy slot bytes version isForOne = ok (came, slot1) := by
  unfold router.copy
  obtain ⟨o, ho, hne⟩ := hread
  rw [ho, Std.bind_ok]
  cases o with
  | none => exact ⟨.Malformed, slot, rfl⟩
  | some s =>
    have h0 : (0#usize : Usize).val < bytes.length := hne s rfl
    obtain ⟨b0, hb0, -⟩ := Library.ok_of_spec (Slice.index_usize_spec bytes 0#usize h0)
    obtain ⟨sh, hsh, -⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    simp only [hb0, hsh, Std.bind_ok]
    by_cases hcond : ((sh = version) && (Slice.len s.octets <= MTU)) = true
    · rw [ite_eq_left hcond]
      have hfit : s.octets.length ≤ MTU.val := by
        have h1 : (Slice.len s.octets).val ≤ MTU.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hcond.2
        have h2 : (Slice.len s.octets).val = s.octets.length := by simp [Slice.len]
        omega
      obtain ⟨slot1, hslot1⟩ := hfill s.octets hfit
      exact ⟨.Packet isForOne, slot1, by simp [hslot1]⟩
    · rw [ite_eq_right hcond]
      exact ⟨.Malformed, slot, rfl⟩

theorem keep_ok {R : Type} {MTU : Usize} (slot : memory.Slot MTU)
    (arrival : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) R)
    (hread : ∀ bytes : Slice U8, ∃ o, header.read bytes = ok o ∧ ∀ s, o = some s → 0 < bytes.length)
    (hfill : ∀ octets : Slice U8, octets.length ≤ MTU.val →
      ∃ slot1, memory.Slot.fill slot octets = ok slot1) :
    ∃ came slot1, router.keep slot arrival = ok (came, slot1) := by
  unfold router.keep
  cases arrival with
  | Done => exact ⟨.Nothing, slot, rfl⟩
  | Held => exact ⟨.Nothing, slot, rfl⟩
  | Refused _ => exact ⟨.Nothing, slot, rfl⟩
  | Up ti =>
    cases ti with
    | Address _ | Unreachable _ | Parameters _ => exact ⟨.Nothing, slot, rfl⟩
    | Packet ii =>
      cases ii with
      | Failure _ => exact ⟨.Nothing, slot, rfl⟩
      | Ipv4 bytes link =>
        dsimp only
        rw [is_to_one_ok, Std.bind_ok]
        exact copy_ok slot bytes 4#u8 _ (hread bytes) hfill
      | Ipv6 bytes _ =>
        dsimp only
        exact copy_ok slot bytes 6#u8 _ (hread bytes) hfill

end RouterProofs.Effect.Router
