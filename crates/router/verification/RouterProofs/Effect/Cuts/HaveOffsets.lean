import FictionetRouter.Groups.cuts_have_offsets
import Library
import RouterProofs.Effect.Header.Ipv4HeaderLen

/-! # Effect of `cuts::have_offsets`

`cuts::have_offsets` answers for every packet longer than `mtu`, where `mtu` is at least the 68 octets that every device takes:
a header has at most 60, so a part has room for a block of eight. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Cuts

theorem have_offsets_ok (octets : Slice U8) (mtu : U32) (least : 68 ≤ mtu.val) (long : mtu.val < octets.length) :
    ∃ b, cuts.have_offsets octets mtu = ok b := by
  suffices cuts.have_offsets octets mtu ⦃ _ => True ⦄ from (Library.ok_of_spec this).imp fun _ => And.left
  have limit := octets.property
  unfold cuts.have_offsets
  step as ⟨mtu1, same⟩
  have same : mtu1.val = mtu.val := by rw [same]; exact U32.cast_Usize_val_eq mtu
  step with Effect.Header.ipv4_header_len_spec octets (by omega) as ⟨header, _, short⟩
  step as ⟨room, room_eq⟩
  step as ⟨blocks, blocks_eq⟩
  step as ⟨rest, rest_eq⟩
  step as ⟨rest1, rest1_eq⟩
  step as ⟨part, part_eq⟩
  step as ⟨parts, parts_eq⟩
  have few : parts.val ≤ rest1.val := parts_eq ▸ Nat.div_le_self _ _
  step as ⟨before_last, before_eq⟩
  have sent : before_last.val * blocks.val * 8 ≤ octets.length := by
    have := Nat.div_mul_le_self rest1.val part.val
    rw [← parts_eq, part_eq, ← Nat.mul_assoc] at this
    rw [before_eq, Nat.succ_mul]
    scalar_tac
  step as ⟨b6, _⟩
  step as ⟨b7, _⟩
  step as ⟨field, _⟩
  step as ⟨first, _⟩
  step as ⟨offset, is⟩
  have small : offset.val < 65536 := by rw [is, U16.cast_Usize_val_eq]; exact first.hBounds
  step as ⟨blocks_sent, _⟩
  step

end RouterProofs.Cuts
