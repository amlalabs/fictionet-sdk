import FictionetRouter.Groups.message_LONGEST4
import Library
import RouterProofs.Effect.Message.Small
import RouterProofs.Effect.Message.Write4
import RouterProofs.Effect.Message.Write6
import RouterProofs.Effect.Message.WriteRedirect

/-! # Writing a router error or redirect message into a 1280-octet buffer

`message.write` terminates whenever `2 ≤ octets.length` (satisfied by every
`ValidSeen` packet, which has `20 ≤ octets.length`), and when it returns
`some len`, `len.val ≤ 1280`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Message

private theorem write6_branch_spec (octets : Slice U8) (report : message.Report)
    (src dst : U128) (out : Array U8 1280#usize) :
    (do
      let before ← fictionet_proto_ip.ipv6.HEADER + message.ERROR
      let i := Slice.len octets
      let i1 ← message.LONGEST6 - before
      let i2 ← message.quoted i i1
      let len ← before + i2
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
          { «end» := len }
      let (b, s1) ← message.write6 octets report src dst s
      let o ← message.written b len
      ok (o, index_mut_back s1)) ⦃ r =>
      ∀ n, r.1 = some n → n.val ≤ 1280 ⦄ := by
  have hh : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hl6 : (message.LONGEST6 : Usize).val = 1280 := by unfold message.LONGEST6; rfl
  step as ⟨before, hbefore⟩
  step as ⟨i1, hi1⟩
  step with quoted_spec (Slice.len octets) i1 as ⟨i2, hi2⟩
  step as ⟨len, hlen⟩
  step as ⟨s, back, _, hsl, _⟩
  step with write6_spec octets report src dst s (by omega) (by scalar_tac) as ⟨b, s1, _⟩
  step with written_spec b len as ⟨o, ho⟩
  intro n hn
  rw [ho] at hn
  split at hn <;> cases hn
  omega

theorem write_spec (octets : Slice U8) (report : message.Report)
    (ends : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (mtu : Usize) (identification : U16) (out : Array U8 1280#usize)
    (hoct : 2 ≤ octets.length) :
    message.write octets report ends mtu identification out ⦃ r =>
      ∀ n, r.1 = some n → n.val ≤ 1280 ⦄ := by
  have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hr : (message.REDIRECT : Usize).val = 40 := by unfold message.REDIRECT; rfl
  have ho : (message.OPTION : Usize).val = 8 := by unfold message.OPTION; rfl
  have hl4 : (message.LONGEST4 : Usize).val = 576 := by unfold message.LONGEST4; rfl
  have hl6 : (message.LONGEST6 : Usize).val = 1280 := by unfold message.LONGEST6; rfl
  rcases ends with ⟨a, a1⟩
  unfold message.write
  cases a with
  | V4 src =>
    cases a1 with
    | V6 _ => simp [WP.spec_ok]
    | V4 dst =>
      step as ⟨before, hbefore⟩
      step with quoted_spec mtu message.LONGEST4 as ⟨longest, hlongest⟩
      simp only [lift, bind_ok]
      have hsat : (core.num.Usize.saturating_sub longest before).val = longest.val - before.val :=
        Library.usize_saturating_sub_val longest before
      step with quoted_spec (Slice.len octets) (core.num.Usize.saturating_sub longest before)
        as ⟨i2, hi2⟩
      have hi2_le : i2.val ≤ 548 ∧ i2.val ≤ octets.length := by
        constructor <;> scalar_tac
      step as ⟨len, hlen⟩
      step as ⟨s, back, _, hsl, _⟩
      step with write4_spec octets report
        (core.num.U32.from_be_bytes src, core.num.U32.from_be_bytes dst)
        identification s hoct (by omega) (by omega) as ⟨b, s1, _⟩
      step with written_spec b len as ⟨o, ho_eq⟩
      intro n hn
      rw [ho_eq] at hn
      split at hn <;> cases hn
      omega
  | V6 src =>
    cases a1 with
    | V4 _ => simp [WP.spec_ok]
    | V6 dst =>
      simp only [lift, bind_ok]
      cases report with
      | NoRoute => exact write6_branch_spec octets .NoRoute _ _ out
      | OutOfHops => exact write6_branch_spec octets .OutOfHops _ _ out
      | NoAnswer => exact write6_branch_spec octets .NoAnswer _ _ out
      | StaysOnLink => exact write6_branch_spec octets .StaysOnLink _ _ out
      | TooBig m => exact write6_branch_spec octets (.TooBig m) _ _ out
      | RouteFailed => exact write6_branch_spec octets .RouteFailed _ _ out
      | Wrong p => exact write6_branch_spec octets (.Wrong p) _ _ out
      | OffRoute => exact write6_branch_spec octets .OffRoute _ _ out
      | Refused => exact write6_branch_spec octets .Refused _ _ out
      | Redirect better =>
        apply WP.spec_bind (Pₘ := fun l : Usize => l.val = if better.hardware.isSome then 8 else 0)
        · cases better.hardware with
          | none =>
            simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte, WP.spec_ok]
            rfl
          | some _ =>
            simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, WP.spec_ok, ho]
        · intro link hlink_val
          have hlink_le : link.val ≤ 8 := by
            cases hhw : better.hardware with
            | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlink_val; omega
            | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hlink_val; omega
          step as ⟨i, hi⟩
          step as ⟨i1, hi1⟩
          step as ⟨before, hbefore⟩
          step as ⟨i3, hi3⟩
          step with quoted_spec (Slice.len octets) i3 as ⟨i4, hi4⟩
          have hi6_le : (i4 &&& ~~~ 7#usize).val ≤ i4.val := by
            rw [UScalar.val_and]
            exact Nat.and_le_left
          have hlen_le : before.val + (i4 &&& ~~~ 7#usize).val ≤ 1280 := by omega
          step as ⟨len, hlen⟩
          step as ⟨s, _, _, hsl, _⟩
          step with write_redirect_spec octets better
            (core.num.U128.from_be_bytes src) (core.num.U128.from_be_bytes dst) s
            (by
              cases hhw : better.hardware with
              | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlink_val ⊢; omega
              | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hlink_val ⊢; omega)
            (by omega)
            (by
              have hoct_len : (Slice.len octets).val = octets.length := Slice.len_val octets
              cases hhw : better.hardware with
              | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlink_val ⊢; omega
              | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hlink_val ⊢; omega)
            as ⟨b1, s1, _⟩
          step with written_spec b1 len as ⟨o, ho_eq⟩
          intro n hn
          rw [ho_eq] at hn
          split at hn <;> cases hn
          omega

end RouterProofs.Effect.Message
