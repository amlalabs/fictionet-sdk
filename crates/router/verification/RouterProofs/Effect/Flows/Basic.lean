import FictionetRouter.Groups.flows_Flow_turned
import FictionetRouter.Groups.flows_as_said
import FictionetRouter.Groups.flows_is_icmp
import FictionetRouter.Groups.flows_is_error
import FictionetRouter.Groups.flows_follow
import FictionetRouter.Groups.flows_port_at
import FictionetRouter.Groups.flows_put
import FictionetRouter.Groups.flows_amend
import FictionetRouter.Groups.flows_write_port
import CodecMeaning.Checksum.Internet
import Library

/-! # Effects of leaf helpers in `flows`

Totality and length-preservation lemmas for the constant-time leaf functions
in `router/src/flows.rs`: `Flow::turned`, `as_said`, `is_icmp`, `is_error`,
`follow`, `port_at`, `put`, `amend`, and `write_port`. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

/-- Whether two addresses belong to the same IP family (both IPv4 or both IPv6). -/
def SameFamily (a b : fictionet_core.addresses.Address) : Prop :=
  (∃ x y, a = .V4 x ∧ b = .V4 y) ∨ (∃ x y, a = .V6 x ∧ b = .V6 y)

/-- Whether an `Address` is IPv4 or IPv6. -/
def IsV4 (a : fictionet_core.addresses.Address) : Prop := ∃ x, a = .V4 x
def IsV6 (a : fictionet_core.addresses.Address) : Prop := ∃ x, a = .V6 x

theorem turned_eq (flow : flows.Flow) :
    flows.Flow.turned flow = ok { flow with source := flow.destination, destination := flow.source } := rfl

theorem as_said_ok (speaker : Usize) (flow : flows.Flow) :
    ∃ f, flows.as_said speaker flow = ok f ∧
      f = if speaker > 0#usize then { flow with source := flow.destination, destination := flow.source } else flow := by
  unfold flows.as_said
  split <;> simp [turned_eq]

theorem is_icmp_spec (p : Slice U8) (protocol : U8) (h0 : 0 < p.length) :
    flows.is_icmp p protocol ⦃ b =>
      b = if p.val[0]!.val / 16 = 4
          then decide (protocol = fictionet_proto_ip.ip.protocol.ICMP)
          else decide (protocol = fictionet_proto_ip.ipv6.ICMPV6) ⦄ := by
  unfold flows.is_icmp
  step as ⟨b0, hb0⟩
  step as ⟨ver, hver, _⟩
  have hvv : ver.val = p.val[0]!.val / 16 := by
    simp only [getElem!_pos p.val 0 h0]
    rw [hver, hb0, Nat.shiftRight_eq_div_pow]
  by_cases hv4 : ver = 4#u8
  · have hv4' : p.val[0]!.val / 16 = 4 := by
      have : ver.val = 4 := by rw [hv4]; rfl
      omega
    simp only [hv4, ↓reduceIte, WP.spec_ok, hv4']
  · have hne4 : p.val[0]!.val / 16 ≠ 4 := by
      intro hc
      exact hv4 (UScalar.eq_of_val_eq (by rw [hvv, hc]; rfl))
    simp only [hv4, ↓reduceIte, WP.spec_ok, hne4]

theorem is_error_ok (protocol kind : U8) :
    ∃ b, flows.is_error protocol kind = ok b := by
  unfold flows.is_error
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem follow_spec (address : fictionet_core.addresses.Address)
    (old new : fictionet_core.addresses.Endpoint)
    (hsame : ∀ a b, ∃ r, kinds.same a b = ok r) :
    flows.follow address old new ⦃ out =>
      out = address ∨ out = new.address ⦄ := by
  unfold flows.follow
  obtain ⟨b, hb⟩ := hsame old.address new.address
  rw [hb, bind_ok]
  cases b <;> simp [WP.spec_ok]

theorem port_at_spec (p : Slice U8) (at_ : Usize) (h : at_.val + 1 < p.length) :
    flows.port_at p at_ ⦃ _ => True ⦄ := by
  unfold flows.port_at
  step as ⟨b0, _⟩
  step as ⟨i1, hi1⟩
  step as ⟨b1, _⟩

theorem port_at_ok (p : Slice U8) (at_ : Usize) (h : at_.val + 1 < p.length) :
    ∃ v, flows.port_at p at_ = ok v := by
  obtain ⟨v, hv, _⟩ := Library.ok_of_spec (port_at_spec p at_ h)
  exact ⟨v, hv⟩

theorem put_spec (p : Slice U8) (at_ : Usize) (value : U16) (h : at_.val + 1 < p.length) :
    flows.put p at_ value ⦃ out => out.length = p.length ⦄ := by
  unfold flows.put
  step as ⟨a, _⟩
  step as ⟨hi, _⟩
  step as ⟨lo, _⟩
  step as ⟨p1, hp1⟩
  have hp1_len : p1.length = p.length := by simp [Slice.length, hp1]
  step as ⟨i1, hi1⟩
  step as ⟨p2, hp2⟩
  simp [Slice.length, hp2, hp1]

theorem amend_spec (p : Slice U8) (at_ : Usize) (old new : U16) (h : at_.val + 1 < p.length) :
    flows.amend p at_ old new ⦃ out => out.length = p.length ⦄ := by
  unfold flows.amend
  step with port_at_spec p at_ h as ⟨i⟩
  simp only [lift, bind_ok]
  set i1 := ~~~ i
  set i2 := core.convert.num.FromU64U16.from i1
  set i3 := ~~~ old
  set i4 := core.convert.num.FromU64U16.from i3
  have hi2_le : i2.val ≤ 65535 := by
    simp [i2, core.convert.num.FromU64U16.from]; exact Nat.le_of_lt_succ i1.hBounds
  have hi4_le : i4.val ≤ 65535 := by
    simp [i4, core.convert.num.FromU64U16.from]; exact Nat.le_of_lt_succ i3.hBounds
  step as ⟨i5, hi5⟩
  set i6 := core.convert.num.FromU64U16.from new
  have hi6_le : i6.val ≤ 65535 := by
    simp [i6, core.convert.num.FromU64U16.from]; exact Nat.le_of_lt_succ new.hBounds
  step as ⟨total, _⟩
  obtain ⟨i7, hi7, _⟩ := Library.ok_of_spec (CodecMeaning.of_total_spec total)
  rw [hi7, bind_ok]
  obtain ⟨i8, hi8, _⟩ := Library.ok_of_spec (CodecMeaning.value_spec i7)
  rw [hi8, bind_ok]
  exact put_spec p at_ i8 h

theorem write_port_spec (p : Slice U8) (at_ : Usize) (port : U16) (is_summed : Bool)
    (checksum : Usize)
    (hat : at_.val + 1 < p.length)
    (hsum : is_summed = true → checksum.val + 1 < p.length) :
    flows.write_port p at_ port is_summed checksum ⦃ out => out.length = p.length ⦄ := by
  unfold flows.write_port
  step with port_at_spec p at_ hat as ⟨old⟩
  step with put_spec p at_ port hat as ⟨p1, hp1⟩
  cases hsm : is_summed with
  | true =>
    simp only [↓reduceIte]
    have hc := hsum hsm
    apply WP.spec_mono (amend_spec p1 checksum old port (by omega))
    intro out hout
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact hp1

end RouterProofs.Flows
