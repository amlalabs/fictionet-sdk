import FictionetRouter.Groups.flows_quote_of
import FictionetRouter.Groups.flows_ports_of
import RouterProofs.Effect.Flows.Basic
import RouterProofs.Effect.Flows.Upper
import Library

/-! # Effects of `flows::quote_of` and `flows::ports_of`

Under `UpperValid p upper`, both `flows::quote_of` and `flows::ports_of`
return without error, giving exact bounds on the quoted-packet offset and port
offsets inside `p`. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

/-- Exact bounds guaranteed by `flows::ports_of` when it returns `Ok (some ports)`. -/
def PortsValid (p : Slice U8) (upper : flows.Upper) (ports : flows.Ports) : Prop :=
  ∃ pr at_, upper = .Here pr at_ ∧
    match ports with
    | .Both a => a = at_ ∧ a.val + 4 ≤ p.length
    | .Source a => a.val = at_.val + 4 ∧ at_.val + 8 ≤ p.length
    | .Destination a => a.val = at_.val + 4 ∧ at_.val + 8 ≤ p.length

theorem quote_of_spec (p : Slice U8) (upper : flows.Upper) (hup : UpperValid p upper) :
    flows.quote_of p upper ⦃ o =>
      ∀ q, o = some q →
        20 ≤ q.val ∧ q.val ≤ p.length ∧
        (q.val < p.length → 28 ≤ q.val) ∧
        (p.val[0]!.val / 16 = 6 → 40 ≤ q.val ∧ (q.val < p.length → 48 ≤ q.val)) ⦄ := by
  unfold flows.quote_of
  cases upper with
  | Hidden =>
    rw [WP.spec_ok]; intro _ h; cases h
  | Elsewhere _ =>
    rw [WP.spec_ok]; intro _ h; cases h
  | Here pr at_ =>
    have h0 : 0 < p.length := by rcases hup with ⟨h20, _⟩ | ⟨h40, _⟩ <;> omega
    step with is_icmp_spec p pr h0 as ⟨bi, _⟩
    cases bi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; intro _ h; cases h
    | true =>
      simp only [↓reduceIte]
      by_cases hge : at_ >= Slice.len p
      · simp only [hge, ↓reduceIte, WP.spec_ok]; intro _ h; cases h
      · simp only [hge, ↓reduceIte]
        have hlt : at_.val < p.length := by scalar_tac
        step as ⟨kind, _⟩
        obtain ⟨be, hbe⟩ := is_error_ok pr kind
        rw [hbe, bind_ok]
        cases be with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; intro _ h; cases h
        | true =>
          simp only [↓reduceIte]
          step as ⟨rem, hrem⟩
          by_cases hshort : rem < 8#usize
          · simp only [hshort, ↓reduceIte, WP.spec_ok]
            intro q hq
            have hqv : q.val = p.length := by
              cases hq; simp
            rcases hup with ⟨h20, _, _, hv4⟩ | ⟨h40, _, _, hv6⟩
            · exact ⟨by omega, by omega, fun h => by omega, fun hv6 => by omega⟩
            · exact ⟨by omega, by omega, fun h => by omega, fun _ => ⟨by omega, fun h => by omega⟩⟩
          · simp only [hshort, ↓reduceIte]
            have h8 : at_.val + 8 ≤ p.length := by scalar_tac
            step as ⟨q, hq⟩
            intro q' hq'
            cases hq'
            rcases hup with ⟨h20, hat20, hatle, hv4⟩ | ⟨h40, hat40, hatle, hv6⟩
            · exact ⟨by omega, by omega, fun _ => by omega, fun hv6 => by omega⟩
            · exact ⟨by omega, by omega, fun _ => by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩

theorem ports_of_spec (p : Slice U8) (upper : flows.Upper) (hup : UpperValid p upper) :
    flows.ports_of p upper ⦃ r =>
      match r with
      | .Ok (some ports) => PortsValid p upper ports
      | _ => True ⦄ := by
  unfold flows.ports_of
  cases upper with
  | Hidden =>
    rw [WP.spec_ok]; trivial
  | Elsewhere pr =>
    have h0 : 0 < p.length := by rcases hup with ⟨h20, _⟩ | ⟨h40, _⟩ <;> omega
    simp only [lift, bind_ok]
    set left := core.num.Usize.saturating_sub (Slice.len p) (Slice.len p)
    have hleft0 : left.val = 0 := by
      rw [show left = core.num.Usize.saturating_sub (Slice.len p) (Slice.len p) from rfl,
        Library.usize_saturating_sub_val]
      omega
    by_cases htu : (pr = fictionet_proto_ip.ip.protocol.TCP) || (pr = fictionet_proto_ip.ip.protocol.UDP)
    · simp only [htu, ↓reduceIte]
      have hlt4 : left < 4#usize := by scalar_tac
      simp only [hlt4, ↓reduceIte, WP.spec_ok]
    · simp only [htu, Bool.false_eq_true, ↓reduceIte]
      step with is_icmp_spec p pr h0 as ⟨bi, _⟩
      cases bi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      | true =>
        simp only [↓reduceIte]
        have hlt8 : left < 8#usize := by scalar_tac
        simp only [hlt8, ↓reduceIte, WP.spec_ok]
  | Here pr at_ =>
    have h0 : 0 < p.length := by rcases hup with ⟨h20, _⟩ | ⟨h40, _⟩ <;> omega
    have hatle : at_.val ≤ p.length := by rcases hup with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
    simp only [lift, bind_ok]
    set left := core.num.Usize.saturating_sub (Slice.len p) at_
    have hleftv : left.val = p.length - at_.val := by
      rw [show left = core.num.Usize.saturating_sub (Slice.len p) at_ from rfl,
        Library.usize_saturating_sub_val, Slice.len_val]
    by_cases htu : (pr = fictionet_proto_ip.ip.protocol.TCP) || (pr = fictionet_proto_ip.ip.protocol.UDP)
    · simp only [htu, ↓reduceIte]
      by_cases hlt4 : left < 4#usize
      · simp only [hlt4, ↓reduceIte, WP.spec_ok]
      · simp only [hlt4, ↓reduceIte, WP.spec_ok]
        exact ⟨pr, at_, rfl, rfl, by scalar_tac⟩
    · simp only [htu, Bool.false_eq_true, ↓reduceIte]
      step with is_icmp_spec p pr h0 as ⟨bi, _⟩
      cases bi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      | true =>
        simp only [↓reduceIte]
        by_cases hlt8 : left < 8#usize
        · simp only [hlt8, ↓reduceIte, WP.spec_ok]
        · simp only [hlt8, ↓reduceIte]
          have h8 : at_.val + 8 ≤ p.length := by scalar_tac
          step as ⟨kind, _⟩
          split
          · split
            · step as ⟨a4, ha4⟩; exact ⟨_, at_, rfl, by omega, h8⟩
            · step as ⟨a4, ha4⟩; exact ⟨_, at_, rfl, by omega, h8⟩
            · simp only [WP.spec_ok]
          · split
            · step as ⟨a4, ha4⟩; exact ⟨_, at_, rfl, by omega, h8⟩
            · step as ⟨a4, ha4⟩; exact ⟨_, at_, rfl, by omega, h8⟩
            · simp only [WP.spec_ok]
          · simp only [WP.spec_ok]

end RouterProofs.Flows
