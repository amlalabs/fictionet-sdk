import FictionetRouter.Groups.flows_may_say
import RouterProofs.Effect.Common
import RouterProofs.Effect.Flows.DirectAndRead
import Library

/-! # Effect of `flows::may_say`

`flows::may_say` returns without error for every slice `p` and flow `flow`.
When it returns `Ok ()`, the packet's speaker has valid ports and matches the
IP family of `flow` (and for ICMP errors, both the outer header and the quoted
packet match `flow`'s IP family). -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

/-- Contract of `kinds::same_family`. -/
def SameFamilySpec : Prop :=
  ∀ a b, ∃ r, kinds.same_family a b = ok r ∧ (r = true ↔ SameFamily a b)

/-- Per-speaker facts established by `flows::may_say p flow = ok (.Ok ())`. -/
structure SpeakerMaySay (p s : Slice U8) (at_ : Usize) (upper : flows.Upper)
    (flow : flows.Flow) : Prop where
  ports : ∃ ports, flows.ports_of s upper = ok (.Ok (some ports)) ∧ PortsValid s upper ports
  v6_src : IsV6 flow.source.address → 40 ≤ s.length ∧ 40 ≤ p.length
  v6_dst : IsV6 flow.destination.address → 40 ≤ s.length ∧ 40 ≤ p.length
  v4_src : IsV4 flow.source.address → 20 ≤ s.length ∧ 20 ≤ p.length
  v4_dst : IsV4 flow.destination.address → 20 ≤ s.length ∧ 20 ≤ p.length
  quoted_ge : at_.val > 0 → 28 ≤ at_.val ∧ at_.val + 20 ≤ p.length

/-- What `flows::may_say p flow = ok (.Ok ())` guarantees for `flows::write`. -/
structure MaySayOk (p : Slice U8) (flow : flows.Flow) : Prop where
  speaker : ∀ at_ upper (s : Slice U8),
    flows.speaker p = ok (at_, upper) →
    s.val = p.val.drop at_.val →
    SpeakerMaySay p s at_ upper flow

private theorem isV6_of_sameFamily {a b : fictionet_core.addresses.Address}
    (h : SameFamily a b) (ha : IsV6 a) : IsV6 b := by
  rcases ha with ⟨x, rfl⟩
  rcases h with ⟨_, _, hc, _⟩ | ⟨_, y, _, hy⟩
  · cases hc
  · exact ⟨y, hy⟩

theorem may_say_spec (hlen : HeaderLenSpec) (hsf : SameFamilySpec)
    (p : Slice U8) (flow : flows.Flow) :
    flows.may_say p flow ⦃ r => r = .Ok () → MaySayOk p flow ⦄ := by
  unfold flows.may_say
  obtain ⟨⟨at0, u0⟩, hspk_orig, hsp⟩ := speaker_ok hlen p
  simp only [hspk_orig, bind_ok, uncurry_apply_pair]
  have hle := hsp.at_le
  step as ⟨said, hsaid, hsaid_len⟩
  have hup := hsp.said_valid said hsaid
  obtain ⟨rp, hrp_orig, hrp⟩ := Library.ok_of_spec (ports_of_spec said u0 hup)
  rw [hrp_orig, bind_ok]
  cases rp with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok opt_p =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with direct_spec hlen said u0 hup as ⟨rd, hrd⟩
    cases rd with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok]
    | Ok opt_d =>
      simp only [bind_ok]
      cases opt_p with
      | none =>
        dsimp only; rw [WP.spec_ok]; intro h; cases h
      | some ports =>
        cases opt_d with
        | none =>
          dsimp only; rw [WP.spec_ok]; intro h; cases h
        | some old =>
          dsimp only
          obtain ⟨new, hnew, hnew_eq⟩ := as_said_ok at0 flow
          rw [hnew, bind_ok]
          cases ports <;>
          · dsimp only
            simp only [bind_ok, uncurry_apply_pair]
            have hi : ∃ i, fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from old.protocol = ok i := by
              unfold fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from; cases old.protocol <;> exact ⟨_, rfl⟩
            have hi1 : ∃ i1, fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from new.protocol = ok i1 := by
              unfold fictionet_net.U8.Insts.CoreConvertFromIpProtocol.from; cases new.protocol <;> exact ⟨_, rfl⟩
            obtain ⟨i, hfi⟩ := hi
            obtain ⟨i1, hfi1⟩ := hi1
            rw [hfi, bind_ok, hfi1, bind_ok]
            obtain ⟨b, hb, hbf⟩ := hsf new.source.address old.source.address
            rw [hb, bind_ok]
            obtain ⟨b1, hb1, hb1f⟩ := hsf new.destination.address old.source.address
            rw [hb1, bind_ok]
            split
            · rw [WP.spec_ok]; intro h; cases h
            · rename_i hbad
              rw [WP.spec_ok]
              intro _
              have hbt : b = true := by
                cases b with | true => rfl | false => simp at hbad
              have hb1t : b1 = true := by
                cases b1 with | true => rfl | false => simp at hbad
              have hsf_s := hbf.mp hbt
              have hsf_d := hb1f.mp hb1t
              have ⟨hsf_fs, hsf_fd⟩ :
                  SameFamily flow.source.address old.source.address ∧
                  SameFamily flow.destination.address old.source.address := by
                rw [hnew_eq] at hsf_s hsf_d
                by_cases hgt : at0 > 0#usize
                · simp only [hgt, ↓reduceIte] at hsf_s hsf_d
                  exact ⟨hsf_d, hsf_s⟩
                · simp only [hgt, ↓reduceIte] at hsf_s hsf_d
                  exact ⟨hsf_s, hsf_d⟩
              constructor
              intro at_ upper s hspk_eq hs_eq
              have hsp_eq : (at0, u0) = (at_, upper) :=
                Library.ok_inj (hspk_orig.symm.trans hspk_eq)
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsp_eq
              have hs_same : s = said := Effect.Common.slice_eq (hs_eq.trans hsaid.symm)
              subst s
              have ⟨pr_u, at_u, hupper_eq, _⟩ := hrp
              have hne_hid : u0 ≠ .Hidden := by rw [hupper_eq]; simp
              have h20s : 20 ≤ said.length := by
                rw [hupper_eq] at hup
                rcases hup with ⟨h20, _⟩ | ⟨h40, _⟩ <;> omega
              have hslen_add : said.length + at0.val = p.length := by omega
              refine
                { ports := ⟨_, hrp_orig, hrp⟩
                  v6_src := ?_
                  v6_dst := ?_
                  v4_src := fun _ => ⟨h20s, by omega⟩
                  v4_dst := fun _ => ⟨h20s, by omega⟩
                  quoted_ge := ?_ }
              · intro hv6f
                have hv6old := isV6_of_sameFamily hsf_fs hv6f
                have ⟨h40s, hv6s⟩ := hrd.1.mp hv6old
                by_cases hat0 : at0.val > 0
                · rcases hsp.same_ver said hat0 hne_hid hsaid with ⟨_, hc⟩ | ⟨h40p, _, _, _⟩
                  · omega
                  · exact ⟨h40s, h40p⟩
                · exact ⟨h40s, by omega⟩
              · intro hv6f
                have hv6old := isV6_of_sameFamily hsf_fd hv6f
                have ⟨h40s, hv6s⟩ := hrd.1.mp hv6old
                by_cases hat0 : at0.val > 0
                · rcases hsp.same_ver said hat0 hne_hid hsaid with ⟨_, hc⟩ | ⟨h40p, _, _, _⟩
                  · omega
                  · exact ⟨h40s, h40p⟩
                · exact ⟨h40s, by omega⟩
              · intro hat0
                have ⟨_, h28⟩ := hsp.outer_ge hat0
                have h20add : at0.val + 20 ≤ p.length := by
                  rw [← hslen_add, Nat.add_comm]
                  exact Nat.add_le_add_right h20s at0.val
                have hltp : at0.val < p.length :=
                  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 20)) h20add
                exact ⟨h28 hltp, h20add⟩

theorem may_say_ok (hlen : HeaderLenSpec) (hsf : SameFamilySpec)
    (p : Slice U8) (flow : flows.Flow) :
    ∃ r, flows.may_say p flow = ok r ∧ (r = .Ok () → MaySayOk p flow) :=
  Library.ok_of_spec (may_say_spec hlen hsf p flow)

end RouterProofs.Flows
