import FictionetRouter.Groups.flows_write_direct
import FictionetRouter.Groups.flows_write
import RouterProofs.Effect.Common
import RouterProofs.Effect.Flows.MaySay
import RouterProofs.Effect.Flows.WriteAddresses
import Library

/-! # Effects of `flows::write_direct` and `flows::write`

`flows::write` rewrites a packet (or the packet quoted by an ICMP error) to
belong to `flow` while incrementally updating checksums. For every slice `p`
with `p.length + 18 ≤ Usize.max` and every `flow`, `flows::write` returns
without error and preserves `p.length`. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Flows

private theorem spec_bind {α β : Type} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hm : m ⦃ P ⦄) (hf : ∀ a, P a → f a ⦃ Q ⦄) :
    (Std.bind m f) ⦃ Q ⦄ := by
  obtain ⟨a, ha, hpa⟩ := Library.ok_of_spec hm
  rw [ha, bind_ok]
  exact hf a hpa

theorem write_direct_spec (p : Slice U8) (upper : flows.Upper) (flow : flows.Flow)
    (hup : UpperValid p upper)
    (hmax : p.length + 18 ≤ Usize.max)
    (h4 : IsV4 flow.source.address → IsV4 flow.destination.address → 20 ≤ p.length)
    (h6 : IsV6 flow.source.address → IsV6 flow.destination.address → 40 ≤ p.length) :
    flows.write_direct p upper flow ⦃ res => res.2.length = p.length ⦄ := by
  unfold flows.write_direct
  step with ports_of_spec p upper hup as ⟨rp, hrp⟩
  cases rp with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases upper with
    | Hidden =>
      dsimp only; rw [WP.spec_ok]
    | Elsewhere _ =>
      dsimp only; rw [WP.spec_ok]
    | Here pr at_ =>
      cases opt with
      | none =>
        dsimp only; rw [WP.spec_ok]
      | some ports =>
        dsimp only
        have hpv : PortsValid p (.Here pr at_) ports := hrp
        obtain ⟨_, _, _, hpb⟩ := hpv
        have hat_le : at_.val ≤ p.length := by
          rcases hup with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
        obtain ⟨⟨⟨was, now⟩, p1⟩, hwa_run, hwa_len⟩ := Library.ok_of_spec
          (write_addresses_spec p flow.source.address flow.destination.address h4 h6)
        dsimp only at hwa_len
        simp only [hwa_run, bind_ok, uncurry_apply_pair]
        refine spec_bind (P := fun cs => cs.val ≤ p.length + 16) ?_ ?_
        · split
          · apply WP.spec_mono (Usize.add_spec (x := at_) (y := 16#usize) (by scalar_tac))
            intro cs hcs; scalar_tac
          · apply WP.spec_mono (Usize.add_spec (x := at_) (y := 6#usize) (by scalar_tac))
            intro cs hcs; scalar_tac
          · apply WP.spec_mono (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
            intro cs hcs; scalar_tac
        · intro cs hcs_le
          step as ⟨cs2, hcs2⟩
          refine spec_bind (P := fun is_summed => is_summed = true → cs.val + 1 < p1.length) ?_ ?_
          · by_cases hge : Slice.len p1 >= cs2
            · simp only [hge, ↓reduceIte]
              have hcs_in : cs.val + 1 < p1.length := by scalar_tac
              step with port_at_spec p1 cs hcs_in as ⟨_⟩
              intro _; exact hcs_in
            · simp only [hge, ↓reduceIte, WP.spec_ok]; intro h; cases h
          · intro is_summed his_summed
            refine spec_bind (P := fun p2 => p2.length = p.length) ?_ ?_
            · by_cases ha : (is_summed && (pr != fictionet_proto_ip.ip.protocol.ICMP)) = true
              · simp only [ha, ↓reduceIte]
                have hsm : is_summed = true := by cases is_summed <;> simp_all
                apply WP.spec_mono (amend_spec p1 cs was now (his_summed hsm))
                intro p2 hp2; omega
              · simp only [ha, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; exact hwa_len
            · intro p2 hp2_len
              refine spec_bind (P := fun p3 => p3.length = p.length) ?_ ?_
              · cases ports with
                | Both a =>
                  obtain ⟨_, h4a⟩ := hpb
                  step with write_port_spec p2 a flow.source.port is_summed cs (by omega)
                    (fun h => by have := his_summed h; omega) as ⟨p4, hp4_len⟩
                  step as ⟨i2, hi2⟩
                  apply WP.spec_mono (write_port_spec p4 i2 flow.destination.port is_summed cs
                    (by scalar_tac) (fun h => by have := his_summed h; omega))
                  intro p3 hp3_len; omega
                | Source a =>
                  obtain ⟨_, h8a⟩ := hpb
                  apply WP.spec_mono (write_port_spec p2 a flow.source.port is_summed cs (by omega)
                    (fun h => by have := his_summed h; omega))
                  intro p3 hp3_len; omega
                | Destination a =>
                  obtain ⟨_, h8a⟩ := hpb
                  apply WP.spec_mono (write_port_spec p2 a flow.destination.port is_summed cs
                    (by omega) (fun h => by have := his_summed h; omega))
                  intro p3 hp3_len; omega
              · intro p3 hp3_len
                by_cases hudp : (is_summed && decide (pr = fictionet_proto_ip.ip.protocol.UDP)) = true
                · simp only [hudp, ↓reduceIte]
                  have hsm : is_summed = true := by cases is_summed <;> simp_all
                  have hcs_p3 : cs.val + 1 < p3.length := by have := his_summed hsm; omega
                  step with port_at_spec p3 cs hcs_p3 as ⟨z⟩
                  by_cases hz : z = 0#u16
                  · simp only [hz, ↓reduceIte]
                    step with put_spec p3 cs 65535#u16 hcs_p3 as ⟨p4, hp4_len⟩
                    exact hp4_len.trans hp3_len
                  · simp only [hz, ↓reduceIte, WP.spec_ok]; exact hp3_len
                · simp only [hudp, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; exact hp3_len

theorem write_spec (hlen : HeaderLenSpec) (hsf : SameFamilySpec)
    (hsame : ∀ a b, ∃ r, kinds.same a b = ok r)
    (p : Slice U8) (flow : flows.Flow) (hmax : p.length + 18 ≤ Usize.max) :
    flows.write p flow ⦃ res => res.2.length = p.length ⦄ := by
  unfold flows.write
  step with may_say_spec hlen hsf p flow as ⟨rm, hrm⟩
  cases rm with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hms := hrm rfl
    obtain ⟨⟨at_, upper⟩, hspk, hsp⟩ := speaker_ok hlen p
    simp only [hspk, bind_ok, uncurry_apply_pair]
    obtain ⟨new, hnew, hnew_eq⟩ := as_said_ok at_ flow
    rw [hnew, bind_ok]
    let said : Slice U8 := Slice.from (p.val.drop at_.val) (by
      have := p.property; simp only [List.length_drop]; scalar_tac)
    have hsaid : said.val = p.val.drop at_.val := Slice.from_val _ _
    have hms_sp := hms.speaker at_ upper said hspk hsaid
    by_cases hat0 : at_ = 0#usize
    · simp only [hat0, ↓reduceIte]
      have hs_eq : said = p := Effect.Common.slice_eq (by simpa [hat0] using hsaid)
      have hnew_fl : new = flow := by rw [hnew_eq, hat0]; simp
      rw [hnew_fl]
      exact write_direct_spec p upper flow (hs_eq ▸ hsp.said_valid said hsaid) hmax
        (fun h _ => (hms_sp.v4_src h).2) (fun h _ => (hms_sp.v6_src h).2)
    · simp only [hat0, ↓reduceIte]
      have hat_pos : at_.val > 0 := by
        have : at_.val ≠ 0 := fun hz => hat0 (UScalar.eq_of_val_eq hz)
        omega
      obtain ⟨h28, hat20⟩ := hms_sp.quoted_ge hat_pos
      obtain ⟨⟨aw1, aw2⟩, haw_run, haw⟩ := Library.ok_of_spec
        (addresses_with_spec hlen hsame p (some flow))
      dsimp only at haw
      simp only [haw_run, bind_ok, uncurry_apply_pair]
      have hle := hsp.at_le
      step as ⟨quoted, back, hq, hq_len, hback⟩
      have hq_eq : quoted = said := Effect.Common.slice_eq (hq.trans hsaid.symm)
      step with sum_spec quoted as ⟨before⟩
      have hnew_turn : new = { flow with source := flow.destination, destination := flow.source } := by
        rw [hnew_eq]; have : at_ > 0#usize := by scalar_tac
        simp [this]
      obtain ⟨⟨r1, quoted1⟩, hwd_run, hwd_len⟩ := Library.ok_of_spec
        (write_direct_spec quoted upper new (hq_eq ▸ hsp.said_valid said hsaid) (by omega)
          (fun h _ => by rw [hnew_turn] at h; rw [hq_eq]; exact (hms_sp.v4_dst h).1)
          (fun h _ => by rw [hnew_turn] at h; rw [hq_eq]; exact (hms_sp.v6_dst h).1))
      dsimp only at hwd_len
      simp only [hwd_run, bind_ok, uncurry_apply_pair]
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, WP.spec_ok, Slice.length, hback quoted1]
      | Ok u1 =>
        cases u1
        simp only [bind_ok]
        step with sum_spec quoted1 as ⟨after⟩
        step as ⟨cs, hcs⟩
        have hp1_len : (back quoted1).length = p.length := by
          simp [Slice.length, hback quoted1]
        step with amend_spec (back quoted1) cs before after (by omega) as ⟨p2, hp2_len⟩
        have haw4 : IsV4 aw1 → IsV4 aw2 → 20 ≤ p2.length := fun _ _ => by omega
        have haw6 : IsV6 aw1 → IsV6 aw2 → 40 ≤ p2.length := by
          intro hv6_1 _
          rcases haw with hiff | ⟨fl, hfl, heq⟩
          · have ⟨h40, _⟩ := hiff.mp hv6_1; omega
          · cases hfl; rw [heq] at hv6_1; have ⟨_, h40p⟩ := hms_sp.v6_src hv6_1; omega
        obtain ⟨⟨⟨before1, after1⟩, p3⟩, hwa_run, hwa_len⟩ := Library.ok_of_spec
          (write_addresses_spec p2 aw1 aw2 haw4 haw6)
        dsimp only at hwa_len
        simp only [hwa_run, bind_ok, uncurry_apply_pair]
        step as ⟨b0, _⟩
        step as ⟨ver, _, _⟩
        by_cases hv6 : ver = 6#u8
        · simp only [hv6, ↓reduceIte]
          step with amend_spec p3 cs before1 after1 (by omega) as ⟨p4, hp4_len⟩
          omega
        · simp only [hv6, ↓reduceIte, WP.spec_ok]; omega

theorem write_ok (hlen : HeaderLenSpec) (hsf : SameFamilySpec)
    (hsame : ∀ a b, ∃ r, kinds.same a b = ok r)
    (p : Slice U8) (flow : flows.Flow) (hmax : p.length + 18 ≤ Usize.max) :
    ∃ res, flows.write p flow = ok res ∧ res.2.length = p.length :=
  Library.ok_of_spec (write_spec hlen hsf hsame p flow hmax)

end RouterProofs.Flows
