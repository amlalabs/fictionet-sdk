import FictionetRouterCounted.flows_addresses
import FictionetRouterCounted.flows_after_fragment
import FictionetRouterCounted.flows_sum
import FictionetRouterCounted.flows_upper
import FictionetRouterCounted.rules_Refusal
import FictionetRouterCounted.flows_speaker
import FictionetRouterCounted.flows_direct
import FictionetRouterCounted.flows_read
import FictionetRouterCounted.flows_addresses_with
import FictionetRouterCounted.flows_may_say
import FictionetRouterCounted.flows_write_addresses
import FictionetRouterCounted.flows_write_direct
import FictionetRouterCounted.flows_write
import CodecWork.Blocks
import RouterProofs.Effect.Common
import RouterProofs.Work.Common
import RouterProofs.Work.FlowsIp
import RouterProofs.Effect.Flows.Write

/-! # Counted step bounds for `flows`

Tight linear step bounds in terms of input slice length for every function in
`router/src/flows.rs`, plus combined totality-and-bound corollaries for the
packet readers and `flows::write`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_router.Counted

open RouterProofs.Work.FlowsIp RouterProofs.Work.Common RouterProofs.Effect.Common

theorem flows.addresses.work (p : Slice Std.U8) :
    Bounded (flows.addresses p) 55 := by
  have hfix := ipv6_fixed_tight p
  unfold flows.addresses
  bound_done

theorem flows.after_fragment.work (next : Std.U8) :
    Bounded (flows.after_fragment next) 25 := by
  unfold flows.after_fragment
  refine Bounded.bind_tick_sub ?_ (by omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_lift
    intro s hs
    have hsl : s.length = 0 := by
      simp only [Std.lift, Std.Array.empty, ok.injEq] at hs; subst hs; simp [Array.to_slice, Slice.length]
    have hup : Bounded (fictionet_proto_ip.Counted.ipv6.upper s next 0#usize) 15 := by
      unfold fictionet_proto_ip.Counted.ipv6.upper fictionet_proto_ip.Counted.ipv6.walk_to_upper
      exact (Bounded.bind_tick (Bounded.bind_tick
        ((walk_to_upper_loop_tight s .Ends next 0#usize).mono
          (Nat.le_of_eq (by rw [Slice.len_val, hsl, Nat.zero_sub, Nat.zero_add] :
            (Slice.len s).val - (0#usize).val + 10 = 10))))).mono (by decide)
    bound_done

theorem flows.sum.work (octets : Slice Std.U8) :
    Bounded (flows.sum octets) (octets.length / 2 + 155) := by
  unfold flows.sum
  bound_done

private theorem flows_after_fragment_ne_here {next : Std.U8} {pr : Std.U8} {at_ : Std.Usize} {c : Nat}
    (h : (flows.after_fragment next).run = ok (.Here pr at_, c)) : False := by
  have hdown := (flows.after_fragment.erase next (.Here pr at_)).2 ⟨c, h⟩
  unfold fictionet_router.flows.after_fragment at hdown
  split at hdown
  · cases ok.injEq.mp hdown
  · simp only [Std.lift, bind_ok] at hdown
    obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
    split at hdown <;> cases ok.injEq.mp hdown

/-- When `flows::upper` returns `Upper.Here`, it never enters `ipv6::decode`. -/
theorem flows.upper.work_here (p : Slice Std.U8) {pr : Std.U8} {at_ : Std.Usize} {c : Nat}
    (hrun : (flows.upper p).run = ok (.Here pr at_, c)) :
    c ≤ p.length + 70 := by
  unfold flows.upper at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨b, c2, c3, hb, hrun, hc1⟩ := run_bind_inv_explicit hrun
  have hc2 := (fictionet_proto_ip.Counted.icmp.valid_v4_quote.bounded p).run_le hb
  cases b with
  | true =>
    simp only [↓reduceIte] at hrun
    obtain ⟨_, c4, c5, h1, hrun, hc3⟩ := run_bind_inv_explicit hrun; obtain ⟨_, hc4⟩ := run_lift_inv h1
    obtain ⟨_, c6, c7, h2, hrun, hc5⟩ := run_bind_inv_explicit hrun; obtain ⟨_, hc6⟩ := run_lift_inv h2
    obtain ⟨_, c8, c9, h3, hrun, hc7⟩ := run_bind_inv_explicit hrun; obtain ⟨_, hc8⟩ := run_lift_inv h3
    obtain ⟨_, c10, c11, h4, hrun, hc9⟩ := run_bind_inv_explicit hrun; obtain ⟨_, hc10⟩ := run_lift_inv h4
    obtain ⟨_, c12, c13, h5, hrun, hc11⟩ := run_bind_inv_explicit hrun; obtain ⟨_, hc12⟩ := run_lift_inv h5
    split at hrun
    · cases (run_pure_value_ok hrun).1
    · obtain ⟨_, c14, c15, hlen, hrun, hc13⟩ := run_bind_inv_explicit hrun
      have hc14 := (header.ipv4_header_len.bounded p).run_le hlen
      have hc15 := (run_pure_value_ok hrun).2
      have hcost : fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost + header.ipv4_header_len.cost ≤ 20 := by decide
      omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨o, c4, c5, hfix, hrun, hc3⟩ := run_bind_inv_explicit hrun
    have hc4 := (ipv6_fixed_tight p).run_le hfix
    cases o with
    | none => cases (run_pure_value_ok hrun).1
    | some fixed =>
      obtain ⟨o1, c6, c7, hup, hrun, hc5⟩ := run_bind_inv_explicit hrun
      have hc6 := (upper_skipping_ah_tight p fixed.next_header fictionet_proto_ip.ipv6.HEADER).run_le hup
      cases o1 with
      | some p1 =>
        rcases p1 with ⟨pr1, at1⟩
        dsimp only at hrun
        have hc7 := (run_pure_value_ok hrun).2
        have hcost : fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost ≤ 10 := by decide
        omega
      | none =>
        obtain ⟨r, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
        cases r with
        | Err _ => cases (run_pure_value_ok hrun).1
        | Ok pkt =>
          rcases pkt with ⟨_, tail, _, _, _⟩
          dsimp only at hrun
          cases tail with
          | Upper _ _ => dsimp only at hrun; cases (run_pure_value_ok hrun).1
          | Ipsec _ _ =>
            dsimp only at hrun
            split at hrun <;> cases (run_pure_value_ok hrun).1
          | NoNext _ => dsimp only at hrun; cases (run_pure_value_ok hrun).1
          | Fragment _ =>
            dsimp only at hrun
            obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
            exact absurd hrun flows_after_fragment_ne_here

theorem flows.protocol.work_of_here (p : Slice Std.U8) {pr : Std.U8} {at_ : Std.Usize}
    (h : fictionet_router.flows.upper p = ok (.Here pr at_)) :
    Bounded (flows.protocol p) (p.length + 80) := by
  apply bounded_of_run
  intro res c hrun
  unfold flows.protocol at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨u, c2, c3, hu, hrun, hc1⟩ := run_bind_inv_explicit hrun
  have hu_eq : u = .Here pr at_ := by
    have hdown := (flows.upper.erase p u).2 ⟨c2, hu⟩
    rw [h] at hdown; exact (ok.injEq.mp hdown).symm
  subst hu_eq
  have hc2 := flows.upper.work_here p hu
  obtain ⟨_, c4, c5, hl, hrun, hc3⟩ := run_bind_inv_explicit hrun
  obtain ⟨_, hc4⟩ := run_lift_inv hl
  have hc5 := (run_pure_value_ok hrun).2
  omega

theorem flows.direct.work_of_here (p : Slice Std.U8) (upper : flows.Upper)
    {pr : Std.U8} {at_ : Std.Usize}
    (h : fictionet_router.flows.upper p = ok (.Here pr at_)) :
    Bounded (flows.direct p upper) (p.length + 180) := by
  have hproto := flows.protocol.work_of_here p h
  unfold flows.direct
  bound_done_split

theorem flows.upper.work (p : Slice Std.U8) :
    Bounded (flows.upper p) (11 * p.length + 230) := by
  have hcv1 : fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost ≤ 10 := by decide
  have hcv2 : header.ipv4_header_len.cost ≤ 20 := by decide
  unfold flows.upper
  refine (Bounded.bind_tick (K := fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
    (45 + ((p.length + 12) + ((10 * p.length + 130) + 25)))) ?_).mono (by omega)
  refine Bounded.bind (fictionet_proto_ip.Counted.icmp.valid_v4_quote.bounded p) fun b => ?_
  cases b with
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.ite_same (fun _ => Bounded.pure_le _ _) fun _ =>
      (Bounded.bind (K₂ := 0) (header.ipv4_header_len.bounded p) fun _ => Bounded.pure _).mono (by omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind (ipv6_fixed_tight p) fun o => ?_
    cases o with
    | none => exact Bounded.pure_le _ _
    | some fixed =>
      refine Bounded.bind (upper_skipping_ah_tight p fixed.next_header fictionet_proto_ip.ipv6.HEADER) fun o1 => ?_
      cases o1 with
      | some _ => exact Bounded.pure_le _ _
      | none =>
        refine Bounded.bind (ipv6_decode_tight
          fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p) fun r => ?_
        cases r with
        | Err _ => exact Bounded.pure_le _ _
        | Ok pkt =>
          rcases pkt with ⟨_, tail, _, _, _⟩
          dsimp only
          cases tail with
          | Upper _ _ => exact Bounded.pure_le _ _
          | NoNext _ => exact Bounded.pure_le _ _
          | Ipsec _ _ =>
            dsimp only
            split <;> exact Bounded.pure_le _ _
          | Fragment _ => exact Bounded.bind_lift fun i _ => flows.after_fragment.work i

/-- Joint bound on `flows::speaker`: linear `≤ 12 * len + 350` always, and
`≤ 2 * len + 160` (with `upper` on the speaker slice returning `Here`) when
`speaker` returns `Upper.Here`. -/
theorem flows.speaker.work_split (p : Slice Std.U8) {res : Std.Usize × flows.Upper} {c : Nat}
    (hrun : (flows.speaker p).run = ok (res, c)) :
    c ≤ 12 * p.length + 350 ∧
    (∀ pr at2, res.2 = .Here pr at2 →
      c ≤ 2 * p.length + 160 ∧
      ∃ s : Slice Std.U8,
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) p { start := res.1 } = ok s ∧
        fictionet_router.flows.upper s = ok (.Here pr at2)) := by
  unfold flows.speaker at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨u0, c2, c3, hu0, hrun, hc1⟩ := run_bind_inv_explicit hrun
  obtain ⟨o, c4, c5, ho, hrun, hc3⟩ := run_bind_inv_explicit hrun
  have hc4 := (flows.quote_of.bounded p u0).run_le ho
  have hqc : flows.quote_of.cost ≤ 15 := by decide
  cases o with
  | none =>
    have ⟨hres, hc5⟩ := run_pure_value_ok hrun
    subst hres
    have hc2_all := (flows.upper.work p).run_le hu0
    refine ⟨by omega, fun pr at2 heq => ?_⟩
    subst heq
    have hc2_h := flows.upper.work_here p hu0
    have hidx : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) p { start := 0#usize } = ok p := by
      simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
      apply Slice.ext; simp [Slice.drop]
    exact ⟨by omega, p, hidx, (flows.upper.erase p (.Here pr at2)).2 ⟨c2, hu0⟩⟩
  | some at1 =>
    have hu0_here : ∃ pr0 at0, u0 = .Here pr0 at0 := by
      cases u0 with
      | Here pr0 at0 => exact ⟨pr0, at0, rfl⟩
      | Elsewhere _ =>
        have hdown := (flows.quote_of.erase p _ (some at1)).2 ⟨c4, ho⟩
        simp [fictionet_router.flows.quote_of] at hdown
      | Hidden =>
        have hdown := (flows.quote_of.erase p _ (some at1)).2 ⟨c4, ho⟩
        simp [fictionet_router.flows.quote_of] at hdown
    obtain ⟨pr0, at0, rfl⟩ := hu0_here
    have hc2_h := flows.upper.work_here p hu0
    by_cases hlt : at1 < Slice.len p
    · simp only [hlt, ↓reduceIte] at hrun
      obtain ⟨_, c6, c7, h1, hrun, hc5⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc6⟩ := run_lift_inv h1
      obtain ⟨_, c8, c9, h2, hrun, hc7⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc8⟩ := run_lift_inv h2
      obtain ⟨_, c10, c11, h3, hrun, hc9⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc10⟩ := run_lift_inv h3
      obtain ⟨_, c12, c13, h4, hrun, hc11⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc12⟩ := run_lift_inv h4
      split at hrun
      · have ⟨hres, hc13⟩ := run_pure_value_ok hrun
        subst hres
        exact ⟨by omega, fun _ _ h => by cases h⟩
      · obtain ⟨s, c14, c15, hs, hrun, hc13⟩ := run_bind_inv_explicit hrun
        obtain ⟨hs_ok, hc14⟩ := run_lift_inv hs
        have hslen : s.length ≤ p.length := by have := Counted.len_index_range_from hs_ok; omega
        obtain ⟨u, c16, c17, hu, hrun, hc15⟩ := run_bind_inv_explicit hrun
        have ⟨hres, hc17⟩ := run_pure_value_ok hrun
        subst hres
        have hc16_all := (flows.upper.work s).run_le hu
        refine ⟨by omega, fun pr at2 heq => ?_⟩
        subst heq
        have hc16_h := flows.upper.work_here s hu
        exact ⟨by omega, s, hs_ok, (flows.upper.erase s (.Here pr at2)).2 ⟨c16, hu⟩⟩
    · simp only [hlt, ↓reduceIte] at hrun
      obtain ⟨s, c6, c7, hs, hrun, hc5⟩ := run_bind_inv_explicit hrun
      obtain ⟨hs_ok, hc6⟩ := run_lift_inv hs
      have hslen : s.length ≤ p.length := by have := Counted.len_index_range_from hs_ok; omega
      obtain ⟨u, c8, c9, hu, hrun, hc7⟩ := run_bind_inv_explicit hrun
      have ⟨hres, hc9⟩ := run_pure_value_ok hrun
      subst hres
      have hc8_all := (flows.upper.work s).run_le hu
      refine ⟨by omega, fun pr at2 heq => ?_⟩
      subst heq
      have hc8_h := flows.upper.work_here s hu
      exact ⟨by omega, s, hs_ok, (flows.upper.erase s (.Here pr at2)).2 ⟨c8, hu⟩⟩

private theorem ports_of_no_some_of_non_here {p : Slice Std.U8} {u : flows.Upper}
    (h : ∀ pr at_, u ≠ .Here pr at_) {ports : flows.Ports} :
    fictionet_router.flows.ports_of p u ≠ ok (.Ok (some ports)) := by
  intro heq
  cases u with
  | Here pr at_ => exact absurd rfl (h pr at_)
  | Hidden =>
    unfold fictionet_router.flows.ports_of at heq
    cases ok.injEq.mp heq
  | Elsewhere pr =>
    unfold fictionet_router.flows.ports_of at heq
    simp only [Std.lift, bind_ok] at heq
    have hsat : (core.num.Usize.saturating_sub (Slice.len p) (Slice.len p)).val = 0 := by
      have hb := (Slice.len p).hBounds
      have h1 : (core.num.Usize.saturating_sub (Slice.len p) (Slice.len p)).val =
          (max 0 ((Slice.len p).val - (Slice.len p).val)) % 2 ^ UScalarTy.Usize.numBits := by
        simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
          BitVec.toNat_ofNat]
      rw [h1, Nat.sub_self]; simp
    split at heq
    · have hlt4 : core.num.Usize.saturating_sub (Slice.len p) (Slice.len p) < 4#usize := by scalar_tac
      simp only [hlt4, ↓reduceIte] at heq
      cases ok.injEq.mp heq
    · obtain ⟨b, _, heq⟩ := bind_ok_inv heq
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at heq
        cases ok.injEq.mp heq
      | true =>
        have hlt8 : core.num.Usize.saturating_sub (Slice.len p) (Slice.len p) < 8#usize := by scalar_tac
        simp only [↓reduceIte, hlt8] at heq
        cases ok.injEq.mp heq

theorem flows.direct.work_of_non_here (p : Slice Std.U8) (upper : flows.Upper)
    (h : ∀ pr at_, upper ≠ .Here pr at_) :
    Bounded (flows.direct p upper) 25 := by
  apply bounded_of_run
  intro res c hrun
  unfold flows.direct at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨r, c2, c3, hr, hrun, hc1⟩ := run_bind_inv_explicit hrun
  have hc2 := (flows.ports_of.bounded p upper).run_le hr
  have hpc : flows.ports_of.cost ≤ 20 := by decide
  obtain ⟨cf, c4, c5, hcf, hrun, hc3⟩ := run_bind_inv_explicit hrun
  obtain ⟨hcf_ok, hc4⟩ := run_lift_inv hcf
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf_ok
    subst hcf_ok
    dsimp only at hrun
    obtain ⟨_, hc5⟩ := run_lift_inv hrun
    omega
  | Ok opt =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf_ok
    subst hcf_ok
    dsimp only at hrun
    cases opt with
    | none =>
      have hc5 := (run_pure_value_ok hrun).2
      omega
    | some ports =>
      exact absurd ((flows.ports_of.erase p upper _).2 ⟨c2, hr⟩) (ports_of_no_some_of_non_here h)

theorem flows.read.work_split (p : Slice Std.U8)
    {r : core.result.Result (Option flows.Flow) rules.Refusal} {c : Nat}
    (hrun : (flows.read p).run = ok (r, c)) :
    c ≤ 12 * p.length + 410 ∧
    ((∃ at_ pr at2, fictionet_router.flows.speaker p = ok (at_, .Here pr at2)) →
      c ≤ 3 * p.length + 380) := by
  unfold flows.read at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨⟨at_, upper⟩, c2, c3, hspk, hrun, hc1⟩ := run_bind_inv_explicit hrun
  dsimp only at hrun
  have ⟨hspk_all, hspk_here⟩ := flows.speaker.work_split p hspk
  obtain ⟨s, c4, c5, hs, hrun, hc3⟩ := run_bind_inv_explicit hrun
  obtain ⟨hs_ok, hc4⟩ := run_lift_inv hs
  have hslen : s.length ≤ p.length := by have := Counted.len_index_range_from hs_ok; omega
  obtain ⟨rd, c6, c7, hrd, hrun, hc5⟩ := run_bind_inv_explicit hrun
  obtain ⟨cf, c8, c9, hcf, hrun, hc7⟩ := run_bind_inv_explicit hrun
  obtain ⟨_, hc8⟩ := run_lift_inv hcf
  have hc9 : c9 ≤ 10 := by
    cases cf with
    | Break _ =>
      obtain ⟨_, hc9a⟩ := run_lift_inv hrun
      omega
    | Continue val =>
      cases val with
      | none => have := (run_pure_value_ok hrun).2; omega
      | some fl =>
        obtain ⟨f, ca, cb, has, hrun, hca⟩ := run_bind_inv_explicit hrun
        have ha := (flows.as_said.bounded at_ fl).run_le has
        have hcb := (run_pure_value_ok hrun).2
        have hac : flows.as_said.cost ≤ 10 := by decide
        omega
  cases upper with
  | Here pr at2 =>
    have ⟨hc2_h, s', hs'_ok, hup_s'⟩ := hspk_here pr at2 rfl
    have hs_eq : s = s' := by rw [hs_ok] at hs'_ok; exact ok.injEq.mp hs'_ok
    subst hs_eq
    have hc6 := (flows.direct.work_of_here s (.Here pr at2) hup_s').run_le hrd
    exact ⟨by omega, fun _ => by omega⟩
  | Elsewhere _ =>
    have hc6 := (flows.direct.work_of_non_here s _ (fun _ _ h => by cases h)).run_le hrd
    refine ⟨by omega, fun ⟨_, _, _, heq⟩ => ?_⟩
    have hdown := (flows.speaker.erase p (at_, .Elsewhere _)).2 ⟨c2, hspk⟩
    rw [heq] at hdown; cases ok.injEq.mp hdown
  | Hidden =>
    have hc6 := (flows.direct.work_of_non_here s _ (fun _ _ h => by cases h)).run_le hrd
    refine ⟨by omega, fun ⟨_, _, _, heq⟩ => ?_⟩
    have hdown := (flows.speaker.erase p (at_, .Hidden)).2 ⟨c2, hspk⟩
    rw [heq] at hdown; cases ok.injEq.mp hdown

theorem flows.addresses_with.work_of_here (p : Slice Std.U8) (changed : Option flows.Flow)
    (h : ∃ at_ pr at2, fictionet_router.flows.speaker p = ok (at_, .Here pr at2)) :
    Bounded (flows.addresses_with p changed) (3 * p.length + 470) := by
  have hread : Bounded (flows.read p) (3 * p.length + 380) :=
    bounded_of_run fun _ _ hrun => (flows.read.work_split p hrun).2 h
  unfold flows.addresses_with
  bound_done

theorem flows.may_say.work_split (p : Slice Std.U8) (flow : flows.Flow)
    {r : core.result.Result Unit rules.Refusal} {c : Nat}
    (hrun : (flows.may_say p flow).run = ok (r, c)) :
    c ≤ 12 * p.length + 450 ∧
    (r = .Ok () →
      c ≤ 3 * p.length + 420 ∧
      ∃ at_ pr at2, fictionet_router.flows.speaker p = ok (at_, .Here pr at2)) := by
  unfold flows.may_say at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨⟨at_, upper⟩, c2, c3, hspk, hrun, hc1⟩ := run_bind_inv_explicit hrun
  dsimp only at hrun
  have ⟨hspk_all, hspk_here⟩ := flows.speaker.work_split p hspk
  obtain ⟨said, c4, c5, hs, hrun, hc3⟩ := run_bind_inv_explicit hrun
  obtain ⟨hs_ok, hc4⟩ := run_lift_inv hs
  have hslen : said.length ≤ p.length := by have := Counted.len_index_range_from hs_ok; omega
  obtain ⟨rp, c6, c7, hrp, hrun, hc5⟩ := run_bind_inv_explicit hrun
  have hc6 := (flows.ports_of.bounded said upper).run_le hrp
  have hpc : flows.ports_of.cost ≤ 20 := by decide
  obtain ⟨cf, c8, c9, hcf, hrun, hc7⟩ := run_bind_inv_explicit hrun
  obtain ⟨hcf_ok, hc8⟩ := run_lift_inv hcf
  cases rp with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf_ok
    subst hcf_ok
    dsimp only at hrun
    obtain ⟨hfr_ok, hc9⟩ := run_lift_inv hrun
    refine ⟨by omega, fun hok => ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hfr_ok
    rw [hok] at hfr_ok; cases hfr_ok
  | Ok opt_p =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf_ok
    subst hcf_ok
    dsimp only at hrun
    obtain ⟨rd, c10, c11, hrd, hrun, hc9⟩ := run_bind_inv_explicit hrun
    obtain ⟨cf1, c12, c13, hcf1, hrun, hc11⟩ := run_bind_inv_explicit hrun
    obtain ⟨hcf1_ok, hc12⟩ := run_lift_inv hcf1
    have htail : c13 ≤ 45 := by
      cases cf1 with
      | Break _ =>
        obtain ⟨_, hc13⟩ := run_lift_inv hrun; omega
      | Continue val1 =>
        cases opt_p with
        | none => have := (run_pure_value_ok hrun).2; omega
        | some ports =>
          cases val1 with
          | none => have := (run_pure_value_ok hrun).2; omega
          | some old =>
            have hrest : Bounded (counted_do
                let new ← flows.as_said at_ flow
                let (new1, has_wrong_side) ←
                  match ports with
                  | flows.Ports.Both _ => _root_.Counted.C.pure (new, false)
                  | flows.Ports.Source _ => _root_.Counted.C.pure (new, new.destination.port != 0#u16)
                  | flows.Ports.Destination _ => _root_.Counted.C.pure (new, new.source.port != 0#u16)
                let i ← fictionet_net.Counted.U8.Insts.CoreConvertFromIpProtocol.from old.protocol
                let i1 ← fictionet_net.Counted.U8.Insts.CoreConvertFromIpProtocol.from new1.protocol
                let b ← kinds.same_family new1.source.address old.source.address
                let b1 ← kinds.same_family new1.destination.address old.source.address
                if ((has_wrong_side || (i != i1)) || (¬ b)) || (¬ b1)
                then _root_.Counted.C.pure (core.result.Result.Err rules.Refusal.Drop)
                else _root_.Counted.C.pure (core.result.Result.Ok ())) 45 := by
              bound_done_split
            exact hrest.run_le hrun
    cases upper with
    | Here pr at2 =>
      have ⟨hc2_h, s', hs'_ok, hup_s'⟩ := hspk_here pr at2 rfl
      have hs_eq : said = s' := by rw [hs_ok] at hs'_ok; exact ok.injEq.mp hs'_ok
      subst hs_eq
      have hc10 := (flows.direct.work_of_here said (.Here pr at2) hup_s').run_le hrd
      exact ⟨by omega, fun _ => ⟨by omega, at_, pr, at2,
        (flows.speaker.erase p (at_, .Here pr at2)).2 ⟨c2, hspk⟩⟩⟩
    | Elsewhere _ =>
      have hc10 := (flows.direct.work_of_non_here said _ (fun _ _ h => by cases h)).run_le hrd
      refine ⟨by omega, fun hok => ?_⟩
      cases opt_p with
      | some ports =>
        exact absurd ((flows.ports_of.erase said _ _).2 ⟨c6, hrp⟩)
          (ports_of_no_some_of_non_here (fun _ _ h => by cases h))
      | none =>
        cases rd with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1_ok; subst hcf1_ok; dsimp only at hrun
          obtain ⟨hfr_ok, _⟩ := run_lift_inv hrun
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hfr_ok
          rw [hok] at hfr_ok; cases hfr_ok
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1_ok; subst hcf1_ok; dsimp only at hrun
          have ⟨heq, _⟩ := run_pure_value_ok hrun; rw [hok] at heq; cases heq
    | Hidden =>
      have hc10 := (flows.direct.work_of_non_here said _ (fun _ _ h => by cases h)).run_le hrd
      refine ⟨by omega, fun hok => ?_⟩
      cases opt_p with
      | some ports =>
        exact absurd ((flows.ports_of.erase said _ _).2 ⟨c6, hrp⟩)
          (ports_of_no_some_of_non_here (fun _ _ h => by cases h))
      | none =>
        cases rd with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1_ok; subst hcf1_ok; dsimp only at hrun
          obtain ⟨hfr_ok, _⟩ := run_lift_inv hrun
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hfr_ok
          rw [hok] at hfr_ok; cases hfr_ok
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1_ok; subst hcf1_ok; dsimp only at hrun
          have ⟨heq, _⟩ := run_pure_value_ok hrun; rw [hok] at heq; cases heq

theorem flows.write_addresses.work (p : Slice Std.U8)
    (source destination : fictionet_core.addresses.Address) :
    Bounded (flows.write_addresses p source destination) 420 := by
  unfold flows.write_addresses
  bound_done_split

theorem flows.write_direct.work (p : Slice Std.U8) (upper : flows.Upper) (flow : flows.Flow) :
    Bounded (flows.write_direct p upper flow) 600 := by
  unfold flows.write_direct
  bound_done_split

private theorem flows_put_len {p p' : Slice U8} {a : Usize} {v : U16}
    (h : fictionet_router.flows.put p a v = ok p') : p'.length = p.length := by
  unfold fictionet_router.flows.put at h; simp only [Std.lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨p1, hp1, h⟩ := bind_ok_inv h; obtain ⟨_, _, hp2⟩ := bind_ok_inv h
  exact (slice_update_len hp2).trans (slice_update_len hp1)

private theorem flows_amend_len {p p' : Slice U8} {a : Usize} {old new : U16}
    (h : fictionet_router.flows.amend p a old new = ok p') : p'.length = p.length := by
  unfold fictionet_router.flows.amend at h; simp only [Std.lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, hp⟩ := bind_ok_inv h; exact flows_put_len hp

private theorem flows_write_port_len {p p' : Slice U8} {a : Usize} {port : U16}
    {sm : Bool} {cs : Usize}
    (h : fictionet_router.flows.write_port p a port sm cs = ok p') : p'.length = p.length := by
  unfold fictionet_router.flows.write_port at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
  have h1 := flows_put_len hp1
  split at h
  · exact (flows_amend_len h).trans h1
  · simp only [ok.injEq] at h; subst h; exact h1

private theorem flows_write_addresses_len {p : Slice U8}
    {src dst : fictionet_core.addresses.Address} {res : (U16 × U16) × Slice U8}
    (h : fictionet_router.flows.write_addresses p src dst = ok res) : res.2.length = p.length := by
  cases src with
  | V4 s4 =>
    cases dst with
    | V6 _ =>
      unfold fictionet_router.flows.write_addresses at h
      simp only [ok.injEq] at h; rw [← h]
    | V4 d4 =>
      have h20 : 20 ≤ p.length := by
        unfold fictionet_router.flows.write_addresses at h
        obtain ⟨_, hs, _⟩ := bind_ok_inv h
        exact (Counted.len_index_range hs).2
      have hspec := RouterProofs.Flows.write_addresses_spec p (.V4 s4) (.V4 d4)
        (fun _ _ => h20) (fun ⟨_, hc⟩ _ => by cases hc)
      rw [h, WP.spec_ok] at hspec; exact hspec
  | V6 s6 =>
    cases dst with
    | V4 _ =>
      unfold fictionet_router.flows.write_addresses at h
      simp only [ok.injEq] at h; rw [← h]
    | V6 d6 =>
      have h40 : 40 ≤ p.length := by
        unfold fictionet_router.flows.write_addresses at h
        obtain ⟨_, hs, _⟩ := bind_ok_inv h
        exact (Counted.len_index_range hs).2
      have hspec := RouterProofs.Flows.write_addresses_spec p (.V6 s6) (.V6 d6)
        (fun ⟨_, hc⟩ _ => by cases hc) (fun _ _ => h40)
      rw [h, WP.spec_ok] at hspec; exact hspec

private theorem flows_write_direct_len {p : Slice U8} {upper : flows.Upper} {flow : flows.Flow}
    {res : core.result.Result Unit rules.Refusal × Slice U8}
    (h : fictionet_router.flows.write_direct p upper flow = ok res) : res.2.length = p.length := by
  unfold fictionet_router.flows.write_direct at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cf, _, h⟩ := bind_ok_inv h
  cases cf with
  | Break _ =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [ok.injEq] at h; rw [← h]
  | Continue val =>
    cases upper with
    | Elsewhere _ => simp only [ok.injEq] at h; rw [← h]
    | Hidden => simp only [ok.injEq] at h; rw [← h]
    | Here _ _ =>
      cases val with
      | none => simp only [ok.injEq] at h; rw [← h]
      | some ports =>
        obtain ⟨⟨⟨_, _⟩, p1⟩, hp1, h⟩ := bind_ok_inv h
        have h1 : p1.length = p.length := flows_write_addresses_len hp1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨p2, hp2, h⟩ := bind_ok_inv h
        have h2 : p2.length = p.length := by
          split at hp2
          · exact (flows_amend_len hp2).trans h1
          · simp only [ok.injEq] at hp2; subst hp2; exact h1
        obtain ⟨p3, hp3, h⟩ := bind_ok_inv h
        have h3 : p3.length = p.length := by
          cases ports with
          | Both _ =>
            obtain ⟨p4, hp4, hp3⟩ := bind_ok_inv hp3
            obtain ⟨_, _, hp5⟩ := bind_ok_inv hp3
            exact (flows_write_port_len hp5).trans ((flows_write_port_len hp4).trans h2)
          | Source _ => exact (flows_write_port_len hp3).trans h2
          | Destination _ => exact (flows_write_port_len hp3).trans h2
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨p4, hp4, h⟩ := bind_ok_inv h
            simp only [ok.injEq] at h; rw [← h]
            exact (flows_put_len hp4).trans h3
          · simp only [ok.injEq] at h; rw [← h]; exact h3
        · simp only [ok.injEq] at h; rw [← h]; exact h3

theorem flows.write.work (p : Slice Std.U8) (flow : flows.Flow) :
    Bounded (flows.write p flow) (12 * p.length + 2500) := by
  apply bounded_of_run
  intro res c hrun
  unfold flows.write at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨rm, c2, c3, hms, hrun, hc1⟩ := run_bind_inv_explicit hrun
  have ⟨hms_all, hms_ok⟩ := flows.may_say.work_split p flow hms
  obtain ⟨cf, c4, c5, hcf, hrun, hc3⟩ := run_bind_inv_explicit hrun
  obtain ⟨hcf_ok, hc4⟩ := run_lift_inv hcf
  cases rm with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf_ok
    subst hcf_ok
    dsimp only at hrun
    obtain ⟨_, c6, c7, hfr, hrun, hc5⟩ := run_bind_inv_explicit hrun
    obtain ⟨_, hc6⟩ := run_lift_inv hfr
    have hc7 := (run_pure_value_ok hrun).2
    omega
  | Ok u =>
    cases u
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf_ok
    subst hcf_ok
    dsimp only at hrun
    have ⟨hc2_ok, hspk_here⟩ := hms_ok rfl
    have hspk_bound : Bounded (flows.speaker p) (2 * p.length + 160) := by
      apply bounded_of_run
      intro sp c' hsrun
      obtain ⟨at_, pr, at2, heq⟩ := hspk_here
      have hdown := (flows.speaker.erase p sp).2 ⟨c', hsrun⟩
      rw [heq] at hdown
      have hsp_eq := ok.injEq.mp hdown
      subst hsp_eq
      exact ((flows.speaker.work_split p hsrun).2 pr at2 rfl).1
    have haw_bound := flows.addresses_with.work_of_here p (some flow) hspk_here
    have hwd_len : ∀ (q : Slice Std.U8) (u : flows.Upper) (fl : flows.Flow)
        (r : core.result.Result Unit rules.Refusal) (q1 : Slice Std.U8) (c : Nat),
        (flows.write_direct q u fl).run = ok ((r, q1), c) → q1.length = q.length :=
      fun q u fl r q1 c hrun => flows_write_direct_len ((flows.write_direct.erase q u fl (r, q1)).2 ⟨c, hrun⟩)
    have hrest : Bounded (counted_do
        let («at», upper) ← flows.speaker p
        let new ← flows.as_said «at» flow
        if «at» = 0#usize
        then flows.write_direct p upper new
        else
          let (source, destination) ← flows.addresses_with p (some flow)
          let (quoted, index_mut_back) ←
            _root_.Counted.lift (core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) p
              { start := «at» })
          let before ← flows.sum quoted
          let (r1, quoted1) ← flows.write_direct quoted upper new
          let cf1 ← _root_.Counted.lift (core.result.Result.Insts.CoreOpsTry.branch r1)
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let after ← flows.sum quoted1
            let checksum ← _root_.Counted.lift («at» - 6#usize)
            let p1 := index_mut_back quoted1
            let p2 ← flows.amend p1 checksum before after
            let ((before1, after1), p3) ←
              flows.write_addresses p2 source destination
            let i ← _root_.Counted.lift (Slice.index_usize p3 0#usize)
            let i1 ← _root_.Counted.lift (i >>> 4#i32)
            if i1 = 6#u8
            then
              let p4 ← flows.amend p3 checksum before1 after1
              _root_.Counted.C.pure (core.result.Result.Ok (), p4)
            else _root_.Counted.C.pure (core.result.Result.Ok (), p3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              _root_.Counted.lift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame rules.Refusal) residual)
            let p1 := index_mut_back quoted1
            _root_.Counted.C.pure (r2, p1)) (6 * p.length + 2050) := by
      bound_done_split
    have hc5 := hrest.run_le hrun
    omega

theorem flows.protocol.work (p : Slice Std.U8) :
    Bounded (flows.protocol p) (11 * p.length + 240) := by
  unfold flows.protocol
  bound_done

theorem flows.direct.work (p : Slice Std.U8) (upper : flows.Upper) :
    Bounded (flows.direct p upper) (11 * p.length + 350) := by
  unfold flows.direct
  bound_done_split

theorem flows.speaker.work (p : Slice Std.U8) :
    Bounded (flows.speaker p) (12 * p.length + 350) :=
  bounded_of_run fun _ _ hrun => (flows.speaker.work_split p hrun).1

theorem flows.read.work (p : Slice Std.U8) :
    Bounded (flows.read p) (12 * p.length + 410) :=
  bounded_of_run fun _ _ hrun => (flows.read.work_split p hrun).1

theorem flows.addresses_with.work (p : Slice Std.U8) (changed : Option flows.Flow) :
    Bounded (flows.addresses_with p changed) (12 * p.length + 500) := by
  unfold flows.addresses_with
  bound_done

theorem flows.may_say.work (p : Slice Std.U8) (flow : flows.Flow) :
    Bounded (flows.may_say p flow) (12 * p.length + 450) :=
  bounded_of_run fun _ _ hrun => (flows.may_say.work_split p flow hrun).1

end fictionet_router.Counted

namespace RouterProofs.Flows

open fictionet_router.Counted

theorem protocol_answers (hlen : HeaderLenSpec) (p : Slice U8) :
    ∃ r c, (flows.protocol p).run = ok (r, c) ∧ c ≤ 11 * p.length + 240 := by
  obtain ⟨r, hr⟩ := protocol_ok hlen p
  obtain ⟨c, hrun⟩ := (flows.protocol.erase p r).1 hr
  exact ⟨r, c, hrun, (flows.protocol.work p).run_le hrun⟩

theorem read_answers (hlen : HeaderLenSpec) (p : Slice U8) :
    ∃ r c, (flows.read p).run = ok (r, c) ∧ c ≤ 12 * p.length + 410 := by
  obtain ⟨r, hr⟩ := read_ok hlen p
  obtain ⟨c, hrun⟩ := (flows.read.erase p r).1 hr
  exact ⟨r, c, hrun, (flows.read.work p).run_le hrun⟩

theorem addresses_with_answers (hlen : HeaderLenSpec)
    (hsame : ∀ a b, ∃ r, fictionet_router.kinds.same a b = ok r)
    (p : Slice U8) (changed : Option fictionet_router.flows.Flow) :
    ∃ r c, (flows.addresses_with p changed).run = ok (r, c) ∧
      c ≤ 12 * p.length + 500 := by
  obtain ⟨r, hr⟩ := addresses_with_ok hlen hsame p changed
  obtain ⟨c, hrun⟩ := (flows.addresses_with.erase p changed r).1 hr
  exact ⟨r, c, hrun, (flows.addresses_with.work p changed).run_le hrun⟩

theorem may_say_answers (hlen : HeaderLenSpec) (hsf : SameFamilySpec)
    (p : Slice U8) (flow : fictionet_router.flows.Flow) :
    ∃ r c, (flows.may_say p flow).run = ok (r, c) ∧
      c ≤ 12 * p.length + 450 := by
  obtain ⟨r, hr, _⟩ := may_say_ok hlen hsf p flow
  obtain ⟨c, hrun⟩ := (flows.may_say.erase p flow r).1 hr
  exact ⟨r, c, hrun, (flows.may_say.work p flow).run_le hrun⟩

theorem write_answers (hlen : HeaderLenSpec) (hsf : SameFamilySpec)
    (hsame : ∀ a b, ∃ r, fictionet_router.kinds.same a b = ok r)
    (p : Slice U8) (flow : fictionet_router.flows.Flow) (hmax : p.length + 18 ≤ Usize.max) :
    ∃ res c, (flows.write p flow).run = ok (res, c) ∧
      res.2.length = p.length ∧
      c ≤ 12 * p.length + 2500 := by
  obtain ⟨res, hres, hlen_eq⟩ := write_ok hlen hsf hsame p flow hmax
  obtain ⟨c, hrun⟩ := (flows.write.erase p flow res).1 hres
  exact ⟨res, c, hrun, hlen_eq, (flows.write.work p flow).run_le hrun⟩

end RouterProofs.Flows
