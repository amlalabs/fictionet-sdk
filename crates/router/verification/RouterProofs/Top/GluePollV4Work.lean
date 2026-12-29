import RouterProofs.Top.GluePollWork

/-! # Tight IPv4 `flows.write` and `options.record` step bounds

Proves:
- `flows_write_v4_work`: IPv4 packets never enter IPv6 option decoding, so
  `flows.write` runs in `8 * p.length + 2500` steps.
- `options_record_tight_work`: on well-formed IPv4 headers (`≤ 60` bytes),
  `options.record` calls `interface.owns` at most 3 times (only Timestamp
  options of length `≥ 12` can reach the prespecified-address branch). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem glue_slice_update_len {p p' : Slice U8} {i : Usize} {v : U8}
    (h : Slice.update p i v = ok p') : p'.length = p.length := by
  unfold Slice.update at h
  split at h
  · simp at h
  · simp only [ok.injEq] at h; subst h; simp [Slice.length]

private theorem glue_flows_put_len {p p' : Slice U8} {k : Usize} {v : U16}
    (h : flows.put p k v = ok p') : p'.length = p.length := by
  unfold flows.put at h; simp only [Std.lift, Std.bind_ok] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨p1, hp1, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, hp2⟩ := Library.bind_ok_inv h
  exact (glue_slice_update_len hp2).trans (glue_slice_update_len hp1)

private theorem glue_flows_amend_len {p p' : Slice U8} {k : Usize} {o n : U16}
    (h : flows.amend p k o n = ok p') : p'.length = p.length := by
  unfold flows.amend at h; simp only [Std.lift, Std.bind_ok] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, hp⟩ := Library.bind_ok_inv h
  exact glue_flows_put_len hp

private theorem glue_flows_write_port_len {p p' : Slice U8} {a cs : Usize} {pt : U16} {s : Bool}
    (h : flows.write_port p a pt s cs = ok p') : p'.length = p.length := by
  unfold flows.write_port at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨p1, hp1, h⟩ := Library.bind_ok_inv h
  have h1 := glue_flows_put_len hp1
  cases s with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact h1
  | true => simp only [↓reduceIte] at h; exact (glue_flows_amend_len h).trans h1

private theorem glue_flows_write_addresses_len {p : Slice U8} {a b : fictionet_core.addresses.Address}
    {res : (U16 × U16) × Slice U8} (h : flows.write_addresses p a b = ok res) : res.2.length = p.length := by
  unfold flows.write_addresses at h
  cases a <;> cases b
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, hm1, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨s3, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, hm2, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨s6, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨p3, hp3, h⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj h
    exact (glue_flows_amend_len hp3).trans (((_root_.Counted.len_index_mut_range hm2).2.2 s6).trans ((_root_.Counted.len_index_mut_range hm1).2.2 s3))
  · obtain rfl := Library.ok_inj h; rfl
  · obtain rfl := Library.ok_inj h; rfl
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, hm1, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨s3, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, hm2, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨s6, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h
    exact ((_root_.Counted.len_index_mut_range hm2).2.2 s6).trans ((_root_.Counted.len_index_mut_range hm1).2.2 s3)

private theorem glue_flows_write_direct_len {p p' : Slice U8} {u : flows.Upper} {fl : flows.Flow}
    {r : core.result.Result Unit rules.Refusal}
    (h : flows.write_direct p u fl = ok (r, p')) : p'.length = p.length := by
  unfold flows.write_direct at h
  obtain ⟨rp, _, h⟩ := Library.bind_ok_inv h
  cases rp with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    rw [h.2]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
    cases u with
    | Hidden | Elsewhere _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h); rfl
    | Here _ _ =>
      cases opt with
      | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h); rfl
      | some ports =>
        obtain ⟨⟨⟨_, _⟩, p1⟩, hwa, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
        have h1 : p1.length = p.length := glue_flows_write_addresses_len hwa
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨p2, hp2, h⟩ := Library.bind_ok_inv h
        have h2 : p2.length = p.length := by
          split at hp2
          · exact (glue_flows_amend_len hp2).trans h1
          · obtain rfl := Library.ok_inj hp2; exact h1
        obtain ⟨p3, hp3, h⟩ := Library.bind_ok_inv h
        have h3 : p3.length = p.length := by
          cases ports with
          | Both _ =>
            obtain ⟨p4, hp4, hp3'⟩ := Library.bind_ok_inv hp3
            obtain ⟨_, _, hp3''⟩ := Library.bind_ok_inv hp3'
            exact (glue_flows_write_port_len hp3'').trans ((glue_flows_write_port_len hp4).trans h2)
          | Source _ | Destination _ => exact (glue_flows_write_port_len hp3).trans h2
        split at h
        · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          split at h
          · obtain ⟨p4, hp4, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h); exact (glue_flows_put_len hp4).trans h3
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h); exact h3
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h); exact h3

private theorem flows_direct_of_speaker_v4 (p s : Slice U8) (at_ : Usize) (upper : flows.Upper)
    (hv4 : p.length = 0 ∨ p.val[0]!.val / 16 = 4)
    (c1 : Nat) (h1 : (Counted.flows.speaker p).run = ok ((at_, upper), c1))
    (hs : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p
      { start := at_ } = ok s) :
    Bounded (Counted.flows.direct s upper) 160 := by
  cases upper with
  | Hidden => exact (Counted.flows.direct.work_of_non_here s .Hidden (fun _ _ h => by cases h)).mono (by omega)
  | Elsewhere pr => exact (Counted.flows.direct.work_of_non_here s (.Elsewhere pr) (fun _ _ h => by cases h)).mono (by omega)
  | Here pr at2 =>
    have hs4 : s.length = 0 ∨ s.val[0]!.val / 16 = 4 := by
      by_cases h0 : s.length = 0
      · exact Or.inl h0
      · right
        have hlt : at_.val < p.length := by
          have hlen := _root_.Counted.len_index_range_from hs; dsimp only at hlen; omega
        have hpos : 0 < p.length := by omega
        have hp0 : p.val[0]!.val / 16 = 4 := hv4.resolve_left (by omega)
        have hslv : s.val = p.val.drop at_.val := by
          simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hs
          split at hs
          · obtain rfl := Library.ok_inj hs; simp
          · simp at hs
        by_cases ha0 : at_.val = 0
        · rw [hslv, ha0, List.drop_zero]; exact hp0
        · have hspNat := (Counted.flows.speaker.erase p (at_, .Here pr at2)).mpr ⟨c1, h1⟩
          unfold flows.speaker at hspNat
          obtain ⟨u0, _, hsp1⟩ := Library.bind_ok_inv hspNat
          obtain ⟨o, _, hsp2⟩ := Library.bind_ok_inv hsp1
          cases o with
          | none =>
            obtain ⟨heq, _⟩ := Prod.mk.inj (Library.ok_inj hsp2)
            exact absurd (congrArg UScalar.val heq.symm) ha0
          | some at1 =>
            dsimp only at hsp2
            have hlt1 : at1 < Slice.len p := by
              by_contra hge
              rw [ite_eq_right hge] at hsp2
              obtain ⟨_, _, hsp3⟩ := Library.bind_ok_inv hsp2
              obtain ⟨_, _, hsp4⟩ := Library.bind_ok_inv hsp3
              obtain ⟨heq, _⟩ := Prod.mk.inj (Library.ok_inj hsp4)
              subst heq; scalar_tac
            rw [ite_eq_left hlt1] at hsp2
            obtain ⟨b1, hb1, hsp3⟩ := Library.bind_ok_inv hsp2
            obtain ⟨v1, hv1, hsp4⟩ := Library.bind_ok_inv hsp3
            obtain ⟨b2, hb2, hsp5⟩ := Library.bind_ok_inv hsp4
            obtain ⟨v2, hv2, hsp6⟩ := Library.bind_ok_inv hsp5
            by_cases hne : v1 != v2
            · rw [ite_eq_left hne] at hsp6
              obtain ⟨_, hhid⟩ := Prod.mk.inj (Library.ok_inj hsp6)
              cases hhid
            · rw [ite_eq_right hne] at hsp6
              obtain ⟨_, _, hsp7⟩ := Library.bind_ok_inv hsp6
              obtain ⟨_, _, hsp8⟩ := Library.bind_ok_inv hsp7
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hsp8.symm)
              have h1' : b1 = p.val[at_.val]! := by
                obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec p at_ hlt)
                obtain rfl := Library.ok_inj (hb1.symm.trans hx); rw [hxe, getElem!_pos p.val at_.val hlt]
              have h2' : b2 = p.val[0]! := by
                obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec p 0#usize hpos)
                obtain rfl := Library.ok_inj (hb2.symm.trans hx)
                rw [hxe, ← getElem!_pos p.val (0#usize).val hpos, show (0#usize : Usize).val = 0 from rfl]
              have hv1v : v1.val = p.val[at_.val]!.val / 16 := by
                obtain ⟨y, hy, hyv, _⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec (x := b1) (y := 4#i32) (by decide) (by decide))
                obtain rfl := Library.ok_inj (hv1.symm.trans hy); rw [hyv, h1', Nat.shiftRight_eq_div_pow]; rfl
              have hv2v : v2.val = p.val[0]!.val / 16 := by
                obtain ⟨y, hy, hyv, _⟩ := Library.ok_of_spec (U8.ShiftRight_IScalar_spec (x := b2) (y := 4#i32) (by decide) (by decide))
                obtain rfl := Library.ok_inj (hv2.symm.trans hy); rw [hyv, h2', Nat.shiftRight_eq_div_pow]; rfl
              have hveq : v1 = v2 := by simp only [bne_iff_ne, ne_eq, not_not] at hne; exact hne
              have hs0' : s.val[0]! = p.val[at_.val]! := by
                simp only [hslv, List.getElem!_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
              rw [hs0', ← hv1v, hveq, hv2v]; exact hp0
    have hproto : Bounded (Counted.flows.protocol s) 80 := by
      unfold Counted.flows.protocol
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (flows_upper_v4_work s hs4) (fun u _ _ => ?_) (by omega)
      cases u with
      | Here _ _ | Elsewhere _ => exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
      | Hidden => exact Bounded.pure_le _ _
    have hcd : 1 + Counted.flows.ports_of.cost + 2 * Counted.flows.port_at.cost + 55 + 80 +
        2 * fictionet_core.Counted.addresses.Endpoint.new.cost ≤ 160 := by cost_norm; omega
    unfold Counted.flows.direct
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_sub (Counted.flows.ports_of.bounded s (.Here pr at2)) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_lift fun cf _ => ?_
    cases cf with
    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
    | Continue o =>
      cases o with
      | none => exact Bounded.pure_le _ _
      | some ports =>
        refine Bounded.bind_sub (K₁ := 2 * Counted.flows.port_at.cost) (by
            cases ports with
            | Both at_ =>
              refine Bounded.bind_sub (Counted.flows.port_at.bounded s at_) (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_lift fun i1 _ => ?_
              exact Bounded.bind_sub (Counted.flows.port_at.bounded s i1) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
            | Source at_ | Destination at_ =>
              exact Bounded.bind_sub (Counted.flows.port_at.bounded s at_) (fun _ _ _ => Bounded.pure_le _ _) (by omega))
          (fun prp _ _ => ?_) (by omega)
        rcases prp with ⟨srcp, dstp⟩
        refine Bounded.bind_sub (Counted.flows.addresses.work s) (fun pra _ _ => ?_) (by omega)
        rcases pra with ⟨fr, to_⟩
        refine Bounded.bind_sub hproto (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun cf1 _ => ?_
        cases cf1 with
        | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
        | Continue _ =>
          refine Bounded.bind_sub (fictionet_core.Counted.addresses.Endpoint.new.bounded fr srcp) (fun _ _ _ => ?_) (by omega)
          exact Bounded.bind_sub (fictionet_core.Counted.addresses.Endpoint.new.bounded to_ dstp)
            (fun _ _ _ => Bounded.pure_le _ _) (by omega)

private theorem flows_addresses_with_v4_work (p : Slice U8) (changed : Option flows.Flow)
    (hv4 : p.length = 0 ∨ p.val[0]!.val / 16 = 4) :
    Bounded (Counted.flows.addresses_with p changed) 500 := by
  have hasc : Counted.flows.as_said.cost ≤ 20 := by cost_norm; omega
  have hfc : Counted.flows.follow.cost ≤ 20 := by cost_norm; omega
  have hread : Bounded (Counted.flows.read p) 400 := by
    unfold Counted.flows.read
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_sub (flows_speaker_v4_work p hv4) (fun sp c1 h1 => ?_) (by omega)
    rcases sp with ⟨at_, upper⟩
    refine Bounded.bind_lift fun s hs => ?_
    refine Bounded.bind_sub (flows_direct_of_speaker_v4 p s at_ upper hv4 c1 h1 hs) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_lift fun cf _ => ?_
    cases cf with
    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
    | Continue o =>
      cases o with
      | none => exact Bounded.pure_le _ _
      | some fl =>
        exact Bounded.bind_sub (Counted.flows.as_said.bounded at_ fl)
          (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  unfold Counted.flows.addresses_with
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.flows.addresses.work p) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_sub hread (fun r _ _ => ?_) (by omega)
  cases changed with
  | none => exact Bounded.pure_le _ _
  | some new =>
    cases r with
    | Err _ => exact Bounded.pure_le _ _
    | Ok o =>
      cases o with
      | none => exact Bounded.pure_le _ _
      | some old =>
        refine Bounded.bind_sub (Counted.flows.follow.bounded _ _ _) (fun _ _ _ => ?_) (by omega)
        exact Bounded.bind_sub (Counted.flows.follow.bounded _ _ _) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

private theorem glue_span_at_none {s : Slice U8} {n : Usize} {o : Option (Slice U8)} {c : Nat}
    (h : (fictionet_codec.Counted.checksum.span_at s 0#usize n).run = ok (o, c))
    (hlt : s.length < n.val) : o = none := by
  have hnat := (fictionet_codec.Counted.checksum.span_at.erase s 0#usize n o).mpr ⟨c, h⟩
  unfold fictionet_codec.checksum.span_at at hnat; simp only [Std.lift, Std.bind_ok] at hnat
  cases hadd : Usize.checked_add 0#usize n with
  | none => rw [hadd] at hnat; exact (Library.ok_inj hnat).symm
  | some e =>
    rw [hadd] at hnat
    have hev : e.val = n.val := by
      have hc := Usize.checked_add_bv_spec 0#usize n; rw [hadd] at hc
      have hsum : e.val = (0#usize : Usize).val + n.val := by simpa using hc.2.1
      scalar_tac
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at hnat
    split at hnat
    · exfalso; scalar_tac
    · exact (Library.ok_inj hnat).symm

private theorem flows_sum_short39_work (s : Slice U8) (h39 : s.length < 40) :
    Bounded (Counted.flows.sum s) 80 := by
  have hc : 1 + 1 + 1 + 2 * fictionet_codec.Counted.checksum.span_at.cost +
      fictionet_codec.Counted.checksum.sum_rest.cost +
      fictionet_codec.Counted.checksum.complement.cost ≤ 80 := by cost_norm; omega
  have hlt128 : Slice.len s < fictionet_codec.checksum.SHORT_BYTES := by
    have : (fictionet_codec.checksum.SHORT_BYTES : Usize).val = 128 := by unfold fictionet_codec.checksum.SHORT_BYTES; rfl
    scalar_tac
  have hshort : Bounded (fictionet_codec.Counted.checksum.sum_short s)
      (1 + 2 * fictionet_codec.Counted.checksum.span_at.cost + fictionet_codec.Counted.checksum.sum_rest.cost) := by
    unfold fictionet_codec.Counted.checksum.sum_short
    refine Bounded.bind_tick_sub ?_ (by omega); dsimp only
    refine Bounded.bind_sub (fictionet_codec.Counted.checksum.span_at.bounded s 0#usize 64#usize) (fun o1 c1 h1 => ?_) (by omega)
    have ho1 := glue_span_at_none h1 (by scalar_tac); subst ho1
    refine Bounded.bind_sub (fictionet_codec.Counted.checksum.span_at.bounded s 0#usize 40#usize) (fun o2 c2 h2 => ?_) (by omega)
    have ho2 := glue_span_at_none h2 (by scalar_tac); subst ho2
    exact (fictionet_codec.Counted.checksum.sum_rest.bounded s 0#u64 0#usize).mono (by omega)
  unfold Counted.flows.sum
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (K₁ := 1 + (1 + 2 * fictionet_codec.Counted.checksum.span_at.cost +
      fictionet_codec.Counted.checksum.sum_rest.cost) + fictionet_codec.Counted.checksum.complement.cost)
    ?_ (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  unfold fictionet_codec.Counted.checksum.internet
  refine Bounded.bind_tick_sub ?_ (by omega); dsimp only; rw [ite_eq_left hlt128]
  refine Bounded.bind_sub hshort (fun _ _ _ => ?_) (by omega)
  exact (fictionet_codec.Counted.checksum.complement.bounded s _).mono (by omega)

private theorem glue_range_len_lt40 {p s : Slice U8} {lo hi : Usize}
    (hs : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
      { start := lo, «end» := hi } = ok s) (hhi : hi.val - lo.val < 40) : s.length < 40 := by
  have hlr := (_root_.Counted.len_index_range hs).1; dsimp only at hlr; omega

private theorem flows_write_addresses_tight (p : Slice U8)
    (src dst : fictionet_core.addresses.Address) :
    Bounded (Counted.flows.write_addresses p src dst) 220 := by
  have hc4 : 1 + 80 + 5 + 5 + 80 + Counted.flows.amend.cost ≤ 220 := by cost_norm; omega
  unfold Counted.flows.write_addresses
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases src with
  | V4 s4 =>
    cases dst with
    | V6 _ => exact Bounded.pure_le _ _
    | V4 d4 =>
      refine Bounded.bind_lift fun s hs => Bounded.bind_sub (flows_sum_short39_work s (glue_range_len_lt40 hs (by decide))) (fun old _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun pr1 _ => ?_; rcases pr1 with ⟨s1, _⟩; refine Bounded.bind_lift fun s2 hs2 => ?_
      have hs2l : s2.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length s4 hs2
      refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s1 s2).mono (K' := 5) (by omega)) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun pr2 _ => ?_; rcases pr2 with ⟨s4', bk2⟩; refine Bounded.bind_lift fun s5 hs5 => ?_
      have hs5l : s5.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length d4 hs5
      refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s4' s5).mono (K' := 5) (by omega)) (fun s6 _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun s7 hs7 => Bounded.bind_sub (flows_sum_short39_work s7 (glue_range_len_lt40 hs7 (by decide))) (fun new _ _ => ?_) (by omega)
      exact Bounded.bind_sub (Counted.flows.amend.bounded (bk2 s6) 10#usize old new) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  | V6 s6 =>
    cases dst with
    | V4 _ => exact Bounded.pure_le _ _
    | V6 d6 =>
      refine Bounded.bind_lift fun s hs => Bounded.bind_sub (flows_sum_short39_work s (glue_range_len_lt40 hs (by decide))) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun pr1 _ => ?_; rcases pr1 with ⟨s1, _⟩; refine Bounded.bind_lift fun s2 hs2 => ?_
      have hs2l : s2.length = 16 := fictionet_proto_ip.Counted.lifted_array_slice_length s6 hs2
      refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s1 s2).mono (K' := 17) (by omega)) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun pr2 _ => ?_; rcases pr2 with ⟨s4', _⟩; refine Bounded.bind_lift fun s5 hs5 => ?_
      have hs5l : s5.length = 16 := fictionet_proto_ip.Counted.lifted_array_slice_length d6 hs5
      refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s4' s5).mono (K' := 17) (by omega)) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun s7 hs7 => Bounded.bind_sub (flows_sum_short39_work s7 (glue_range_len_lt40 hs7 (by decide))) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

private theorem flows_write_direct_tight (p : Slice U8) (upper : flows.Upper) (flow : flows.Flow) :
    Bounded (Counted.flows.write_direct p upper flow) 300 := by
  have hc : 1 + Counted.flows.ports_of.cost +
      220 + 2 * Counted.flows.port_at.cost + Counted.flows.amend.cost +
      2 * Counted.flows.write_port.cost + Counted.flows.put.cost ≤ 300 := by cost_norm; omega
  unfold Counted.flows.write_direct
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.flows.ports_of.bounded p upper) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
  | Continue o =>
    cases upper with
    | Elsewhere _ | Hidden => exact Bounded.pure_le _ _
    | Here proto at_ =>
      cases o with
      | none => exact Bounded.pure_le _ _
      | some ports =>
        refine Bounded.bind_sub (flows_write_addresses_tight p flow.source.address flow.destination.address) (fun pr1 _ _ => ?_) (by omega)
        rcases pr1 with ⟨⟨old, new⟩, p1⟩
        refine Bounded.bind_sub (K₁ := 0) (by split <;> exact Bounded.liftT _) (fun checksum _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun _ _ => ?_
        refine Bounded.bind_sub (K₁ := Counted.flows.port_at.cost) (by
            bound_ite
            · exact Bounded.bind_sub (Counted.flows.port_at.bounded p1 checksum) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
            · exact Bounded.pure_le _ _) (fun is_summed _ _ => ?_) (by omega)
        refine Bounded.bind_sub (K₁ := Counted.flows.amend.cost) (by
            bound_ite
            · exact Counted.flows.amend.bounded p1 checksum old new
            · exact Bounded.pure_le _ _) (fun p2 _ _ => ?_) (by omega)
        refine Bounded.bind_sub (K₁ := 2 * Counted.flows.write_port.cost) (by
            cases ports with
            | Both at1 =>
              refine Bounded.bind_sub (Counted.flows.write_port.bounded p2 at1 _ is_summed checksum) (fun p4 _ _ => ?_) (by omega)
              refine Bounded.bind_lift fun i2 _ => ?_
              exact (Counted.flows.write_port.bounded p4 i2 _ is_summed checksum).mono (by omega)
            | Source at1 | Destination at1 =>
              exact (Counted.flows.write_port.bounded p2 at1 _ is_summed checksum).mono (by omega))
          (fun p3 _ _ => ?_) (by omega)
        bound_ite
        · refine Bounded.bind_sub (Counted.flows.port_at.bounded p3 checksum) (fun _ _ _ => ?_) (by omega)
          bound_ite
          · exact Bounded.bind_sub (Counted.flows.put.bounded p3 checksum 65535#u16) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
          · exact Bounded.pure_le _ _
        · exact Bounded.pure_le _ _

theorem flows_write_v4_work (p : Slice U8) (flow : flows.Flow)
    (hv4 : p.length = 0 ∨ p.val[0]!.val / 16 = 4) :
    Bounded (Counted.flows.write p flow) (p.length + 2100) := by
  have hmay : Bounded (Counted.flows.may_say p flow) 390 := by
    have hmc : 1 + 160 + Counted.flows.ports_of.cost + 160 + Counted.flows.as_said.cost +
        2 * fictionet_net.Counted.U8.Insts.CoreConvertFromIpProtocol.from.cost +
        2 * Counted.kinds.same_family.cost ≤ 390 := by cost_norm; omega
    unfold Counted.flows.may_say
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_sub (flows_speaker_v4_work p hv4) (fun sp c1 h1 => ?_) (by omega)
    rcases sp with ⟨at_, upper⟩
    refine Bounded.bind_lift fun s hs => ?_
    refine Bounded.bind_sub (Counted.flows.ports_of.bounded s upper) (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_lift fun cf _ => ?_
    cases cf with
    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
    | Continue o =>
      refine Bounded.bind_sub (flows_direct_of_speaker_v4 p s at_ upper hv4 c1 h1 hs) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun cf1 _ => ?_
      cases cf1 with
      | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
      | Continue o1 =>
        cases o with
        | none => exact Bounded.pure_le _ _
        | some ports =>
          cases o1 with
          | none => exact Bounded.pure_le _ _
          | some _ =>
            refine Bounded.bind_sub (Counted.flows.as_said.bounded at_ flow) (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (K₁ := 0) (by cases ports <;> exact Bounded.pure _)
              (fun prn _ _ => ?_) (by omega)
            rcases prn with ⟨_, _⟩
            refine Bounded.bind_sub (fictionet_net.Counted.U8.Insts.CoreConvertFromIpProtocol.from.bounded _) (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (fictionet_net.Counted.U8.Insts.CoreConvertFromIpProtocol.from.bounded _) (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (Counted.kinds.same_family.bounded _ _) (fun _ _ _ => ?_) (by omega)
            refine Bounded.bind_sub (Counted.kinds.same_family.bounded _ _) (fun _ _ _ => ?_) (by omega)
            bound_ite <;> exact Bounded.pure_le _ _
  have hwd_len : ∀ (q : Slice U8) (u : flows.Upper) (fl : flows.Flow)
      (r : core.result.Result Unit rules.Refusal) (q1 : Slice U8) (c : Nat),
      (Counted.flows.write_direct q u fl).run = ok ((r, q1), c) → q1.length = q.length :=
    fun q u fl r q1 c hrun =>
      glue_flows_write_direct_len ((Counted.flows.write_direct.erase q u fl (r, q1)).mpr ⟨c, hrun⟩)
  have hsum_w := Counted.flows.sum.work
  have hwd_w := flows_write_direct_tight
  have ham_c : Counted.flows.amend.cost ≤ 30 := by cost_norm; omega
  have hasc : Counted.flows.as_said.cost ≤ 20 := by cost_norm; omega
  have hwa_w := flows_write_addresses_tight
  unfold Counted.flows.write
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hmay (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
  | Continue _ =>
    refine Bounded.bind_sub (flows_speaker_v4_work p hv4) (fun pr _ _ => ?_) (by omega)
    rcases pr with ⟨at_, upper⟩
    refine Bounded.bind_sub (Counted.flows.as_said.bounded at_ flow) (fun new _ _ => ?_) (by omega)
    bound_ite
    · exact (hwd_w p upper new).mono (by omega)
    · refine Bounded.bind_sub (flows_addresses_with_v4_work p (some flow) hv4) (fun pr1 _ _ => ?_) (by omega)
      rcases pr1 with ⟨src, dst⟩
      refine Bounded.bind_lift fun pr2 hpr2 => ?_
      rcases pr2 with ⟨quoted, bk⟩
      have hql : quoted.length ≤ p.length := by
        have := (_root_.Counted.len_index_mut_range_from hpr2).1; omega
      refine Bounded.bind_sub ((hsum_w quoted).mono (K' := p.length / 2 + 155) (by omega)) (fun before _ _ => ?_) (by omega)
      refine Bounded.bind_sub (hwd_w quoted upper new) (fun pr3 cwd hwd => ?_) (by omega)
      rcases pr3 with ⟨r1, quoted1⟩
      have hq1l : quoted1.length ≤ p.length := by
        rw [hwd_len quoted upper new r1 quoted1 cwd hwd]; exact hql
      refine Bounded.bind_lift fun cf1 _ => ?_
      cases cf1 with
      | Break _ => exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
      | Continue _ =>
        refine Bounded.bind_sub ((hsum_w quoted1).mono (K' := p.length / 2 + 155) (by omega)) (fun after _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun checksum _ => ?_
        refine Bounded.bind_sub (Counted.flows.amend.bounded (bk quoted1) checksum before after)
          (fun p2 _ _ => ?_) (by omega)
        refine Bounded.bind_sub (hwa_w p2 src dst) (fun pr4 _ _ => ?_) (by omega)
        rcases pr4 with ⟨⟨b1, a1⟩, p3⟩
        refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
        bound_ite
        · exact Bounded.bind_sub (Counted.flows.amend.bounded p3 checksum b1 a1)
            (fun _ _ _ => Bounded.pure_le _ _) (by omega)
        · exact Bounded.pure_le _ _

private theorem optionsOkFrom_congr_glue (h1 h2 : Slice U8) (j : Nat)
    (hlen : h1.length = h2.length)
    (heq : ∀ idx, j ≤ idx → idx < h1.length → h1.val[idx]! = h2.val[idx]!)
    (hok : Effect.Options.OptionsOkFrom h1 j) : Effect.Options.OptionsOkFrom h2 j := by
  generalize hk : h1.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    unfold Effect.Options.OptionsOkFrom at hok ⊢
    by_cases hj : j < h1.length
    · have hj2 : j < h2.length := by omega
      simp only [hj, ↓reduceDIte] at hok; simp only [hj2, ↓reduceDIte]
      have hkj : h1.val[j]! = h2.val[j]! := heq j (Nat.le_refl _) hj
      rw [← hkj]
      split at hok <;> rename_i hk0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        split at hok <;> rename_i hk1
        · simp only [hk1, ↓reduceIte]
          exact ih (h1.length - (j + 1)) (by omega) (j + 1)
            (fun idx hge hlt => heq idx (by omega) hlt) hok rfl
        · simp only [hk1, ↓reduceIte]
          obtain ⟨h1lt, h2sz, hle, hrt, hts, hrest⟩ := hok
          have hsz : h1.val[j + 1]! = h2.val[j + 1]! := heq (j + 1) (by omega) h1lt
          rw [← hsz]
          refine ⟨by omega, h2sz, by omega, fun hrk => ?_, fun htk => ?_, fun _ => ?_⟩
          · have hrt' := hrt hrk
            have h2lt : j + 2 < h1.length := by have := hrt'.1; omega
            rw [← heq (j + 2) (by omega) h2lt]; exact hrt'
          · have hts' := hts htk
            have h2lt : j + 2 < h1.length := by have := hts'.1; omega
            have h3lt : j + 3 < h1.length := by have := hts'.1; omega
            rw [← heq (j + 2) (by omega) h2lt, ← heq (j + 3) (by omega) h3lt]; exact hts'
          · exact ih (h1.length - (j + h1.val[j + 1]!.val)) (by omega) _
              (fun idx hge hlt => heq idx (by omega) hlt) (hrest h2sz) rfl
    · have hj2 : ¬ j < h2.length := by omega
      simp only [hj2, ↓reduceDIte]

private theorem index_mut_range_tail_eq {h s s' : Slice U8} {lo hi : Usize} {bk : Slice U8 → Slice U8}
    (hpr : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) h
      { start := lo, «end» := hi } = ok (s, bk))
    (hs' : s'.length = s.length) :
    (bk s').length = h.length ∧
    ∀ idx, hi.val ≤ idx → idx < h.length → (bk s').val[idx]! = h.val[idx]! := by
  have hlen := (_root_.Counted.len_index_mut_range hpr).2.2 s'
  have hsl := (_root_.Counted.len_index_mut_range hpr).1; dsimp only at hsl
  refine ⟨hlen, fun idx hge hlt => ?_⟩
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hpr
  split at hpr
  · rename_i hcond
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hpr)
    have hlo_le : lo.val ≤ hi.val := by scalar_tac
    have hhi_le : hi.val ≤ h.length := by scalar_tac
    have hsv : s'.val.length = hi.val - lo.val := by
      have : s'.val.length = s'.length := rfl; omega
    have hhv : h.val.length = h.length := rfl
    have hmin : min s'.val.length (h.val.length - lo.val) = hi.val - lo.val := by omega
    simp only [List.setSlice!, Slice.from_val, List.getElem!_eq_getElem?_getD, hmin]
    have hpref : (h.val.take lo.val ++ s'.val.take (hi.val - lo.val)).length = hi.val := by
      simp only [List.length_append, List.length_take]; omega
    rw [List.getElem?_append_right (by omega), hpref, show lo.val + (hi.val - lo.val) = hi.val by omega,
      List.getElem?_drop, show hi.val + (idx - hi.val) = idx by omega]
  · simp at hpr

private theorem glue_stamp_ok_length {D : Type _}
    (option opt' : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32)
    (hok : options.stamp option ports orig me clock = ok opt') :
    opt'.length = option.length := by
  unfold options.stamp at hok
  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
  dsimp only at hok; split at hok
  · split at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; exact glue_slice_update_len hok
    · obtain rfl := Library.ok_inj hok; rfl
  · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; split at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨⟨_, _⟩, hi, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨s2, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      exact (glue_slice_update_len hok).trans ((_root_.Counted.len_index_mut_range hi).2.2 s2)
    · split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨⟨_, _⟩, hi, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨s2, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨⟨_, _⟩, hi1, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨s5, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        exact (glue_slice_update_len hok).trans (((_root_.Counted.len_index_mut_range hi1).2.2 s5).trans ((_root_.Counted.len_index_mut_range hi).2.2 s2))
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; split at hok
        · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨⟨_, _⟩, hi, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨s2, _, hok⟩ := Library.bind_ok_inv hok; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          exact (glue_slice_update_len hok).trans ((_root_.Counted.len_index_mut_range hi).2.2 s2)
        · obtain rfl := Library.ok_inj hok; rfl

private theorem index_mut_range_slice_eq {h s : Slice U8} {lo hi : Usize} {bk : Slice U8 → Slice U8}
    (hpr : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) h
      { start := lo, «end» := hi } = ok (s, bk)) :
    s.length = hi.val - lo.val ∧
    ∀ k, k < hi.val - lo.val → s.val[k]! = h.val[lo.val + k]! := by
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hpr
  split at hpr
  · rename_i hcond
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hpr)
    have hlo_le : lo.val ≤ hi.val := by scalar_tac
    have hhi_le : hi.val ≤ h.length := by scalar_tac
    have hhv : h.val.length = h.length := rfl
    refine ⟨by simp only [Slice.length, Slice.from_val, List.slice, List.length_take,
      List.length_drop]; omega, fun k hk => ?_⟩
    simp only [Slice.from_val, List.slice, List.getElem!_eq_getElem?_getD,
      List.getElem?_take_of_lt hk, List.getElem?_drop]
  · simp at hpr

private theorem glue_stamp_no_owns_work {D : Type _}
    (ports : Slice (interface.Port D)) (orig : rules.Origin)
    (option : Slice U8) (me : Array U8 4#usize) (clock : U32)
    (h4 : 4 ≤ option.length) (hlt12 : option.length < 12)
    (hsz : option.val[1]!.val = option.length)
    (hts : Effect.Options.TimestampOptOk option.val[1]!.val option.val[2]!.val option.val[3]!.val) :
    Bounded (Counted.options.stamp option ports orig me clock) 20 := by
  unfold Counted.options.stamp
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_lift fun i hi => Bounded.bind_lift fun flag hflag =>
    Bounded.bind_lift fun i1 hi1 => Bounded.bind_lift fun i2 hi2 => ?_
  have hidx_val : ∀ (k : Usize) (b : U8), k.val < option.length → Slice.index_usize option k = ok b →
      b.val = option.val[k.val]!.val := fun k b hk hkb => by
    obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec option k hk)
    obtain rfl := Library.ok_inj (hkb.symm.trans hx)
    rw [hxe, ← getElem!_pos option.val k.val hk]
  have hiv : i.val = option.val[3]!.val := hidx_val 3#usize i (by scalar_tac) hi
  have hi1v : i1.val = option.val[2]!.val := hidx_val 2#usize i1 (by scalar_tac) hi1
  have hi2v : i2.val = option.val[1]!.val := hidx_val 1#usize i2 (by scalar_tac) hi2
  have hflagv : flag.val = option.val[3]!.val % 16 := by
    simp only [Std.lift, ok.injEq] at hflag
    rw [← hflag, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, hiv]
  bound_ite
  · bound_ite
    · exact Bounded.bind_lift fun _ _ => (Bounded.liftT _).mono (Nat.zero_le _)
    · exact Bounded.pure_le _ _
  · rename_i hle_ptr
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
      Bounded.bind_lift fun time _ => ?_
    bound_ite
    · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun pr _ => ?_
      rcases pr with ⟨s, _⟩
      refine Bounded.bind_lift fun s1 hs1 => ?_
      have hs1l : s1.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length time hs1
      refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s s1).mono
        (K' := 5) (by omega)) (fun _ _ _ => ?_) (by omega)
      exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
        (Bounded.liftT _).mono (Nat.zero_le _)
    · rename_i hne0
      bound_ite
      · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun pr _ => ?_
        rcases pr with ⟨s, _⟩
        refine Bounded.bind_lift fun s1 hs1 => ?_
        have hs1l : s1.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length me hs1
        refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s s1).mono
          (K' := 5) (by omega)) (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun pr1 _ => ?_
        rcases pr1 with ⟨s3, _⟩
        refine Bounded.bind_lift fun s4 hs4 => ?_
        have hs4l : s4.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length time hs4
        refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s3 s4).mono
          (K' := 5) (by omega)) (fun _ _ _ => ?_) (by omega)
        exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
          (Bounded.liftT _).mono (Nat.zero_le _)
      · exfalso
        have hptr_le : option.val[2]!.val ≤ option.val[1]!.val := by rw [← hi1v, ← hi2v]; scalar_tac
        have hfn0 : option.val[3]!.val % 16 ≠ 0 := fun h => hne0 (UScalar.eq_of_val_eq (by rw [hflagv, h]; rfl))
        have h5 := hts.2.1
        have hfit := (hts.2.2.2.2 hptr_le).2
        simp only [hfn0, ↓reduceIte] at hfit
        omega

private theorem glue_stamp_ports_work {D : Type _} {O : Nat}
    (ports : Slice (interface.Port D)) (orig : rules.Origin)
    (hOwns : ∀ a, Bounded (Counted.interface.owns ports orig a) O)
    (option : Slice U8) (me : Array U8 4#usize) (clock : U32) :
    Bounded (Counted.options.stamp option ports orig me clock)
      (O + Counted.options.quad.cost + 20) := by
  unfold Counted.options.stamp
  have ho := hOwns
  have hsize : ∀ (a : Array U8 4#usize) s,
      (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 4 :=
    fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
  bound_done_split

/-- Tight `options.record` bound on well-formed IPv4 headers (`header.length ≤ 60`,
calling `interface.owns` at most 3 times because only Timestamp options of
length `≥ 12` can enter the prespecified-address branch). -/
theorem options_record_tight_work {D : Type _} {O : Nat}
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32)
    (hOwns : ∀ a, Bounded (Counted.interface.owns ports orig a) O)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (hok : Effect.Options.OptionsOkFrom header 20) :
    Bounded (Counted.options.record header ports orig me clock)
      (3 * (O + Counted.options.quad.cost + 20) +
       40 * (Counted.options.end_of.cost + 10) + 1) := by
  have hloop : ∀ (h : Slice U8) (j : Usize),
      h.length ≤ 60 → Effect.Options.OptionsOkFrom h j.val →
      Bounded (Counted.options.record_loop h ports orig me clock j)
        (((h.length - j.val) / 12) * (O + Counted.options.quad.cost + 20) +
         (h.length - j.val) * (Counted.options.end_of.cost + 10)) := by
    intro h j
    generalize hk : h.length - j.val = k
    induction k using Nat.strong_induction_on generalizing h j with
    | _ k ih =>
      subst hk
      intro hlen60 hokj
      rw [Counted.options.record_loop]
      bound_ite
      · rename_i hlt
        have hj : j.val < h.length := by scalar_tac
        have hfit : h.length + 256 ≤ Usize.max := by scalar_tac
        have h1lin : Counted.options.end_of.cost + 10 ≤
            (h.length - j.val) * (Counted.options.end_of.cost + 10) := by
          have := Nat.mul_le_mul_right (Counted.options.end_of.cost + 10) (show 1 ≤ h.length - j.val by omega)
          simpa using this
        refine Bounded.bind_tick_sub ?_ (by omega)
        refine Bounded.bind_sub (Counted.options.end_of.bounded h j) (fun e ce he => ?_) (by omega)
        have heNat := (Counted.options.end_of.erase h j e).mpr ⟨ce, he⟩
        obtain ⟨e', he', hegt, hele, he0, he1, he2⟩ :=
          Library.ok_of_spec (Effect.Options.end_of_spec h j hj hfit)
        obtain rfl := Library.ok_inj (heNat.symm.trans he')
        refine Bounded.bind_lift fun kind hkind => ?_
        have hkeq : kind = h.val[j.val]! := by
          obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec h j hj)
          obtain rfl := Library.ok_inj (hkind.symm.trans hx)
          rw [hxe, getElem!_pos h.val j.val hj]
        have hdiv_le : (h.length - e.val) / 12 ≤ (h.length - j.val) / 12 :=
          Nat.div_le_div_right (by omega)
        have hdiv_mul := Nat.mul_le_mul_right (O + Counted.options.quad.cost + 20) hdiv_le
        have hstep_lin : (h.length - j.val) * (Counted.options.end_of.cost + 10) ≥
            (h.length - e.val) * (Counted.options.end_of.cost + 10) +
            (Counted.options.end_of.cost + 10) := by
          have := Nat.mul_le_mul_right (Counted.options.end_of.cost + 10)
            (show (h.length - e.val) + 1 ≤ h.length - j.val by omega)
          rwa [Nat.add_mul, Nat.one_mul] at this
        have hok_next : ∀ h', h'.length = h.length →
            (∀ idx, e.val ≤ idx → idx < h.length → h'.val[idx]! = h.val[idx]!) →
            Effect.Options.OptionsOkFrom h' e.val := by
          intro h' hlen' heq'
          have hok_e : Effect.Options.OptionsOkFrom h e.val := by
            unfold Effect.Options.OptionsOkFrom at hokj
            simp only [hj, ↓reduceDIte] at hokj
            by_cases hk0 : h.val[j.val]!.val = 0
            · have he_end := he0 (UScalar.eq_of_val_eq hk0)
              unfold Effect.Options.OptionsOkFrom; simp [he_end]
            · simp only [hk0, ↓reduceIte] at hokj
              by_cases hk1 : h.val[j.val]!.val = 1
              · have he_1 := he1 (UScalar.eq_of_val_eq hk1)
                simp only [hk1, ↓reduceIte] at hokj; rwa [he_1]
              · simp only [hk1, ↓reduceIte] at hokj
                obtain ⟨h1lt, h2sz, hle', _, _, hrest⟩ := hokj
                have he_sz := he2 (fun hc => hk0 (congrArg UScalar.val hc))
                  (fun hc => hk1 (congrArg UScalar.val hc)) h1lt h2sz hle'
                rw [he_sz]; exact hrest h2sz
          exact optionsOkFrom_congr_glue h h' e.val hlen'.symm
            (fun idx hge hlt => (heq' idx hge hlt).symm) hok_e
        bound_ite
        · rename_i hrecEq
          have hk7 : h.val[j.val]!.val = 7 := by rw [← hkeq, hrecEq]; unfold options.RECORD; rfl
          have hrt_info : j.val + 1 < h.length ∧ 2 ≤ h.val[j.val + 1]!.val ∧
              j.val + h.val[j.val + 1]!.val ≤ h.length ∧
              Effect.Options.RouteOptOk h.val[j.val + 1]!.val h.val[j.val + 2]!.val ∧
              e.val = j.val + h.val[j.val + 1]!.val := by
            unfold Effect.Options.OptionsOkFrom at hokj
            simp only [hj, ↓reduceDIte, hk7, show (7 : Nat) ≠ 0 by decide,
              show (7 : Nat) ≠ 1 by decide, ↓reduceIte] at hokj
            obtain ⟨h1lt, h2sz, hle', hrt, _, _⟩ := hokj
            exact ⟨h1lt, h2sz, hle', hrt (Or.inl trivial),
              he2 (by intro hc; have := congrArg UScalar.val hc; rw [hk7] at this; exact absurd this (by decide))
                  (by intro hc; have := congrArg UScalar.val hc; rw [hk7] at this; exact absurd this (by decide)) h1lt h2sz hle'⟩
          refine Bounded.bind_lift fun i2 hi2 => Bounded.bind_lift fun i3 hi3 =>
            Bounded.bind_lift fun i4 hi4 => Bounded.bind_lift fun i5 hi5 => ?_
          bound_ite
          · rename_i hptrLe
            refine Bounded.bind_lift fun i6 hi6 => Bounded.bind_lift fun i7 hi7 =>
              Bounded.bind_lift fun i8 hi8 => Bounded.bind_lift fun slot hslot =>
              Bounded.bind_lift fun i9 hi9 => ?_
            refine Bounded.bind_lift fun pr hpr => ?_
            obtain ⟨s, bk⟩ := pr
            refine Bounded.bind_lift fun s1 hs1 => ?_
            have hs1l : s1.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length me hs1
            refine Bounded.bind_sub ((Bounded.copy_from_slice_min core.marker.CopyU8 s s1).mono (K' := 5) (by omega))
              (fun s2 cs2 hs2 => ?_) (by omega)
            have hs2l : s2.length = s.length :=
              (_root_.Counted.len_copy_from_slice
                ((_root_.Counted.Erases.of (_root_.Counted.Up.copy_from_slice core.marker.CopyU8 s s1)
                  (_root_.Counted.Down.copy_from_slice core.marker.CopyU8 s s1) s2).mpr ⟨cs2, hs2⟩)).1
            have hi2v : i2.val = j.val + 2 := by have := Library.add_val hi2; scalar_tac
            have hi4v : i4.val = j.val + 1 := by have := Library.add_val hi4; scalar_tac
            have h2lt : j.val + 2 < h.length := by have := hrt_info.2.2.2.1.1; omega
            have hidx_val : ∀ (k : Usize) (b : U8), k.val < h.length → Slice.index_usize h k = ok b →
                b.val = h.val[k.val]!.val := fun k b hk hkb => by
              obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec h k hk)
              obtain rfl := Library.ok_inj (hkb.symm.trans hx)
              rw [hxe, ← getElem!_pos h.val k.val hk]
            have hi3v : i3.val = h.val[j.val + 2]!.val := by rw [hidx_val i2 i3 (by omega) hi3, hi2v]
            have hi5v : i5.val = h.val[j.val + 1]!.val := by rw [hidx_val i4 i5 (by omega) hi5, hi4v]
            have hi6v : i6.val = h.val[j.val + 2]!.val := by rw [hidx_val i2 i6 (by omega) hi6, hi2v]
            have hi7v : i7.val = i6.val := by simp only [Std.lift, ok.injEq] at hi7; rw [← hi7, U8.cast_Usize_val_eq]
            have hi8v : i8.val = j.val + i7.val := Library.add_val hi8
            have hslotv : slot.val = i8.val - 1 := by have := Library.sub_val hslot; scalar_tac
            have hi9v : i9.val = slot.val + 4 := by have := Library.add_val hi9; scalar_tac
            have hi9_le_e : i9.val ≤ e.val := by
              have hle_p : i3.val ≤ i5.val := by scalar_tac
              have hp3 := (hrt_info.2.2.2.1.2.2.2 (by omega)).2
              have hp4 := hrt_info.2.2.2.1.2.2.1; omega
            obtain ⟨hbk_len, hbk_tail⟩ := index_mut_range_tail_eq hpr hs2l
            refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun s3 hs3 => ?_
            have hs3_prop : s3.length = h.length ∧
                ∀ idx, e.val ≤ idx → idx < h.length → s3.val[idx]! = h.val[idx]! := by
              unfold Slice.update at hs3; split at hs3
              · simp at hs3
              · obtain rfl := Library.ok_inj hs3
                refine ⟨by simp [Slice.length, hbk_len], fun idx hge hlti => ?_⟩
                have hne : i2.val ≠ idx := by have := hrt_info.2.2.2.1.1; omega
                simp only [Slice.from_val, List.getElem!_eq_getElem?_getD]
                rw [List.getElem?_set_ne hne]
                simpa only [List.getElem!_eq_getElem?_getD] using hbk_tail idx (by omega) hlti
            exact (ih (s3.length - e.val) (by omega) s3 e rfl (by omega)
              (hok_next s3 hs3_prop.1 hs3_prop.2)).mono (by rw [hs3_prop.1]; omega)
          · exact (ih (h.length - e.val) (by omega) h e rfl hlen60
              (hok_next h rfl (fun _ _ _ => rfl))).mono (by omega)
        · bound_ite
          · rename_i htsEq
            have hk68 : h.val[j.val]!.val = 68 := by rw [← hkeq, htsEq]; unfold options.TIMESTAMP; rfl
            have hts_info : e.val = j.val + h.val[j.val + 1]!.val ∧
                Effect.Options.TimestampOptOk h.val[j.val + 1]!.val h.val[j.val + 2]!.val h.val[j.val + 3]!.val := by
              unfold Effect.Options.OptionsOkFrom at hokj
              simp only [hj, ↓reduceDIte, hk68, show (68 : Nat) ≠ 0 by decide,
                show (68 : Nat) ≠ 1 by decide, ↓reduceIte] at hokj
              obtain ⟨h1lt, h2sz, hle', _, hts, _⟩ := hokj
              exact ⟨he2 (by intro hc; have := congrArg UScalar.val hc; rw [hk68] at this; exact absurd this (by decide))
                (by intro hc; have := congrArg UScalar.val hc; rw [hk68] at this; exact absurd this (by decide)) h1lt h2sz hle',
                hts trivial⟩
            have h4 : j.val + 4 ≤ e.val := by have := hts_info.2.1; omega
            refine Bounded.bind_lift fun pr hpr => ?_
            obtain ⟨s, bk⟩ := pr
            obtain ⟨hslen, hselem⟩ := index_mut_range_slice_eq hpr
            by_cases h12 : j.val + 12 ≤ e.val
            · have hqStep : (h.length - e.val) / 12 + 1 ≤ (h.length - j.val) / 12 := by
                have hle12 : h.length - e.val + 12 ≤ h.length - j.val := by omega
                have hd := Nat.div_le_div_right (c := 12) hle12
                rwa [Nat.add_div_right _ (by decide)] at hd
              have hqMul := Nat.mul_le_mul_right (O + Counted.options.quad.cost + 20) hqStep
              rw [Nat.add_mul, Nat.one_mul] at hqMul
              refine Bounded.bind_sub (glue_stamp_ports_work ports orig hOwns s me clock)
                (fun s1 cs1 hs1 => ?_) (by omega)
              have hs1Nat := (Counted.options.stamp.erase s ports orig me clock s1).mpr ⟨cs1, hs1⟩
              have hs1len := glue_stamp_ok_length s s1 ports orig me clock hs1Nat
              obtain ⟨hbk_len, hbk_eq⟩ := index_mut_range_tail_eq hpr hs1len
              exact (ih ((bk s1).length - e.val) (by omega) (bk s1) e rfl (by omega)
                (hok_next (bk s1) hbk_len hbk_eq)).mono (by rw [hbk_len]; omega)
            · have hstep4 : (h.length - j.val) * (Counted.options.end_of.cost + 10) ≥
                  (h.length - e.val) * (Counted.options.end_of.cost + 10) +
                  4 * (Counted.options.end_of.cost + 10) := by
                have := Nat.mul_le_mul_right (Counted.options.end_of.cost + 10)
                  (show (h.length - e.val) + 4 ≤ h.length - j.val by omega)
                rwa [Nat.add_mul] at this
              have hs1 : s.val[1]! = h.val[j.val + 1]! := hselem 1 (by omega)
              have hs2 : s.val[2]! = h.val[j.val + 2]! := hselem 2 (by omega)
              have hs3 : s.val[3]! = h.val[j.val + 3]! := hselem 3 (by omega)
              have hstNo := glue_stamp_no_owns_work ports orig s me clock (by omega) (by omega)
                (by rw [hs1]; omega) (by rw [hs1, hs2, hs3]; exact hts_info.2)
              refine Bounded.bind_sub hstNo (fun s1 cs1 hs1' => ?_) (by omega)
              have hs1Nat := (Counted.options.stamp.erase s ports orig me clock s1).mpr ⟨cs1, hs1'⟩
              have hs1len := glue_stamp_ok_length s s1 ports orig me clock hs1Nat
              obtain ⟨hbk_len, hbk_eq⟩ := index_mut_range_tail_eq hpr hs1len
              exact (ih ((bk s1).length - e.val) (by omega) (bk s1) e rfl (by omega)
                (hok_next (bk s1) hbk_len hbk_eq)).mono (by rw [hbk_len]; omega)
          · exact (ih (h.length - e.val) (by omega) h e rfl hlen60
              (hok_next h rfl (fun _ _ _ => rfl))).mono (by omega)
      · exact Bounded.pure_le _ _
  unfold Counted.options.record
  refine Bounded.bind_tick_sub ?_ (by omega)
  exact (hloop header 20#usize h60 hok).mono (by
    have h20v : (20#usize : Usize).val = 20 := rfl
    rw [h20v]
    have hsub : header.length - 20 ≤ 40 := by omega
    have hdiv : (header.length - 20) / 12 ≤ 3 := by omega
    have h1 := Nat.mul_le_mul_right (O + Counted.options.quad.cost + 20) hdiv
    have h2 := Nat.mul_le_mul_right (Counted.options.end_of.cost + 10) hsub
    omega)

end RouterProofs.Top
