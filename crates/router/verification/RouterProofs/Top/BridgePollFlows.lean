import RouterProofs.Effect.Header.Ipv4HeaderLen
import RouterProofs.Effect.Flows.Write
import RouterProofs.Effect.Kinds.Total
import Library

/-! # IPv4 header-options preservation of `flows::write`

Proves that `flows.write` on an IPv4 packet preserves the packet length, byte `0`
(version and IHL), and every IPv4 option byte in `[20..ihl)`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Top

theorem slice_eq {a b : Slice U8} (h : a.val = b.val) : a = b :=
  (Slice.eq_iff a b).mpr h

theorem flows_headerLenSpec : Flows.HeaderLenSpec := fun p h0 => by
  obtain ⟨hl, hhl, hhlv, _⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec p h0)
  exact ⟨hl, hhl, hhlv⟩

theorem flows_sameFamilySpec : Flows.SameFamilySpec := fun a b => by
  cases a <;> cases b <;> refine ⟨_, rfl, ?_⟩ <;> simp [Flows.SameFamily]

private theorem flows_put_preserves (p : Slice U8) (at_ : Usize) (v : U16) (p' : Slice U8)
    (h : flows.put p at_ v = ok p') :
    p'.length = p.length ∧
    ∀ k, k ≠ at_.val → k ≠ at_.val + 1 → p'.val[k]! = p.val[k]! := by
  unfold flows.put at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨high, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨low, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨p1, hp1, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨i1, hi1, h5⟩ := Library.bind_ok_inv h4
  have h1val : p1.val = p.val.set at_.val high ∧ p1.length = p.length := by
    simp only [Slice.update] at hp1
    split at hp1
    · simp at hp1
    · obtain rfl := Library.ok_inj hp1
      exact ⟨by simp, by simp [Slice.length]⟩
  have hi1v : i1.val = at_.val + 1 := by
    have := Library.add_val hi1
    have h1v : (1#usize : Usize).val = 1 := rfl
    omega
  have h2val : p'.val = p1.val.set i1.val low ∧ p'.length = p1.length := by
    simp only [Slice.update] at h5
    split at h5
    · simp at h5
    · obtain rfl := Library.ok_inj h5
      exact ⟨by simp, by simp [Slice.length]⟩
  refine ⟨h2val.2.trans h1val.2, fun k hne0 hne1 => ?_⟩
  rw [h2val.1, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega : i1.val ≠ k),
    h1val.1, List.getElem?_set_ne (Ne.symm hne0), ← List.getElem!_eq_getElem?_getD]

private theorem flows_amend_preserves (p : Slice U8) (at_ : Usize) (old new : U16) (p' : Slice U8)
    (h : flows.amend p at_ old new = ok p') :
    p'.length = p.length ∧
    ∀ k, k ≠ at_.val → k ≠ at_.val + 1 → p'.val[k]! = p.val[k]! := by
  unfold flows.amend at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
  obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
  obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
  obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
  obtain ⟨i8, _, h10⟩ := Library.bind_ok_inv h9
  exact flows_put_preserves p at_ i8 p' h10

private theorem flows_write_port_preserves (p : Slice U8) (at_ : Usize) (port : U16)
    (isSum : Bool) (cs : Usize) (p' : Slice U8)
    (h : flows.write_port p at_ port isSum cs = ok p') :
    p'.length = p.length ∧
    ∀ k, k < at_.val → k < cs.val → p'.val[k]! = p.val[k]! := by
  unfold flows.write_port at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨p1, hp1, h2⟩ := Library.bind_ok_inv h1
  have ⟨hl1, hk1⟩ := flows_put_preserves p at_ port p1 hp1
  cases isSum with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    obtain rfl := Library.ok_inj h2
    exact ⟨hl1, fun k hlt _ => hk1 k (by omega) (by omega)⟩
  | true =>
    simp only [↓reduceIte] at h2
    have ⟨hl2, hk2⟩ := flows_amend_preserves p1 cs _ _ p' h2
    exact ⟨hl2.trans hl1, fun k hlt1 hlt2 =>
      (hk2 k (by omega) (by omega)).trans (hk1 k (by omega) (by omega))⟩

private theorem flows_write_addresses_v4_preserves (p : Slice U8)
    (src dst : fictionet_core.addresses.Address)
    (res : (U16 × U16) × Slice U8)
    (hsrc : Flows.IsV4 src) (hdst : Flows.IsV4 dst)
    (h : flows.write_addresses p src dst = ok res) :
    res.2.length = p.length ∧
    ∀ k, (k < 10 ∨ 20 ≤ k) → res.2.val[k]! = p.val[k]! := by
  obtain ⟨s4, rfl⟩ := hsrc; obtain ⟨d4, rfl⟩ := hdst
  unfold flows.write_addresses at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨s1, back1⟩, hs1, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨s3, hs3, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨⟨s4', back2⟩, hs4, h6⟩ := Library.bind_ok_inv h5
  obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
  obtain ⟨s6, hs6, h8⟩ := Library.bind_ok_inv h7
  obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
  obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
  obtain ⟨p3, hp3, h11⟩ := Library.bind_ok_inv h10
  obtain rfl := Library.ok_inj h11
  have hcopy_len : ∀ a b c, core.slice.Slice.copy_from_slice core.marker.CopyU8 a b = ok c →
      c.length = a.length := by
    intro a b c hc; simp only [core.slice.Slice.copy_from_slice] at hc
    split at hc
    · rename_i hlen; obtain rfl := Library.ok_inj hc
      have hlv := congrArg UScalar.val hlen; simp only [Slice.len_val] at hlv; exact hlv.symm
    · simp at hc
  have hmut_range : ∀ (x : Slice U8) (a b : Usize) (sub : Slice U8) (bk : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) x
        { start := a, «end» := b } = ok (sub, bk) →
      ∀ sub' : Slice U8, sub'.length = sub.length →
        (bk sub').length = x.length ∧
        ∀ k, (k < a.val ∨ b.val ≤ k) → (bk sub').val[k]! = x.val[k]! := by
    intro x a b sub bk hm sub' hsl
    simp only [core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
    split at hm
    · rename_i hcond
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hm)
      refine ⟨by simp [Slice.length, List.length_setSlice!], fun k hk => ?_⟩
      have hab : a.val ≤ b.val ∧ b.val ≤ x.val.length := by
        have hx : x.val.length = x.length := rfl; scalar_tac
      have hlen_sub' : sub'.val.length = b.val - a.val := by
        simp only [Slice.length, Slice.from_val, List.slice_length] at hsl; omega
      have hmin : min sub'.val.length (x.val.length - a.val) = b.val - a.val := by omega
      simp only [List.getElem!_eq_getElem?_getD, Slice.from_val, List.setSlice!, hmin]
      rcases hk with hlt | hge
      · have h1 : k < (x.val.take a.val).length := by simp only [List.length_take]; omega
        rw [List.getElem?_append_left (by simp only [List.length_append, List.length_take]; omega),
          List.getElem?_append_left h1, List.getElem?_take_of_lt hlt]
      · have h1 : (x.val.take a.val ++ List.take (b.val - a.val) sub'.val).length ≤ k := by
          simp only [List.length_append, List.length_take]; omega
        rw [List.getElem?_append_right h1, List.getElem?_drop]
        congr 2
        simp only [List.length_append, List.length_take]; omega
    · simp at hm
  have ⟨hl1, hk1⟩ := hmut_range p 12#usize 16#usize s1 back1 hs1 s3 (hcopy_len _ _ _ hs3)
  have ⟨hl2, hk2⟩ := hmut_range (back1 s3) 16#usize 20#usize s4' back2 hs4 s6 (hcopy_len _ _ _ hs6)
  have ⟨hl3, hk3⟩ := flows_amend_preserves (back2 s6) 10#usize _ _ p3 hp3
  refine ⟨hl3.trans (hl2.trans hl1), fun k hk => ?_⟩
  exact (hk3 k (by scalar_tac) (by scalar_tac)).trans ((hk2 k (by scalar_tac)).trans (hk1 k (by scalar_tac)))

private theorem flows_may_say_v4_flow (p : Slice U8) (flow : flows.Flow)
    (at_ : Usize) (upper : flows.Upper)
    (hv4 : p.val[0]!.val / 16 = 4)
    (hspk : flows.speaker p = ok (at_, upper))
    (hsp : Flows.SpeakerPost p at_ upper)
    (hrm : flows.may_say p flow = ok (.Ok ())) :
    Flows.IsV4 flow.source.address ∧
    Flows.IsV4 flow.destination.address := by
  let said : Slice U8 := Slice.from (p.val.drop at_.val) (by
    have := p.property; simp only [List.length_drop]; have := hsp.at_le; scalar_tac)
  have hsaid : said.val = p.val.drop at_.val := Slice.from_val _ _
  unfold flows.may_say at hrm
  obtain ⟨⟨at0, up0⟩, hsp0, hm1⟩ := Library.bind_ok_inv hrm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hspk.symm.trans hsp0))
  obtain ⟨sd0, hsd0, hm2⟩ := Library.bind_ok_inv hm1
  have hsd_eq : sd0 = said := by
    simp only [core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hsd0
    split at hsd0
    · obtain rfl := Library.ok_inj hsd0; exact slice_eq (by rw [hsaid]; simp)
    · simp at hsd0
  subst hsd_eq
  obtain ⟨rp0, hrp0, hm3⟩ := Library.bind_ok_inv hm2
  cases rp0 with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hm3
  | Ok optp =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hm3
    obtain ⟨rd0, hrd0, hm4⟩ := Library.bind_ok_inv hm3
    cases rd0 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hm4
    | Ok optd =>
      simp only [Std.bind_ok] at hm4
      cases optp with
      | none => cases Library.ok_inj hm4
      | some ports =>
        cases optd with
        | none => cases Library.ok_inj hm4
        | some old =>
          obtain ⟨rp0', hrp0', hpv⟩ := Library.ok_of_spec
            (Flows.ports_of_spec said upper (hsp.said_valid said hsaid))
          obtain rfl := Library.ok_inj (hrp0.symm.trans hrp0')
          obtain ⟨pr, at2, rfl, _⟩ := hpv
          obtain ⟨rd0', hrd0', hdir0⟩ := Library.ok_of_spec
            (Flows.direct_spec flows_headerLenSpec said (.Here pr at2) (hsp.said_valid said hsaid))
          obtain rfl := Library.ok_inj (hrd0.symm.trans hrd0')
          have hsaidV4 : said.val[0]!.val / 16 = 4 := by
            by_cases hat0 : at_ = 0#usize
            · have : said = p := slice_eq (by simpa [hat0] using hsaid); rw [this]; exact hv4
            · have hpos : at_.val > 0 := by have : at_.val ≠ 0 := fun hz => hat0 (UScalar.eq_of_val_eq hz); omega
              rcases hsp.same_ver said hpos (by intro hc; cases hc) hsaid with ⟨_, hs4⟩ | ⟨_, _, hv6p, _⟩
              · exact hs4
              · omega
          have holdSrcV4 : Flows.IsV4 old.source.address := hdir0.2.mpr (by omega)
          obtain ⟨nw, hnw, hm5⟩ := Library.bind_ok_inv hm4
          obtain ⟨nw', hnw', hnwEq⟩ := Flows.as_said_ok at_ flow
          obtain rfl := Library.ok_inj (hnw.symm.trans hnw')
          obtain ⟨⟨nw1, _⟩, hnw1, hm6⟩ := Library.bind_ok_inv hm5
          have hnw1_eq : nw1 = nw := by
            cases ports <;> (obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hnw1); rfl)
          rw [hnw1_eq] at hm6
          obtain ⟨_, _, hm8⟩ := Library.bind_ok_inv hm6
          obtain ⟨_, _, hm9⟩ := Library.bind_ok_inv hm8
          obtain ⟨b1, hb1, hm11⟩ := Library.bind_ok_inv hm9
          obtain ⟨b2, hb2, hm13⟩ := Library.bind_ok_inv hm11
          have hb12 : b1 = true ∧ b2 = true := by
            cases b1 <;> cases b2 <;> simp at hm13 ⊢
          have hnwSrcV4 : Flows.IsV4 nw.source.address := by
            obtain ⟨x, hx⟩ := holdSrcV4
            cases hns : nw.source.address with
            | V4 y => exact ⟨y, rfl⟩
            | V6 _ => rw [hx, hns] at hb1; unfold kinds.same_family at hb1; rw [← Library.ok_inj hb1] at hb12; cases hb12.1
          have hnwDstV4 : Flows.IsV4 nw.destination.address := by
            obtain ⟨x, hx⟩ := holdSrcV4
            cases hnd : nw.destination.address with
            | V4 y => exact ⟨y, rfl⟩
            | V6 _ => rw [hx, hnd] at hb2; unfold kinds.same_family at hb2; rw [← Library.ok_inj hb2] at hb12; cases hb12.2
          by_cases hgt : at_ > 0#usize
          · rw [hnwEq, ite_eq_left hgt] at hnwSrcV4 hnwDstV4
            exact ⟨hnwDstV4, hnwSrcV4⟩
          · rw [hnwEq, ite_eq_right hgt] at hnwSrcV4 hnwDstV4
            exact ⟨hnwSrcV4, hnwDstV4⟩

/-- On any IPv4 packet (`p[0]/16 = 4`, `20 ≤ ihl ≤ p.length`), `flows.write`
preserves byte `0` and every IPv4 option byte `[20..ihl)`. -/
theorem flows_write_v4_preserves_options (p : Slice U8) (flow : flows.Flow)
    (r : core.result.Result Unit rules.Refusal) (p' : Slice U8)
    (hv4 : p.val[0]!.val / 16 = 4)
    (hihl20 : 20 ≤ (p.val[0]!.val % 16) * 4)
    (hihl_le : (p.val[0]!.val % 16) * 4 ≤ p.length)
    (h : flows.write p flow = ok (r, p')) :
    p'.length = p.length ∧ p'.val[0]! = p.val[0]! ∧
    ∀ k, 20 ≤ k → k < (p.val[0]!.val % 16) * 4 → p'.val[k]! = p.val[k]! := by
  have hihl_v4 : ∀ (u : flows.Upper), flows.upper p = ok u →
      ∀ pr at_, u = .Here pr at_ → (p.val[0]!.val % 16) * 4 ≤ at_.val := by
    intro u hu pr at_ heq
    unfold flows.upper at hu
    obtain ⟨b, _, hu1⟩ := Library.bind_ok_inv hu
    cases b with
    | true =>
      simp only [↓reduceIte] at hu1
      obtain ⟨_, _, hu2⟩ := Library.bind_ok_inv hu1
      obtain ⟨_, _, hu3⟩ := Library.bind_ok_inv hu2
      obtain ⟨_, _, hu4⟩ := Library.bind_ok_inv hu3
      obtain ⟨_, _, hu5⟩ := Library.bind_ok_inv hu4
      obtain ⟨_, _, hu6⟩ := Library.bind_ok_inv hu5
      split at hu6
      · rw [← Library.ok_inj hu6] at heq; cases heq
      · obtain ⟨hl, hhl, hu7⟩ := Library.bind_ok_inv hu6
        obtain ⟨hl', hhl', hhlv, _⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec p (by omega))
        obtain rfl := Library.ok_inj (hhl.symm.trans hhl')
        rw [← Library.ok_inj hu7] at heq; cases heq; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hu1
      obtain ⟨o6, ho6, hu2⟩ := Library.bind_ok_inv hu1
      obtain ⟨o6', ho6', hpost6⟩ := Library.ok_of_spec
        (Ipv6Write.ipv6_fixed_read ⟨fun _ => false, fun _ => true, fun _ => 0⟩ p)
      obtain rfl := Library.ok_inj (ho6.symm.trans ho6')
      cases o6 with
      | none => rw [← Library.ok_inj hu2] at heq; cases heq
      | some _ =>
        have hv6w := hpost6.2.1
        have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
        unfold FictionetSpec.Ip.v6Version at hv6w; rw [← hb0] at hv6w; omega
  have hquote_ge : ∀ (u : flows.Upper) (q : Usize),
      flows.upper p = ok u → flows.quote_of p u = ok (some q) →
      q.val < p.length → (p.val[0]!.val % 16) * 4 + 8 ≤ q.val := by
    intro u q hu hq hqlt
    unfold flows.quote_of at hq
    cases u with
    | Hidden => cases Library.ok_inj hq
    | Elsewhere _ => cases Library.ok_inj hq
    | Here pr at_ =>
      have hat_ge := hihl_v4 (.Here pr at_) hu pr at_ rfl
      obtain ⟨bi, _, hq1⟩ := Library.bind_ok_inv hq
      cases bi with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hq1; cases Library.ok_inj hq1
      | true =>
        simp only [↓reduceIte] at hq1
        split at hq1
        · cases Library.ok_inj hq1
        · obtain ⟨_, _, hq2⟩ := Library.bind_ok_inv hq1
          obtain ⟨be, _, hq3⟩ := Library.bind_ok_inv hq2
          cases be with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hq3; cases Library.ok_inj hq3
          | true =>
            simp only [↓reduceIte] at hq3
            obtain ⟨rem, _, hq4⟩ := Library.bind_ok_inv hq3
            by_cases hs : rem < 8#usize
            · rw [ite_eq_left hs] at hq4
              have hqeq := Option.some.inj (Library.ok_inj hq4)
              rw [← hqeq, Slice.len_val] at hqlt; omega
            · rw [ite_eq_right hs] at hq4
              obtain ⟨q1, hq1eq, hq5⟩ := Library.bind_ok_inv hq4
              have hqeq := Option.some.inj (Library.ok_inj hq5)
              have hv := Library.add_val hq1eq
              rw [← hqeq]; scalar_tac
  have hwd_v4 : ∀ (pr : U8) (at_ : Usize) (fl : flows.Flow)
      (res : core.result.Result Unit rules.Refusal × Slice U8),
      (p.val[0]!.val % 16) * 4 ≤ at_.val →
      Flows.UpperValid p (.Here pr at_) →
      Flows.IsV4 fl.source.address →
      Flows.IsV4 fl.destination.address →
      flows.write_direct p (.Here pr at_) fl = ok res →
      res.2.length = p.length ∧ res.2.val[0]! = p.val[0]! ∧
      ∀ k, 20 ≤ k → k < (p.val[0]!.val % 16) * 4 → res.2.val[k]! = p.val[k]! := by
    intro pr at_ fl res hat_ge hup hs4 hd4 hwd
    unfold flows.write_direct at hwd
    obtain ⟨rp, hrp, hwd1⟩ := Library.bind_ok_inv hwd
    obtain ⟨rp', hrp', hpostp⟩ := Library.ok_of_spec (Flows.ports_of_spec p (.Here pr at_) hup)
    obtain rfl := Library.ok_inj (hrp.symm.trans hrp')
    cases rp with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hwd1
      rw [← hwd1]; exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
    | Ok opt =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hwd1
      cases opt with
      | none => rw [← Library.ok_inj hwd1]; exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
      | some ports =>
        obtain ⟨_, at', heqU, hpv⟩ := hpostp
        injection heqU with _ hatEq; subst hatEq
        obtain ⟨wa, hwa, hwd4⟩ := Library.bind_ok_inv hwd1
        have ⟨hwa_len, hwa_k⟩ := flows_write_addresses_v4_preserves p _ _ wa hs4 hd4 hwa
        obtain ⟨cs, hcs, hwd5⟩ := Library.bind_ok_inv hwd4
        have hcs_ge : at_.val ≤ cs.val := by
          split at hcs <;> (have := Library.add_val hcs; omega)
        obtain ⟨_, _, hwd6⟩ := Library.bind_ok_inv hwd5
        obtain ⟨isSum, _, hwd7⟩ := Library.bind_ok_inv hwd6
        obtain ⟨p2, hp2, hwd8⟩ := Library.bind_ok_inv hwd7
        have ⟨hp2_len, hp2_k⟩ : p2.length = wa.2.length ∧
            ∀ k, k < cs.val → p2.val[k]! = wa.2.val[k]! := by
          split at hp2
          · have ⟨hl, hk⟩ := flows_amend_preserves wa.2 cs wa.1.1 wa.1.2 p2 hp2
            exact ⟨hl, fun k hlt => hk k (by omega) (by omega)⟩
          · obtain rfl := Library.ok_inj hp2; exact ⟨rfl, fun _ _ => rfl⟩
        obtain ⟨p3, hp3, hwd9⟩ := Library.bind_ok_inv hwd8
        have ⟨hp3_len, hp3_k⟩ : p3.length = p2.length ∧
            ∀ k, k < at_.val → p3.val[k]! = p2.val[k]! := by
          cases ports with
          | Both a =>
            obtain ⟨rfl, _⟩ := hpv
            obtain ⟨p4, hp4, hp3'⟩ := Library.bind_ok_inv hp3
            obtain ⟨i2, hi2, hp3''⟩ := Library.bind_ok_inv hp3'
            have hi2v := Library.add_val hi2
            have ⟨hl4, hk4⟩ := flows_write_port_preserves p2 a _ isSum cs p4 hp4
            have ⟨hl3, hk3⟩ := flows_write_port_preserves p4 i2 _ isSum cs p3 hp3''
            exact ⟨hl3.trans hl4, fun k hlt =>
              (hk3 k (by omega) (by omega)).trans (hk4 k hlt (by omega))⟩
          | Source a =>
            obtain ⟨ha, _⟩ := hpv
            have ⟨hl3, hk3⟩ := flows_write_port_preserves p2 a _ isSum cs p3 hp3
            exact ⟨hl3, fun k hlt => hk3 k (by omega) (by omega)⟩
          | Destination a =>
            obtain ⟨ha, _⟩ := hpv
            have ⟨hl3, hk3⟩ := flows_write_port_preserves p2 a _ isSum cs p3 hp3
            exact ⟨hl3, fun k hlt => hk3 k (by omega) (by omega)⟩
        have ⟨hres_len, hres_k⟩ : res.2.length = p3.length ∧
            ∀ k, k < cs.val → res.2.val[k]! = p3.val[k]! := by
          split at hwd9
          · obtain ⟨_, _, hwd10⟩ := Library.bind_ok_inv hwd9
            split at hwd10
            · obtain ⟨p4, hp4, hwd11⟩ := Library.bind_ok_inv hwd10
              have ⟨hl4, hk4⟩ := flows_put_preserves p3 cs 65535#u16 p4 hp4
              rw [← Library.ok_inj hwd11]; exact ⟨hl4, fun k hlt => hk4 k (by omega) (by omega)⟩
            · rw [← Library.ok_inj hwd10]; exact ⟨rfl, fun _ _ => rfl⟩
          · rw [← Library.ok_inj hwd9]; exact ⟨rfl, fun _ _ => rfl⟩
        refine ⟨hres_len.trans (hp3_len.trans (hp2_len.trans hwa_len)), ?_, fun k hk1 hk2 => ?_⟩
        · exact (hres_k 0 (by omega)).trans ((hp3_k 0 (by omega)).trans
            ((hp2_k 0 (by omega)).trans (hwa_k 0 (Or.inl (by omega)))))
        · exact (hres_k k (by omega)).trans ((hp3_k k (by omega)).trans
            ((hp2_k k (by omega)).trans (hwa_k k (Or.inr hk1))))
  unfold flows.write at h
  obtain ⟨rm, hrm, h1⟩ := Library.bind_ok_inv h
  obtain ⟨rm', hrm', hmay⟩ := Library.ok_of_spec
    (Flows.may_say_spec flows_headerLenSpec flows_sameFamilySpec p flow)
  obtain rfl := Library.ok_inj (hrm.symm.trans hrm')
  cases rm with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h1
    obtain ⟨_, rfl⟩ := h1
    exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
  | Ok u0 =>
    cases u0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h1
    have hms := hmay rfl
    obtain ⟨⟨at_, upper⟩, hspk, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨at_', upper'⟩, hspk', hsp⟩ := Flows.speaker_ok flows_headerLenSpec p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hspk.symm.trans hspk'))
    obtain ⟨new, hnew, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨new', hnew', hnewEq⟩ := Flows.as_said_ok at_ flow
    obtain rfl := Library.ok_inj (hnew.symm.trans hnew')
    let said : Slice U8 := Slice.from (p.val.drop at_.val) (by
      have := p.property; simp only [List.length_drop]; scalar_tac)
    have hsaid : said.val = p.val.drop at_.val := Slice.from_val _ _
    have hms_sp := hms.speaker at_ upper said hspk hsaid
    have hsf_flow := flows_may_say_v4_flow p flow at_ upper hv4 hspk hsp hrm
    by_cases hat0 : at_ = 0#usize
    · rw [ite_eq_left hat0] at h3
      have hnf : new = flow := by rw [hnewEq, hat0]; simp
      rw [hnf] at h3
      have hsp_eq : said = p := slice_eq (by simpa [hat0] using hsaid)
      obtain ⟨_, _, hpv⟩ := hms_sp.ports
      obtain ⟨pr, at2, rfl, _⟩ := hpv
      have hup0 : Flows.UpperValid p (.Here pr at2) := hsp_eq ▸ hsp.said_valid said hsaid
      have hat_ge : (p.val[0]!.val % 16) * 4 ≤ at2.val := by
        unfold flows.speaker at hspk
        obtain ⟨u0, hu0, hs1⟩ := Library.bind_ok_inv hspk
        obtain ⟨oq, hoq, hs2⟩ := Library.bind_ok_inv hs1
        cases oq with
        | none =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hs2)
          exact hihl_v4 (.Here pr at2) hu0 pr at2 rfl
        | some q =>
          exfalso
          dsimp only at hs2
          obtain ⟨u0', hu0', hu0p⟩ := Library.ok_of_spec (Flows.upper_spec flows_headerLenSpec p)
          obtain rfl := Library.ok_inj (hu0.symm.trans hu0')
          obtain ⟨oq', hoq', hqp⟩ := Library.ok_of_spec (Flows.quote_of_spec p u0 hu0p)
          obtain rfl := Library.ok_inj (hoq.symm.trans hoq')
          have hqge : 20 ≤ q.val := (hqp q rfl).1
          split at hs2
          · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs2
            obtain ⟨_, _, hs4⟩ := Library.bind_ok_inv hs3
            obtain ⟨_, _, hs5⟩ := Library.bind_ok_inv hs4
            obtain ⟨_, _, hs6⟩ := Library.bind_ok_inv hs5
            split at hs6
            · obtain ⟨heq0, _⟩ := Prod.mk.inj (Library.ok_inj hs6)
              rw [hat0] at heq0; have := congrArg UScalar.val heq0; simp at this; omega
            · obtain ⟨_, _, hs7⟩ := Library.bind_ok_inv hs6
              obtain ⟨_, _, hs8⟩ := Library.bind_ok_inv hs7
              obtain ⟨heq0, _⟩ := Prod.mk.inj (Library.ok_inj hs8)
              rw [hat0] at heq0; have := congrArg UScalar.val heq0; simp at this; omega
          · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs2
            obtain ⟨_, _, hs4⟩ := Library.bind_ok_inv hs3
            obtain ⟨heq0, _⟩ := Prod.mk.inj (Library.ok_inj hs4)
            rw [hat0] at heq0; have := congrArg UScalar.val heq0; simp at this; omega
      exact hwd_v4 pr at2 flow (r, p') hat_ge hup0 hsf_flow.1 hsf_flow.2 h3
    · rw [ite_eq_right hat0] at h3
      have hpos : at_.val > 0 := by have : at_.val ≠ 0 := fun hz => hat0 (UScalar.eq_of_val_eq hz); omega
      have hltp : at_.val < p.length := by have := hms_sp.quoted_ge hpos; omega
      have hat_ge8 : (p.val[0]!.val % 16) * 4 + 8 ≤ at_.val := by
        unfold flows.speaker at hspk
        obtain ⟨u0, hu0, hs1⟩ := Library.bind_ok_inv hspk
        obtain ⟨oq, hoq, hs2⟩ := Library.bind_ok_inv hs1
        cases oq with
        | none =>
          obtain ⟨heq0, _⟩ := Prod.mk.inj (Library.ok_inj hs2)
          exact absurd heq0.symm hat0
        | some q =>
          dsimp only at hs2
          have hqeq : q = at_ := by
            split at hs2
            · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs2
              obtain ⟨_, _, hs4⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs5⟩ := Library.bind_ok_inv hs4
              obtain ⟨_, _, hs6⟩ := Library.bind_ok_inv hs5
              split at hs6
              · exact (Prod.mk.inj (Library.ok_inj hs6)).1
              · obtain ⟨_, _, hs7⟩ := Library.bind_ok_inv hs6
                obtain ⟨_, _, hs8⟩ := Library.bind_ok_inv hs7
                exact (Prod.mk.inj (Library.ok_inj hs8)).1
            · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs2
              obtain ⟨_, _, hs4⟩ := Library.bind_ok_inv hs3
              exact (Prod.mk.inj (Library.ok_inj hs4)).1
          rw [hqeq] at hoq
          exact hquote_ge u0 at_ hu0 hoq hltp
      obtain ⟨⟨src, dst⟩, haw, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨⟨quoted, qback⟩, hqmut, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨before, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨⟨r1, q1⟩, hwdq, h7⟩ := Library.bind_ok_inv h6
      simp only [Std.uncurry_apply_pair] at h7
      have hqb_pres : (qback q1).length = p.length ∧
          ∀ k, k < at_.val → (qback q1).val[k]! = p.val[k]! := by
        simp only [core.slice.index.Slice.index_mut,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at hqmut
        split at hqmut
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hqmut)
          refine ⟨by simp [Slice.length, List.length_setSlice!], fun k hk => ?_⟩
          simp only [List.getElem!_eq_getElem?_getD, Slice.from_val, List.setSlice!]
          have h1 : k < (p.val.take at_.val).length := by
            simp only [List.length_take]; have hp : p.val.length = p.length := rfl; omega
          rw [List.getElem?_append_left (by simp only [List.length_append, List.length_take]; have hp : p.val.length = p.length := rfl; omega),
            List.getElem?_append_left h1, List.getElem?_take_of_lt hk]
        · simp at hqmut
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at h7
        obtain ⟨_, rfl⟩ := h7
        exact ⟨hqb_pres.1, hqb_pres.2 0 (by omega), fun k _ hk2 => hqb_pres.2 k (by omega)⟩
      | Ok u1 =>
        cases u1
        simp only [Std.bind_ok] at h7
        obtain ⟨after, _, h8⟩ := Library.bind_ok_inv h7
        obtain ⟨cs, hcs, h9⟩ := Library.bind_ok_inv h8
        have hcsv : cs.val = at_.val - 6 := by have := Library.sub_val hcs; scalar_tac
        obtain ⟨p2, hp2, h10⟩ := Library.bind_ok_inv h9
        have ⟨hp2_len, hp2_k⟩ := flows_amend_preserves (qback q1) cs before after p2 hp2
        obtain ⟨⟨⟨b1, a1⟩, p3⟩, hwa, h11⟩ := Library.bind_ok_inv h10
        have hawV4 : Flows.IsV4 src ∧ Flows.IsV4 dst := by
          obtain ⟨⟨src', dst'⟩, haw', hawSpec⟩ := Library.ok_of_spec
            (Flows.addresses_with_spec flows_headerLenSpec Effect.Kinds.same_ok p (some flow))
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (haw.symm.trans haw'))
          have hsrc4 : Flows.IsV4 src := by
            rcases hawSpec with hiff | ⟨fl, hfl, hsrcEq⟩
            · cases hsrc' : src with
              | V4 x => exact ⟨x, rfl⟩
              | V6 x => exfalso; have := hiff.mp ⟨x, hsrc'⟩; omega
            · injection hfl with hfl'; subst hfl'; dsimp only at hsrcEq; rw [hsrcEq]; exact hsf_flow.1
          have hdst4 : Flows.IsV4 dst := by
            unfold flows.addresses_with at haw
            obtain ⟨⟨src0, dst0⟩, haddrs, ha1⟩ := Library.bind_ok_inv haw
            obtain ⟨addrs', haddrs', hfam, hv6a, _⟩ := Library.ok_of_spec (Flows.addresses_spec p)
            obtain rfl := Library.ok_inj (haddrs'.symm.trans haddrs)
            have hadd2 : Flows.IsV4 dst0 := by
              rcases hfam with ⟨_, y, _, hy⟩ | ⟨x, _, hx, _⟩
              · exact ⟨y, hy⟩
              · exfalso; have := hv6a.mp ⟨x, hx⟩; omega
            obtain ⟨rf, _, ha2⟩ := Library.bind_ok_inv ha1
            dsimp only at ha2
            cases rf with
            | Err _ => have hd := (Prod.mk.inj (Library.ok_inj ha2)).2; rw [← hd]; exact hadd2
            | Ok opt =>
              cases opt with
              | none => have hd := (Prod.mk.inj (Library.ok_inj ha2)).2; rw [← hd]; exact hadd2
              | some old =>
                obtain ⟨_, _, ha3⟩ := Library.bind_ok_inv ha2
                obtain ⟨a1', ha1', ha4⟩ := Library.bind_ok_inv ha3
                have hd := (Prod.mk.inj (Library.ok_inj ha4)).2
                obtain ⟨a1'', ha1'', hfspec⟩ := Library.ok_of_spec
                  (Flows.follow_spec dst0 old.destination flow.destination Effect.Kinds.same_ok)
                obtain rfl := Library.ok_inj (ha1''.symm.trans ha1')
                rw [← hd]
                rcases hfspec with rfl | rfl
                · exact hadd2
                · exact hsf_flow.2
          exact ⟨hsrc4, hdst4⟩
        have ⟨hp3_len, hp3_k⟩ := flows_write_addresses_v4_preserves p2 src dst ((b1, a1), p3)
          hawV4.1 hawV4.2 hwa
        obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
        obtain ⟨ver', _, h13⟩ := Library.bind_ok_inv h12
        have hp3_0 : p3.val[0]! = p.val[0]! :=
          (hp3_k 0 (Or.inl (by omega))).trans
            ((hp2_k 0 (by omega) (by omega)).trans (hqb_pres.2 0 (by omega)))
        have hp3_k_opt : ∀ k, 20 ≤ k → k < (p.val[0]!.val % 16) * 4 → p3.val[k]! = p.val[k]! := fun k hk1 hk2 =>
          (hp3_k k (Or.inr hk1)).trans
            ((hp2_k k (by omega) (by omega)).trans (hqb_pres.2 k (by omega)))
        by_cases hv6' : ver' = 6#u8
        · rw [ite_eq_left hv6'] at h13
          obtain ⟨p4, hp4, h14⟩ := Library.bind_ok_inv h13
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h14)
          have ⟨hp4_len, hp4_k⟩ := flows_amend_preserves p3 cs b1 a1 p4 hp4
          exact ⟨hp4_len.trans (hp3_len.trans (hp2_len.trans hqb_pres.1)),
            (hp4_k 0 (by omega) (by omega)).trans hp3_0,
            fun k hk1 hk2 => (hp4_k k (by omega) (by omega)).trans (hp3_k_opt k hk1 hk2)⟩
        · rw [ite_eq_right hv6'] at h13
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h13)
          exact ⟨hp3_len.trans (hp2_len.trans hqb_pres.1), hp3_0, hp3_k_opt⟩

end RouterProofs.Top
