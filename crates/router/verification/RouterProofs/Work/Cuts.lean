import FictionetRouterCounted.cuts_piece
import FictionetRouterCounted.cuts_seal
import FictionetRouterCounted.cuts_blank_options_loop
import FictionetRouterCounted.cuts_write
import CodecWork.Blocks
import RouterProofs.Effect.Cuts.Piece
import RouterProofs.Effect.Cuts.Seal
import RouterProofs.Effect.Cuts.BlankOptions
import RouterProofs.Effect.Cuts.Write

/-! # Counted step bounds for `cuts`

Step bounds for `cuts::piece`, `cuts::seal`, `cuts::blank_options`, and
`cuts::write`, plus combined totality-and-bound corollaries. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_router.Counted

theorem cuts.seal.work (header : Slice Std.U8) :
    Bounded (cuts.seal header) (header.length / 2 + 150) := by
  unfold cuts.seal
  bound_done

/-- Progress of `options::end_of` on counted runs, obtained from `EndOfProgress`. -/
def EndOfRunProgress (bound : Nat) : Prop :=
  ∀ (header : Slice U8) (at_ end_ : Usize) (c : Nat),
    header.length ≤ bound → at_.val < header.length →
    (options.end_of header at_).run = ok (end_, c) →
    at_.val < end_.val ∧ end_.val ≤ header.length

theorem endOfRunProgress_of_spec {bound : Nat} (hend : RouterProofs.Cuts.EndOfProgress bound) :
    EndOfRunProgress bound := by
  intro header at_ end_ c hbound hlt hrun
  have hdown := (options.end_of.erase header at_ end_).2 ⟨c, hrun⟩
  obtain ⟨e, he, hgt, hle⟩ := hend header at_ hbound hlt
  rw [he, ok.injEq] at hdown
  subst hdown
  exact ⟨hgt, hle⟩

theorem cuts.blank_options_loop.work {bound : Nat} (hend : EndOfRunProgress bound)
    (header : Slice Std.U8) (at_ : Std.Usize) (hbound : header.length ≤ bound) :
    Bounded (cuts.blank_options_loop header at_)
      (4 * (header.length - at_.val)) := by
  generalize hk : header.length - at_.val = k
  induction k using Nat.strong_induction_on generalizing header at_ with
  | _ k ih =>
    have IH : ∀ (h : Slice Std.U8) (a : Std.Usize),
        h.length - a.val < k → h.length ≤ bound →
        Bounded (cuts.blank_options_loop h a) (4 * (h.length - a.val)) :=
      fun h a hlt hb => ih _ hlt h a hb rfl
    clear ih
    rw [cuts.blank_options_loop]
    bound_ite
    · rename_i hlt
      have hlt' : at_.val < header.length := by scalar_tac
      have hprog : ∀ (end_ : Std.Usize) (c : Nat),
          (options.end_of header at_).run = ok (end_, c) →
          at_.val < end_.val ∧ end_.val ≤ header.length :=
        fun end_ c hrun => hend header at_ end_ c hbound hlt' hrun
      bound_done
    · bound_done

theorem cuts.blank_options.work {bound : Nat} (hend : EndOfRunProgress bound)
    (header : Slice Std.U8) (hbound : header.length ≤ bound) :
    Bounded (cuts.blank_options header)
      (4 * (header.length - 20) + 1) := by
  have hloop := cuts.blank_options_loop.work hend header 20#usize hbound
  unfold cuts.blank_options
  bound_done

private theorem blank_options_loop_len_of_ok :
    ∀ (header : Slice Std.U8) (at_ : Std.Usize),
      OkThen (fictionet_router.cuts.blank_options_loop header at_)
        (fun out => out.length = header.length) := by
  apply fictionet_router.cuts.blank_options_loop.fixpoint_induct
    (motive := fun f => ∀ header at_, OkThen (f header at_) (fun out => out.length = header.length))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro recF recIh header at_
    rw [Counted.okThen_iff]
    intro out hout
    by_cases hlt : at_ < Slice.len header
    · simp only [hlt, ↓reduceIte] at hout
      obtain ⟨end_, _, hout⟩ := bind_ok_inv hout
      obtain ⟨i1, _, hout⟩ := bind_ok_inv hout
      simp only [Std.lift, bind_ok] at hout
      by_cases hb : (i1 != 0#u8) && ((i1 &&& 128#u8) = 0#u8)
      · simp only [hb, ↓reduceIte] at hout
        obtain ⟨⟨s, back⟩, hidx, hout⟩ := bind_ok_inv hout
        obtain ⟨s1, _, hout⟩ := bind_ok_inv hout
        have hrec := (Counted.okThen_iff _ _).mp (recIh (back s1) end_) out hout
        have hback := (Counted.len_index_mut_range hidx).2.2 s1
        omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hout
        exact (Counted.okThen_iff _ _).mp (recIh header end_) out hout
    · simp only [hlt, ↓reduceIte, ok.injEq] at hout
      subst hout; rfl

private theorem blank_options_len (header out : Slice Std.U8) (c : Nat)
    (hrun : (cuts.blank_options header).run = ok (out, c)) : out.length = header.length :=
  (Counted.okThen_iff _ _).mp (blank_options_loop_len_of_ok header 20#usize) out
    ((cuts.blank_options.erase header out).2 ⟨c, hrun⟩)

theorem cuts.write.work {bound : Nat} (hend : EndOfRunProgress bound)
    (octets : Slice Std.U8) (piece : cuts.Piece) (out : Slice Std.U8)
    (hbound : piece.header.val ≤ bound) :
    Bounded (cuts.write octets piece out)
      (out.length + 4 * (piece.header.val - 20) + piece.header.val / 2 + 165) := by
  unfold cuts.write
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_lift fun p0 hp0 => ?_
  obtain ⟨s, back0⟩ := p0
  obtain ⟨hs_len, hhdr_le, hback0⟩ := Counted.len_index_mut_range_to hp0
  dsimp only at hs_len hhdr_le
  refine Bounded.bind_lift fun s1 _ => ?_
  refine Bounded.bind_sub (Bounded.copy_from_slice_dst core.marker.CopyU8 s s1) (fun s2 _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun p1 hp1 => ?_
  obtain ⟨s3, _⟩ := p1
  obtain ⟨hs3_len, _⟩ := Counted.len_index_mut_range_from hp1
  dsimp only at hs3_len
  have hout1 : (back0 s2).length = out.length := hback0 s2
  refine Bounded.bind_lift fun _ _ => ?_
  refine Bounded.bind_lift fun s4 _ => ?_
  refine Bounded.bind_sub (Bounded.copy_from_slice_dst core.marker.CopyU8 s3 s4) (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun sent _ => ?_
  refine Bounded.ite_same (fun _ => Bounded.pure_le _ _) (fun _ => ?_)
  refine Bounded.bind_lift fun p2 hp2 => ?_
  obtain ⟨header, _⟩ := p2
  obtain ⟨hh_len, _, _⟩ := Counted.len_index_mut_range_to hp2
  dsimp only at hh_len
  have hblank : Bounded (if sent > 0#usize then cuts.blank_options header else C.pure header)
      (4 * (piece.header.val - 20) + 1) :=
    Bounded.ite_same
      (fun _ => (cuts.blank_options.work hend header (by omega)).mono (by omega))
      (fun _ => Bounded.pure_le _ _)
  refine Bounded.bind_sub hblank (fun header1 c1 h1 => ?_) (by omega)
  have hh1_len : header1.length = piece.header.val := by
    by_cases hgt : sent > 0#usize
    · rw [ite_eq_left hgt] at h1
      exact (blank_options_len header header1 c1 h1).trans hh_len
    · rw [ite_eq_right hgt] at h1
      rw [(run_pure_value_ok h1).1]; exact hh_len
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind_lift fun _ _ => ?_
  refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.pure _) (fun _ => Bounded.pure _))
    (fun _ _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun p3 hp3 => ?_
  obtain ⟨s6, back3⟩ := p3
  obtain ⟨hs6_len, _, hback3⟩ := Counted.len_index_mut_range hp3
  dsimp only at hs6_len
  have hs6_eq : s6.length = 2 := by scalar_tac
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun s7 _ => ?_
  refine Bounded.bind_sub (Bounded.copy_from_slice_dst core.marker.CopyU8 s6 s7) (fun s8 _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun p4 hp4 => ?_
  obtain ⟨s9, back4⟩ := p4
  obtain ⟨hs9_len, _, hback4⟩ := Counted.len_index_mut_range hp4
  dsimp only at hs9_len
  have hs9_eq : s9.length = 2 := by scalar_tac
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun s10 _ => ?_
  refine Bounded.bind_sub (Bounded.copy_from_slice_dst core.marker.CopyU8 s9 s10) (fun s11 _ _ => ?_) (by omega)
  have hh3_len : (back4 s11).length = piece.header.val :=
    (hback4 s11).trans ((hback3 s8).trans hh1_len)
  refine Bounded.bind_sub (cuts.seal.work (back4 s11)) (fun _ _ _ => Bounded.pure_le _ _) ?_
  rw [hh3_len]; omega

end fictionet_router.Counted

namespace RouterProofs.Cuts

open fictionet_router.Counted

theorem seal_answers (header : Slice U8) (h12 : 12 ≤ header.length) :
    ∃ out c, (cuts.seal header).run = ok (out, c) ∧ out.length = header.length ∧
      c ≤ header.length / 2 + 150 := by
  obtain ⟨out, hout, hlen⟩ := seal_ok header h12
  obtain ⟨c, hrun⟩ := (cuts.seal.erase header out).1 hout
  exact ⟨out, c, hrun, hlen, (cuts.seal.work header).run_le hrun⟩

theorem piece_answers (octets : Slice U8) (sent : Usize) (mtu : U32)
    (h0 : 0 < octets.length)
    (hlen : octets.val[0]!.val / 16 = 4 →
      ∃ hl, fictionet_router.header.ipv4_header_len octets = ok hl ∧ hl.val + sent.val ≤ octets.length)
    (hnon4 : octets.val[0]!.val / 16 ≠ 4 → sent.val ≤ octets.length) :
    ∃ p c, (cuts.piece octets sent mtu).run = ok (p, c) ∧
      PiecePost octets sent mtu p ∧ c ≤ cuts.piece.cost := by
  obtain ⟨p, hp, hpost⟩ := piece_ok octets sent mtu h0 hlen hnon4
  obtain ⟨c, hrun⟩ := (cuts.piece.erase octets sent mtu p).1 hp
  exact ⟨p, c, hrun, hpost, (cuts.piece.bounded octets sent mtu).run_le hrun⟩

theorem write_answers {bound : Nat} (hend : EndOfProgress bound)
    (octets : Slice U8) (piece : fictionet_router.cuts.Piece) (out : Slice U8)
    (hpre : WritePre bound octets piece out)
    (hbound : piece.header.val ≤ bound) :
    ∃ res c, (cuts.write octets piece out).run = ok (res, c) ∧
      res.length = out.length ∧
      c ≤ out.length + 4 * (piece.header.val - 20) + piece.header.val / 2 + 165 := by
  obtain ⟨res, hres, hlen⟩ := write_ok hend octets piece out hpre
  obtain ⟨c, hrun⟩ := (cuts.write.erase octets piece out res).1 hres
  exact ⟨res, c, hrun, hlen,
    (cuts.write.work (endOfRunProgress_of_spec hend) octets piece out hbound).run_le hrun⟩

end RouterProofs.Cuts
