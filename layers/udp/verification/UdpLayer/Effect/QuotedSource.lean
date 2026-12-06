import FictionetLayerUdp.Groups.quoted_source_loop
import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `quoted_source`, the one place proofs read it

`quoted_source v4 h` reads the source IP address from the quoted IP header `h`:
octets 12..16 for IPv4 (returning `none` when shorter than 20 octets) or octets
8..24 copied via `quoted_source_loop` for IPv6 (returning `none` when shorter
than 40 octets).

`quoted_source_effect` states its run as `QuotedSourceRun`, using
`Loop.LoopFoldSteps` for the IPv6 copy loop and summing the call step with the
loop's steps. This is the only file that unfolds `quoted_source` or
`quoted_source_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- One iteration of `quoted_source_loop`: reads octet `8 + i` from `h` and
writes it into slot `i` of `a`. -/
inductive QuotedSourceStep (h : Slice U8) :
    Usize → Std.Array U8 16#usize → Std.Array U8 16#usize → Nat → Prop
  | copy {i i1 : Usize} {b : U8} {a a1 : Std.Array U8 16#usize}
      (off : 8#usize + i = ok i1)
      (byte : Slice.index_usize h i1 = ok b)
      (upd : Std.Array.update a i b = ok a1) :
      QuotedSourceStep h i a a1 0

/-- The four IPv4 source address octets read from a quoted IPv4 header `h`. -/
structure QuotedSourceV4Bytes (h : Slice U8) (b0 b1 b2 b3 : U8) : Prop where
  /-- Octet 12. -/
  at12 : Slice.index_usize h 12#usize = ok b0
  /-- Octet 13. -/
  at13 : Slice.index_usize h 13#usize = ok b1
  /-- Octet 14. -/
  at14 : Slice.index_usize h 14#usize = ok b2
  /-- Octet 15. -/
  at15 : Slice.index_usize h 15#usize = ok b3

/-- What a run of `quoted_source` answers and the steps it takes. -/
inductive QuotedSourceRun :
    Bool → Slice U8 → Option fictionet_core.addresses.Address → Nat → Prop
  /-- IPv4 header shorter than 20 octets: returns `none`. -/
  | v4_short {h : Slice U8}
      (short : Slice.len h < 20#usize) :
      QuotedSourceRun true h none 1
  /-- IPv4 header of at least 20 octets: reads octets 12..15. -/
  | v4_read {h : Slice U8} {b0 b1 b2 b3 : U8}
      (not_short : ¬ Slice.len h < 20#usize)
      (bytes : QuotedSourceV4Bytes h b0 b1 b2 b3) :
      QuotedSourceRun true h
        (some (.V4 (Std.Array.make 4#usize [b0, b1, b2, b3] (by simp)))) 1
  /-- IPv6 header shorter than 40 octets: returns `none`. -/
  | v6_short {h : Slice U8}
      (short : Slice.len h < 40#usize) :
      QuotedSourceRun false h none 1
  /-- IPv6 header of at least 40 octets: copies 16 octets via `quoted_source_loop`. -/
  | v6_read {h : Slice U8} {a : Std.Array U8 16#usize} {w_loop : Nat}
      (not_short : ¬ Slice.len h < 40#usize)
      (loop_run : Loop.LoopFoldSteps 16#usize (QuotedSourceStep h) 0#usize
        (Std.Array.repeat 16#usize 0#u8) a w_loop) :
      QuotedSourceRun false h (some (.V6 a)) (1 + w_loop)

private theorem quoted_source_step_det {h : Slice U8} {i : Usize}
    {a a1 a2 : Std.Array U8 16#usize} {w1 w2 : Nat}
    (s1 : QuotedSourceStep h i a a1 w1) (s2 : QuotedSourceStep h i a a2 w2) :
    a1 = a2 ∧ w1 = w2 := by
  match s1 with
  | .copy (off := hoff1) (byte := hb1) (upd := hu1) =>
    match s2 with
    | .copy (off := hoff2) (byte := hb2) (upd := hu2) =>
      cases Library.ok_inj (hoff1.symm.trans hoff2)
      cases Library.ok_inj (hb1.symm.trans hb2)
      cases Library.ok_inj (hu1.symm.trans hu2)
      exact ⟨rfl, rfl⟩

/-- Every run of `quoted_source` produces the same result and step count. -/
theorem QuotedSourceRun.det {v4 : Bool} {h : Slice U8}
    {o1 o2 : Option fictionet_core.addresses.Address} {s1 s2 : Nat}
    (r1 : QuotedSourceRun v4 h o1 s1) (r2 : QuotedSourceRun v4 h o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .v4_short (short := hs1) =>
    match r2 with
    | .v4_short .. => exact ⟨rfl, rfl⟩
    | .v4_read (not_short := hns2) .. => exact absurd hs1 hns2
  | .v4_read (not_short := hns1) (bytes := hb1) =>
    match r2 with
    | .v4_short (short := hs2) => exact absurd hs2 hns1
    | .v4_read (bytes := hb2) .. =>
      cases Library.ok_inj (hb1.at12.symm.trans hb2.at12)
      cases Library.ok_inj (hb1.at13.symm.trans hb2.at13)
      cases Library.ok_inj (hb1.at14.symm.trans hb2.at14)
      cases Library.ok_inj (hb1.at15.symm.trans hb2.at15)
      exact ⟨rfl, rfl⟩
  | .v6_short (short := hs1) =>
    match r2 with
    | .v6_short .. => exact ⟨rfl, rfl⟩
    | .v6_read (not_short := hns2) .. => exact absurd hs1 hns2
  | .v6_read (not_short := hns1) (loop_run := hl1) =>
    match r2 with
    | .v6_short (short := hs2) => exact absurd hs2 hns1
    | .v6_read (loop_run := hl2) .. =>
      obtain ⟨rfl, rfl⟩ := Loop.LoopFoldSteps.det hl1 hl2
        (fun _ _ _ _ _ _ st1 st2 => quoted_source_step_det st1 st2)
      exact ⟨rfl, rfl⟩

/-- Exact step count of `quoted_source` from its inputs. -/
noncomputable def quotedSourceSteps (v4 : Bool) (h : Slice U8) : Nat :=
  open Classical in
  if hex : ∃ out w, QuotedSourceRun v4 h out w then hex.choose_spec.choose else 0

private theorem quoted_source_step_of_run {h : Slice U8} {acc a1 r : Std.Array U8 16#usize}
    {i i1 : Usize} {w : Nat}
    (hlt : i < 16#usize) (hi1 : i + 1#usize = ok i1)
    (st : QuotedSourceStep h i acc a1 w) (hrest : quoted_source_loop h a1 i1 = ok r) :
    quoted_source_loop h acc i = ok r := by
  rw [quoted_source_loop]
  simp only [hlt, ↓reduceIte]
  match st with
  | .copy (off := hoff) (byte := hb) (upd := ha1) =>
    rw [hoff, bind_ok, hb, bind_ok, ha1, bind_ok, hi1, bind_ok]
    exact hrest

private theorem quoted_source_loop_iff (h : Slice U8) :
    ∀ i a r, quoted_source_loop h a i = ok r ↔
      ∃ w, Loop.LoopFoldSteps 16#usize (QuotedSourceStep h) i a r w :=
  Loop.loopFoldSteps_iff (quoted_source_loop h) 16#usize (QuotedSourceStep h)
    (fun acc i r hge => by
      have hlt : ¬ i < 16#usize := by scalar_tac
      rw [quoted_source_loop]
      simp only [hlt, ↓reduceIte, Result.ok.injEq]
      exact eq_comm)
    (fun acc i i1 r hlt hi1 => by
      have hlt' : i < 16#usize := by scalar_tac
      constructor
      · intro hr
        rw [quoted_source_loop] at hr
        simp only [hlt', ↓reduceIte] at hr
        obtain ⟨off1, hoff, h1⟩ := Library.bind_ok_inv hr
        obtain ⟨b, hb, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨a1, ha1, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨i3, hi3, hrest⟩ := Library.bind_ok_inv h3
        cases Library.ok_inj (hi1.symm.trans hi3)
        exact ⟨a1, ⟨0, .copy hoff hb ha1⟩, hrest⟩
      · intro hstep
        exact hstep.elim fun a1 h1 =>
          h1.1.elim fun _ st =>
            quoted_source_step_of_run hlt' hi1 st h1.2)

theorem quoted_source_loop_of_run {h : Slice U8} {a out : Std.Array U8 16#usize} {i : Usize}
    {w : Nat} (run : Loop.LoopFoldSteps 16#usize (QuotedSourceStep h) i a out w) :
    quoted_source_loop h a i = ok out :=
  (quoted_source_loop_iff h i a out).mpr ⟨w, run⟩

theorem quoted_source_to_run {v4 : Bool} {h : Slice U8}
    {out : Option fictionet_core.addresses.Address}
    (hr : quoted_source v4 h = ok out) :
    QuotedSourceRun v4 h out (quotedSourceSteps v4 h) := by
  have hrun : ∃ w, QuotedSourceRun v4 h out w := by
    unfold quoted_source at hr
    cases v4 with
    | true =>
      simp only [↓reduceIte] at hr
      by_cases hlt : Slice.len h < 20#usize
      · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hr
        subst hr
        exact ⟨1, .v4_short hlt⟩
      · simp only [hlt, ↓reduceIte] at hr
        obtain ⟨b0, h12, h1⟩ := Library.bind_ok_inv hr
        obtain ⟨b1, h13, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b2, h14, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨b3, h15, hret⟩ := Library.bind_ok_inv h3
        cases Library.ok_inj hret
        exact ⟨1, .v4_read hlt { at12 := h12, at13 := h13, at14 := h14, at15 := h15 }⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      by_cases hlt : Slice.len h < 40#usize
      · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hr
        subst hr
        exact ⟨1, .v6_short hlt⟩
      · simp only [hlt, ↓reduceIte] at hr
        obtain ⟨a1, hloop, hret⟩ := Library.bind_ok_inv hr
        cases Library.ok_inj hret
        obtain ⟨w_loop, hloop_run⟩ :=
          (quoted_source_loop_iff h 0#usize (Std.Array.repeat 16#usize 0#u8) a1).mp hloop
        exact ⟨1 + w_loop, .v6_read hlt hloop_run⟩
  obtain ⟨w, run⟩ := hrun
  have hst : quotedSourceSteps v4 h = w := by
    unfold quotedSourceSteps
    have hex : ∃ o s, QuotedSourceRun v4 h o s := ⟨out, w, run⟩
    rw [dite_eq_left hex]
    exact (QuotedSourceRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem quoted_source_of_run {v4 : Bool} {h : Slice U8}
    {out : Option fictionet_core.addresses.Address} {steps : Nat}
    (run : QuotedSourceRun v4 h out steps) :
    quoted_source v4 h = ok out := by
  unfold quoted_source
  match run with
  | .v4_short (short := hlt) =>
    simp only [↓reduceIte, hlt]
  | .v4_read (not_short := hlt) (bytes := hb) =>
    simp only [↓reduceIte, hlt, hb.at12, bind_ok, hb.at13, hb.at14, hb.at15]
  | .v6_short (short := hlt) =>
    simp only [Bool.false_eq_true, ↓reduceIte, hlt]
  | .v6_read (not_short := hlt) (loop_run := hloop) =>
    simp only [Bool.false_eq_true, ↓reduceIte, hlt, quoted_source_loop_of_run hloop, bind_ok]

/-- `quoted_source` returns `out` if and only if a `QuotedSourceRun` yields `out`. -/
theorem quoted_source_effect (v4 : Bool) (h : Slice U8)
    (out : Option fictionet_core.addresses.Address) :
    quoted_source v4 h = ok out ↔ QuotedSourceRun v4 h out (quotedSourceSteps v4 h) :=
  ⟨quoted_source_to_run, quoted_source_of_run⟩

end UdpEffect
