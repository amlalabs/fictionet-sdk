import FictionetLayerUdp.Groups.quoted_destination_loop
import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `quoted_destination`, the one place proofs read it

`quoted_destination v4 h` reads the destination IP address from the quoted IP
header `h`: octets 16..20 for IPv4 (returning `none` when shorter than 20
octets) or octets 24..40 copied via `quoted_destination_loop` for IPv6
(returning `none` when shorter than 40 octets).

`quoted_destination_effect` states its run as `QuotedDestinationRun`, using
`Loop.LoopFoldSteps` for the IPv6 copy loop and summing the call step with the
loop's steps. This is the only file that unfolds `quoted_destination` or
`quoted_destination_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- One iteration of `quoted_destination_loop`: reads octet `24 + i` from `h`
and writes it into slot `i` of `a`. -/
inductive QuotedDestinationStep (h : Slice U8) :
    Usize → Std.Array U8 16#usize → Std.Array U8 16#usize → Nat → Prop
  | copy {i i1 : Usize} {b : U8} {a a1 : Std.Array U8 16#usize}
      (off : 24#usize + i = ok i1)
      (byte : Slice.index_usize h i1 = ok b)
      (upd : Std.Array.update a i b = ok a1) :
      QuotedDestinationStep h i a a1 0

/-- The four IPv4 destination address octets read from a quoted IPv4 header `h`. -/
structure QuotedDestinationV4Bytes (h : Slice U8) (b0 b1 b2 b3 : U8) : Prop where
  /-- Octet 16. -/
  at16 : Slice.index_usize h 16#usize = ok b0
  /-- Octet 17. -/
  at17 : Slice.index_usize h 17#usize = ok b1
  /-- Octet 18. -/
  at18 : Slice.index_usize h 18#usize = ok b2
  /-- Octet 19. -/
  at19 : Slice.index_usize h 19#usize = ok b3

/-- What a run of `quoted_destination` answers and the steps it takes. -/
inductive QuotedDestinationRun :
    Bool → Slice U8 → Option fictionet_core.addresses.Address → Nat → Prop
  /-- IPv4 header shorter than 20 octets: returns `none`. -/
  | v4_short {h : Slice U8}
      (short : Slice.len h < 20#usize) :
      QuotedDestinationRun true h none 1
  /-- IPv4 header of at least 20 octets: reads octets 16..19. -/
  | v4_read {h : Slice U8} {b0 b1 b2 b3 : U8}
      (not_short : ¬ Slice.len h < 20#usize)
      (bytes : QuotedDestinationV4Bytes h b0 b1 b2 b3) :
      QuotedDestinationRun true h
        (some (.V4 (Std.Array.make 4#usize [b0, b1, b2, b3] (by simp)))) 1
  /-- IPv6 header shorter than 40 octets: returns `none`. -/
  | v6_short {h : Slice U8}
      (short : Slice.len h < 40#usize) :
      QuotedDestinationRun false h none 1
  /-- IPv6 header of at least 40 octets: copies 16 octets via `quoted_destination_loop`. -/
  | v6_read {h : Slice U8} {a : Std.Array U8 16#usize} {w_loop : Nat}
      (not_short : ¬ Slice.len h < 40#usize)
      (loop_run : Loop.LoopFoldSteps 16#usize (QuotedDestinationStep h) 0#usize
        (Std.Array.repeat 16#usize 0#u8) a w_loop) :
      QuotedDestinationRun false h (some (.V6 a)) (1 + w_loop)

private theorem quoted_destination_step_det {h : Slice U8} {i : Usize}
    {a a1 a2 : Std.Array U8 16#usize} {w1 w2 : Nat}
    (s1 : QuotedDestinationStep h i a a1 w1) (s2 : QuotedDestinationStep h i a a2 w2) :
    a1 = a2 ∧ w1 = w2 := by
  match s1 with
  | .copy (off := hoff1) (byte := hb1) (upd := hu1) =>
    match s2 with
    | .copy (off := hoff2) (byte := hb2) (upd := hu2) =>
      cases Library.ok_inj (hoff1.symm.trans hoff2)
      cases Library.ok_inj (hb1.symm.trans hb2)
      cases Library.ok_inj (hu1.symm.trans hu2)
      exact ⟨rfl, rfl⟩

/-- Every run of `quoted_destination` produces the same result and step count. -/
theorem QuotedDestinationRun.det {v4 : Bool} {h : Slice U8}
    {o1 o2 : Option fictionet_core.addresses.Address} {s1 s2 : Nat}
    (r1 : QuotedDestinationRun v4 h o1 s1) (r2 : QuotedDestinationRun v4 h o2 s2) :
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
      cases Library.ok_inj (hb1.at16.symm.trans hb2.at16)
      cases Library.ok_inj (hb1.at17.symm.trans hb2.at17)
      cases Library.ok_inj (hb1.at18.symm.trans hb2.at18)
      cases Library.ok_inj (hb1.at19.symm.trans hb2.at19)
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
        (fun _ _ _ _ _ _ st1 st2 => quoted_destination_step_det st1 st2)
      exact ⟨rfl, rfl⟩

/-- Exact step count of `quoted_destination` from its inputs. -/
noncomputable def quotedDestinationSteps (v4 : Bool) (h : Slice U8) : Nat :=
  open Classical in
  if hex : ∃ out w, QuotedDestinationRun v4 h out w then hex.choose_spec.choose else 0

private theorem quoted_destination_step_of_run {h : Slice U8} {acc a1 r : Std.Array U8 16#usize}
    {i i1 : Usize} {w : Nat}
    (hlt : i < 16#usize) (hi1 : i + 1#usize = ok i1)
    (st : QuotedDestinationStep h i acc a1 w) (hrest : quoted_destination_loop h a1 i1 = ok r) :
    quoted_destination_loop h acc i = ok r := by
  rw [quoted_destination_loop]
  simp only [hlt, ↓reduceIte]
  match st with
  | .copy (off := hoff) (byte := hb) (upd := ha1) =>
    rw [hoff, bind_ok, hb, bind_ok, ha1, bind_ok, hi1, bind_ok]
    exact hrest

private theorem quoted_destination_loop_iff (h : Slice U8) :
    ∀ i a r, quoted_destination_loop h a i = ok r ↔
      ∃ w, Loop.LoopFoldSteps 16#usize (QuotedDestinationStep h) i a r w :=
  Loop.loopFoldSteps_iff (quoted_destination_loop h) 16#usize (QuotedDestinationStep h)
    (fun acc i r hge => by
      have hlt : ¬ i < 16#usize := by scalar_tac
      rw [quoted_destination_loop]
      simp only [hlt, ↓reduceIte, Result.ok.injEq]
      exact eq_comm)
    (fun acc i i1 r hlt hi1 => by
      have hlt' : i < 16#usize := by scalar_tac
      constructor
      · intro hr
        rw [quoted_destination_loop] at hr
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
            quoted_destination_step_of_run hlt' hi1 st h1.2)

theorem quoted_destination_loop_of_run {h : Slice U8} {a out : Std.Array U8 16#usize} {i : Usize}
    {w : Nat} (run : Loop.LoopFoldSteps 16#usize (QuotedDestinationStep h) i a out w) :
    quoted_destination_loop h a i = ok out :=
  (quoted_destination_loop_iff h i a out).mpr ⟨w, run⟩

theorem quoted_destination_to_run {v4 : Bool} {h : Slice U8}
    {out : Option fictionet_core.addresses.Address}
    (hr : quoted_destination v4 h = ok out) :
    QuotedDestinationRun v4 h out (quotedDestinationSteps v4 h) := by
  have hrun : ∃ w, QuotedDestinationRun v4 h out w := by
    unfold quoted_destination at hr
    cases v4 with
    | true =>
      simp only [↓reduceIte] at hr
      by_cases hlt : Slice.len h < 20#usize
      · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hr
        subst hr
        exact ⟨1, .v4_short hlt⟩
      · simp only [hlt, ↓reduceIte] at hr
        obtain ⟨b0, h16, h1⟩ := Library.bind_ok_inv hr
        obtain ⟨b1, h17, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b2, h18, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨b3, h19, hret⟩ := Library.bind_ok_inv h3
        cases Library.ok_inj hret
        exact ⟨1, .v4_read hlt { at16 := h16, at17 := h17, at18 := h18, at19 := h19 }⟩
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
          (quoted_destination_loop_iff h 0#usize (Std.Array.repeat 16#usize 0#u8) a1).mp hloop
        exact ⟨1 + w_loop, .v6_read hlt hloop_run⟩
  obtain ⟨w, run⟩ := hrun
  have hst : quotedDestinationSteps v4 h = w := by
    unfold quotedDestinationSteps
    have hex : ∃ o s, QuotedDestinationRun v4 h o s := ⟨out, w, run⟩
    rw [dite_eq_left hex]
    exact (QuotedDestinationRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem quoted_destination_of_run {v4 : Bool} {h : Slice U8}
    {out : Option fictionet_core.addresses.Address} {steps : Nat}
    (run : QuotedDestinationRun v4 h out steps) :
    quoted_destination v4 h = ok out := by
  unfold quoted_destination
  match run with
  | .v4_short (short := hlt) =>
    simp only [↓reduceIte, hlt]
  | .v4_read (not_short := hlt) (bytes := hb) =>
    simp only [↓reduceIte, hlt, hb.at16, bind_ok, hb.at17, hb.at18, hb.at19]
  | .v6_short (short := hlt) =>
    simp only [Bool.false_eq_true, ↓reduceIte, hlt]
  | .v6_read (not_short := hlt) (loop_run := hloop) =>
    simp only [Bool.false_eq_true, ↓reduceIte, hlt, quoted_destination_loop_of_run hloop, bind_ok]

/-- `quoted_destination` returns `out` if and only if a `QuotedDestinationRun` yields `out`. -/
theorem quoted_destination_effect (v4 : Bool) (h : Slice U8)
    (out : Option fictionet_core.addresses.Address) :
    quoted_destination v4 h = ok out ↔
      QuotedDestinationRun v4 h out (quotedDestinationSteps v4 h) :=
  ⟨quoted_destination_to_run, quoted_destination_of_run⟩

end UdpEffect
