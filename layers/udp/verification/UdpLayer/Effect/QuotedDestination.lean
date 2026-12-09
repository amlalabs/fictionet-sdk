import FictionetLayerUdp.Groups.quoted_destination_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `quoted_destination`, the one place proofs read it

`quoted_destination v4 h` reads the destination IP address from the quoted IP
header `h`: octets 16..20 for IPv4 (returning `none` when shorter than 20
octets) or octets 24..40 copied via `quoted_destination_loop` for IPv6
(returning `none` when shorter than 40 octets).

`quoted_destination_effect` states its run as `QuotedDestinationRun`, using
`Loop.LoopFold` for the IPv6 copy loop. This is the only file that unfolds
`quoted_destination` or `quoted_destination_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- One iteration of `quoted_destination_loop`: reads octet `24 + i` from `h`
and writes it into slot `i` of `a`. -/
inductive QuotedDestinationStep (h : Slice U8) :
    Usize → Std.Array U8 16#usize → Std.Array U8 16#usize → Prop
  | copy {i i1 : Usize} {b : U8} {a a1 : Std.Array U8 16#usize}
      (off : 24#usize + i = ok i1)
      (byte : Slice.index_usize h i1 = ok b)
      (upd : Std.Array.update a i b = ok a1) :
      QuotedDestinationStep h i a a1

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

/-- What a run of `quoted_destination` answers. -/
inductive QuotedDestinationRun :
    Bool → Slice U8 → Option fictionet_core.addresses.Address → Prop
  /-- IPv4 header shorter than 20 octets: returns `none`. -/
  | v4_short {h : Slice U8}
      (short : Slice.len h < 20#usize) :
      QuotedDestinationRun true h none
  /-- IPv4 header of at least 20 octets: reads octets 16..19. -/
  | v4_read {h : Slice U8} {b0 b1 b2 b3 : U8}
      (not_short : ¬ Slice.len h < 20#usize)
      (bytes : QuotedDestinationV4Bytes h b0 b1 b2 b3) :
      QuotedDestinationRun true h
        (some (.V4 (Std.Array.make 4#usize [b0, b1, b2, b3] (by simp))))
  /-- IPv6 header shorter than 40 octets: returns `none`. -/
  | v6_short {h : Slice U8}
      (short : Slice.len h < 40#usize) :
      QuotedDestinationRun false h none
  /-- IPv6 header of at least 40 octets: copies 16 octets via `quoted_destination_loop`. -/
  | v6_read {h : Slice U8} {a : Std.Array U8 16#usize}
      (not_short : ¬ Slice.len h < 40#usize)
      (loop_run : Loop.LoopFold 16#usize (QuotedDestinationStep h) 0#usize
        (Std.Array.repeat 16#usize 0#u8) a) :
      QuotedDestinationRun false h (some (.V6 a))

private theorem quoted_destination_step_of_run {h : Slice U8} {acc a1 r : Std.Array U8 16#usize}
    {i i1 : Usize}
    (hlt : i < 16#usize) (hi1 : i + 1#usize = ok i1)
    (st : QuotedDestinationStep h i acc a1) (hrest : quoted_destination_loop h a1 i1 = ok r) :
    quoted_destination_loop h acc i = ok r := by
  rw [quoted_destination_loop]
  simp only [hlt, ↓reduceIte]
  match st with
  | .copy (off := hoff) (byte := hb) (upd := ha1) =>
    rw [hoff, bind_ok, hb, bind_ok, ha1, bind_ok, hi1, bind_ok]
    exact hrest

private theorem quoted_destination_loop_iff (h : Slice U8) :
    ∀ i a r, quoted_destination_loop h a i = ok r ↔
      Loop.LoopFold 16#usize (QuotedDestinationStep h) i a r :=
  Loop.loopFold_iff (quoted_destination_loop h) 16#usize (QuotedDestinationStep h)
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
        exact ⟨a1, .copy hoff hb ha1, hrest⟩
      · intro hstep
        exact hstep.elim fun _ h1 => quoted_destination_step_of_run hlt' hi1 h1.1 h1.2)

theorem quoted_destination_loop_of_run {h : Slice U8} {a out : Std.Array U8 16#usize} {i : Usize}
    (run : Loop.LoopFold 16#usize (QuotedDestinationStep h) i a out) :
    quoted_destination_loop h a i = ok out :=
  (quoted_destination_loop_iff h i a out).mpr run

theorem quoted_destination_to_run {v4 : Bool} {h : Slice U8}
    {out : Option fictionet_core.addresses.Address}
    (hr : quoted_destination v4 h = ok out) :
    QuotedDestinationRun v4 h out := by
  unfold quoted_destination at hr
  cases v4 with
  | true =>
    simp only [↓reduceIte] at hr
    by_cases hlt : Slice.len h < 20#usize
    · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hr
      subst hr
      exact .v4_short hlt
    · simp only [hlt, ↓reduceIte] at hr
      obtain ⟨b0, h16, h1⟩ := Library.bind_ok_inv hr
      obtain ⟨b1, h17, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨b2, h18, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨b3, h19, hret⟩ := Library.bind_ok_inv h3
      cases Library.ok_inj hret
      exact .v4_read hlt { at16 := h16, at17 := h17, at18 := h18, at19 := h19 }
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hlt : Slice.len h < 40#usize
    · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hr
      subst hr
      exact .v6_short hlt
    · simp only [hlt, ↓reduceIte] at hr
      obtain ⟨a1, hloop, hret⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hret
      exact .v6_read hlt
        ((quoted_destination_loop_iff h 0#usize (Std.Array.repeat 16#usize 0#u8) a1).mp hloop)

theorem quoted_destination_of_run {v4 : Bool} {h : Slice U8}
    {out : Option fictionet_core.addresses.Address}
    (run : QuotedDestinationRun v4 h out) :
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
      QuotedDestinationRun v4 h out :=
  ⟨quoted_destination_to_run, quoted_destination_of_run⟩

end UdpEffect
