import FictionetLayerTcp.Groups.seq_HALF
import Library

/-! # `arrive::acceptable`, the one place proofs read it

`arrive::acceptable next window sequence length` lifts `sequence` relative to
`next` via `seq::lift_seq`, then runs the four-case receive-window check of
RFC 9293 section 3.10.7.4, Table 6:

- `zero_closed`: zero-length segment on a closed window (`position = next`).
- `zero_open`: zero-length segment on an open window (`in_window`).
- `nonempty_closed`: nonempty segment on a closed window (`false`).
- `nonempty_open`: nonempty segment on an open window (`in_window` on the
  first or last octet).

`acceptable_effect` states a run as `AcceptableRun`. This is the only file
that unfolds `arrive.acceptable`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `arrive.acceptable` answers. -/
inductive AcceptableRun (next window : U64) (sequence : U32) (length : U64) : Bool → Prop
  /-- Zero-length segment on a zero window: acceptable iff `pos = next`. -/
  | zero_closed {pos : U64}
      (lift_ok : seq.lift_seq next sequence = ok pos)
      (len_zero : length = 0#u64) (wnd_zero : window = 0#u64) :
      AcceptableRun next window sequence length (decide (pos = next))
  /-- Zero-length segment on an open window: `seq.in_window`. -/
  | zero_open {pos : U64} {out : Bool}
      (lift_ok : seq.lift_seq next sequence = ok pos)
      (len_zero : length = 0#u64) (wnd_pos : window ≠ 0#u64)
      (in_win : seq.in_window next window pos = ok out) :
      AcceptableRun next window sequence length out
  /-- Nonempty segment on a zero window: not acceptable. -/
  | nonempty_closed {pos : U64}
      (lift_ok : seq.lift_seq next sequence = ok pos)
      (len_pos : length ≠ 0#u64) (wnd_zero : window = 0#u64) :
      AcceptableRun next window sequence length false
  /-- Nonempty segment on an open window: first or last octet in window. -/
  | nonempty_open {pos i i1 : U64} {b b1 : Bool}
      (lift_ok : seq.lift_seq next sequence = ok pos)
      (len_pos : length ≠ 0#u64) (wnd_pos : window ≠ 0#u64)
      (first_win : seq.in_window next window pos = ok b)
      (add_ok : pos + length = ok i) (sub_ok : i - 1#u64 = ok i1)
      (last_win : seq.in_window next window i1 = ok b1) :
      AcceptableRun next window sequence length (b || b1)

/-- Every run of `arrive.acceptable` produces the same answer. -/
theorem AcceptableRun.det {next window : U64} {sequence : U32} {length : U64} {o1 o2 : Bool}
    (r1 : AcceptableRun next window sequence length o1)
    (r2 : AcceptableRun next window sequence length o2) :
    o1 = o2 := by
  match r1 with
  | .zero_closed (lift_ok := hl1) (len_zero := hlen1) (wnd_zero := hw1) =>
    match r2 with
    | .zero_closed (lift_ok := hl2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2); rfl
    | .zero_open (wnd_pos := hwp) .. => exact absurd hw1 hwp
    | .nonempty_closed (len_pos := hlp) .. => exact absurd hlen1 hlp
    | .nonempty_open (len_pos := hlp) .. => exact absurd hlen1 hlp
  | .zero_open (lift_ok := hl1) (len_zero := hlen1) (wnd_pos := hwp1) (in_win := hiw1) =>
    match r2 with
    | .zero_closed (wnd_zero := hw2) .. => exact absurd hw2 hwp1
    | .zero_open (lift_ok := hl2) (in_win := hiw2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      exact Library.ok_inj (hiw1.symm.trans hiw2)
    | .nonempty_closed (len_pos := hlp) .. => exact absurd hlen1 hlp
    | .nonempty_open (len_pos := hlp) .. => exact absurd hlen1 hlp
  | .nonempty_closed (len_pos := hlp1) (wnd_zero := hw1) .. =>
    match r2 with
    | .zero_closed (len_zero := hlen2) .. => exact absurd hlen2 hlp1
    | .zero_open (len_zero := hlen2) .. => exact absurd hlen2 hlp1
    | .nonempty_closed .. => rfl
    | .nonempty_open (wnd_pos := hwp2) .. => exact absurd hw1 hwp2
  | .nonempty_open (lift_ok := hl1) (len_pos := hlp1) (wnd_pos := hwp1)
      (first_win := hfw1) (add_ok := ha1) (sub_ok := hs1) (last_win := hlw1) =>
    match r2 with
    | .zero_closed (len_zero := hlen2) .. => exact absurd hlen2 hlp1
    | .zero_open (len_zero := hlen2) .. => exact absurd hlen2 hlp1
    | .nonempty_closed (wnd_zero := hw2) .. => exact absurd hw2 hwp1
    | .nonempty_open (lift_ok := hl2) (first_win := hfw2) (add_ok := ha2) (sub_ok := hs2)
        (last_win := hlw2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hfw1.symm.trans hfw2)
      cases Library.ok_inj (ha1.symm.trans ha2)
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hlw1.symm.trans hlw2)
      rfl

/-- `arrive.acceptable` succeeds with `out` iff `AcceptableRun` holds. -/
theorem acceptable_effect (next window : U64) (sequence : U32) (length : U64) (out : Bool) :
    arrive.acceptable next window sequence length = ok out ↔
      AcceptableRun next window sequence length out := by
  constructor
  · intro h
    unfold arrive.acceptable at h
    obtain ⟨pos, hpos, h⟩ := Library.bind_ok_inv h
    by_cases hlen : length = 0#u64
    · simp only [hlen, ↓reduceIte] at h
      by_cases hw : window = 0#u64
      · simp only [hw, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .zero_closed hpos hlen hw
      · simp only [hw, ↓reduceIte] at h
        exact .zero_open hpos hlen hw h
    · simp only [hlen, ↓reduceIte] at h
      by_cases hw : window = 0#u64
      · simp only [hw, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .nonempty_closed hpos hlen hw
      · simp only [hw, ↓reduceIte] at h
        obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
        obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
        obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h
        obtain ⟨b1, hb1, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        exact .nonempty_open hpos hlen hw hb hi hi1 hb1
  · intro h
    unfold arrive.acceptable
    match h with
    | .zero_closed (lift_ok := hpos) (len_zero := hlen) (wnd_zero := hw) =>
      simp only [hpos, bind_ok, hlen, hw, ↓reduceIte]
    | .zero_open (lift_ok := hpos) (len_zero := hlen) (wnd_pos := hwp) (in_win := hiw) =>
      simp only [hpos, bind_ok, hlen, hwp, ↓reduceIte, hiw]
    | .nonempty_closed (lift_ok := hpos) (len_pos := hlp) (wnd_zero := hw) =>
      simp only [hpos, bind_ok, hlp, hw, ↓reduceIte]
    | .nonempty_open (lift_ok := hpos) (len_pos := hlp) (wnd_pos := hwp)
        (first_win := hfw) (add_ok := ha) (sub_ok := hs) (last_win := hlw) =>
      simp only [hpos, bind_ok, hlp, hwp, ↓reduceIte, hfw, ha, hs, hlw]

end TcpEffect
