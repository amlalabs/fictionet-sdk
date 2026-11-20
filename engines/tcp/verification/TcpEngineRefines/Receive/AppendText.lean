import TcpEngineRefines.Receive.RetainText

/-! # `append_text`: the in-order fast path on a segment's text

RFC 9293 section 3.10.7.4, steps six and seven, with nothing held: the
octets of `[low, high)`, at most `budget` of them, go straight to the
ready text. A segment's text is one range, so `append_text` makes one call
of `Window::append` (`append_refines`). `append_text_spec`: the ready text
grows by the `count` octets of the segment's text from `low - first`, the
next position moves by `count`, and nothing is held.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The `c` octets of `a ++ b` from `k`, cut where `a` ends. -/
theorem drop_take_append {α : Type} (a b : List α) (k c : Nat) :
    ((a ++ b).drop k).take c =
      (a.drop k).take (min c (a.length - k)) ++
        (b.drop (k - a.length)).take (c - min c (a.length - k)) := by
  rw [List.drop_append, List.take_append, List.length_drop]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro n h1 h2; simp
  · congr 1; omega

/-- A translated pair bind (`let (x, y) ← m`) on a known result. -/
theorem bind_pair_ok {α β γ : Type} {m : Result (α × β)} {a : α} {b : β} (h : m = ok (a, b))
    (f : α → β → Result γ) : (do let (x, y) ← m; f x y) = f a b := by
  rw [h, bind_ok]; rfl

/-- RFC 9293 section 3.10.7.4 with nothing held: `append_text` puts the
`count = min (high - low) budget` octets of the segment's text from
`low - first` after the ready text, moves the next position past them, and
holds nothing. -/
theorem append_text_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (p : types.Segment B)
    (f : Formed W.view (payloadOctets p.payload))
    (sh : Shape s.window) (re : RunsExact s.window) (h0 : s.window.held_count.val = 0)
    (first low high budget : U64) (hfl : first.val ≤ low.val)
    (hh : high.val ≤ first.val + (payload W.view p.payload).length)
    (room : s.window.ready.val + min (high.val - low.val) budget.val ≤ RECV.val) :
    ∃ (c : U64) (w' : receive.Window RECV RECV_WORDS),
      rules.TcpConnection.append_text W.asRef W.asMut W.clone W.services s p first low high budget =
        ok (c, { s with window := w' }) ∧
      c.val = (if low.val < high.val then min (high.val - low.val) budget.val else 0) ∧
      Shape w' ∧ RunsExact w' ∧ w'.start = s.window.start ∧ w'.held_count = s.window.held_count ∧
      readyList w' = readyList s.window ++
        (((payload W.view p.payload).drop (low.val - first.val)).take c.val) ∧
      nextPos w' = nextPos s.window + c.val ∧ heldList w' = [] := by
  set w := s.window with hw
  unfold rules.TcpConnection.append_text
  by_cases hlh : low ≥ high
  · have hlh' : ¬ low.val < high.val := by have : high.val ≤ low.val := hlh; omega
    refine ⟨0#u64, w, by simp only [hlh, ↓reduceIte]; rfl, by simp [hlh'], sh, re, rfl, rfl, by simp, by simp,
      heldList_nil w sh h0⟩
  have hlh' : low.val < high.val := by have : ¬ high.val ≤ low.val := hlh; omega
  simp only [hlh, ↓reduceIte]
  obtain ⟨sl, hsl, hslv, hsll⟩ := payload_bytes_formed W p.payload f
  have hslmax : sl.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := high) (y := low) (by omega))
  obtain ⟨count, hcount, hcountv⟩ := TableProofs.ok_of_spec (min64_spec d budget)
  rw [hdv.1] at hcountv
  obtain ⟨skip, hskip, hskipv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := low) (y := first) hfl)
  have hcnt : count.val = min (high.val - low.val) budget.val := hcountv
  have hsk : skip.val = low.val - first.val := hskipv.1
  have sv : (UScalar.cast .Usize skip).val = skip.val := narrow skip (by omega)
  obtain ⟨w1, h, sh1, re1, st1, hc1, ry1, nx1, hl1⟩ := append_refines w sh re h0 sl
    (UScalar.cast .Usize skip) count (by rw [hcnt]; omega)
    (by rw [sv]; show skip.val + count.val ≤ sl.val.length; rw [hsll]; omega)
  refine ⟨count, w1, ?_, by simp only [hlh', ↓reduceIte]; exact hcnt, sh1, re1, st1, hc1, ?_,
    nx1, hl1⟩
  · simp only [hd, bind_ok, hcount, hskip, hsl, lift]
    rw [hw] at h
    simp [h]
  · rw [ry1, sv, ← hslv, List.map_take, List.map_drop, hsk]

#print axioms append_text_spec

end TcpEngineRefines
