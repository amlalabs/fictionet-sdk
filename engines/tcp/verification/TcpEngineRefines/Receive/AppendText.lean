import TcpEngineRefines.Receive.RetainText

/-! # `append_text`: the in-order fast path on a segment's two slices

RFC 9293 section 3.10.7.4, steps six and seven, with nothing held: the
octets of `[low, high)`, at most `budget` of them, go straight to the
ready text. A segment's text is two slices, so `append_text` calls
`Window::append` (`append_refines`) on the part each covers.
`append_text_spec` states the two calls as one: the ready text grows by
the `count` octets of the segment's text from `low - first`, the next
position moves by `count`, and nothing is held.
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
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (p : types.Segment B)
    (f1 : Formed W.view p.payload.first) (f2 : Formed W.view p.payload.second)
    (sh : Shape s.window) (re : RunsExact s.window) (h0 : s.window.held_count.val = 0)
    (first low high budget : U64) (hfl : first.val ≤ low.val)
    (hh : high.val ≤ first.val + (payload W.view p.payload).length)
    (room : s.window.ready.val + min (high.val - low.val) budget.val ≤ RECV.val) :
    ∃ (c : U64) (w' : receive.Window RECV RECV_WORDS),
      rules.Tcp.append_text W.asRef W.asMut W.clone W.services s p first low high budget =
        ok (c, { s with window := w' }) ∧
      c.val = (if low.val < high.val then min (high.val - low.val) budget.val else 0) ∧
      Shape w' ∧ RunsExact w' ∧ w'.start = s.window.start ∧ w'.held_count = s.window.held_count ∧
      readyList w' = readyList s.window ++
        (((payload W.view p.payload).drop (low.val - first.val)).take c.val) ∧
      nextPos w' = nextPos s.window + c.val ∧ heldList w' = [] := by
  set w := s.window with hw
  unfold rules.Tcp.append_text
  by_cases hlh : low ≥ high
  · have hlh' : ¬ low.val < high.val := by have : high.val ≤ low.val := hlh; omega
    refine ⟨0#u64, w, by simp only [hlh, ↓reduceIte]; rfl, by simp [hlh'], sh, re, rfl, rfl, by simp, by simp,
      heldList_nil w sh h0⟩
  have hlh' : low.val < high.val := by have : ¬ high.val ≤ low.val := hlh; omega
  simp only [hlh, ↓reduceIte]
  obtain ⟨sl1, hsl1, hsl1v, hsl1l⟩ := bytes_formed W p.payload.first f1
  obtain ⟨sl2, hsl2, hsl2v, hsl2l⟩ := bytes_formed W p.payload.second f2
  have fl := formed_length W.view p.payload.first f1
  have plen : (payload W.view p.payload).length =
      (octets W.view p.payload.first).length + (octets W.view p.payload.second).length := by
    simp [payload]
  have cfl : (UScalar.cast .U64 (OctetsProofs.length p.payload.first)).val =
      (octets W.view p.payload.first).length := by rw [wide, fl]
  set L1 := (octets W.view p.payload.first).length with hL1
  have hL1max : L1 ≤ Usize.max := by rw [← fl]; scalar_tac
  have hL2max : sl2.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := high) (y := low) (by omega))
  obtain ⟨count, hcount, hcountv⟩ := TableProofs.ok_of_spec (min64_spec d budget)
  rw [hdv.1] at hcountv
  obtain ⟨skip, hskip, hskipv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := low) (y := first) hfl)
  simp only [hd, bind_ok, hcount, OctetsProofs.len_spec, lift, hskip]
  set fl64 := UScalar.cast .U64 (OctetsProofs.length p.payload.first) with hfl64
  have ccount : count.val ≤ RECV.val - w.ready.val := by rw [hcountv]; omega
  -- The first slice.
  obtain ⟨w1, done1, hw1, sh1, re1, st1, hc1, ry1, nx1, hl1, hdone⟩ :
      ∃ (w1 : receive.Window RECV RECV_WORDS) (done1 : U64),
      (if skip < fl64 then do
          let i2 ← fl64 - skip
          let n ← control.min64 count i2
          let sl ← fictionet_core.byte_stream.octets.Octets.bytes W.asRef p.payload.first
          let w' ← receive.Window.append s.window sl (UScalar.cast .Usize skip) n
          ok ({ s with window := w' }, n)
        else ok (s, 0#u64)) = ok ({ s with window := w1 }, done1) ∧
      Shape w1 ∧ RunsExact w1 ∧ w1.start = w.start ∧ w1.held_count = w.held_count ∧
      readyList w1 = readyList w ++ ((octets W.view p.payload.first).drop skip.val).take done1.val ∧
      nextPos w1 = nextPos w + done1.val ∧ heldList w1 = [] ∧
      done1.val = min count.val (L1 - skip.val) := by
    by_cases hs : skip < fl64
    · have hs' : skip.val < L1 := by have : skip.val < fl64.val := hs; rwa [hfl64, cfl] at this
      obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := fl64) (y := skip) (by
        rw [hfl64, cfl]; omega))
      obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec count i2)
      rw [hi2v.1, hfl64, cfl] at hnv
      have sv : (UScalar.cast .Usize skip).val = skip.val := narrow skip (by omega)
      obtain ⟨w1, h, sh1, re1, st1, hc1, ry1, nx1, hl1⟩ := append_refines w sh re h0 sl1
        (UScalar.cast .Usize skip) n (by omega) (by rw [sv]; show skip.val + n.val ≤ sl1.val.length; rw [hsl1l]; omega)
      refine ⟨w1, n, ?_, sh1, re1, st1, hc1, ?_, nx1, hl1, hnv⟩
      · simp only [hs, ↓reduceIte, hi2, bind_ok, hn, hsl1]
        rw [hw] at h
        simp [h]
      · rw [ry1, sv, ← hsl1v, List.map_take, List.map_drop]
    · have hs' : L1 ≤ skip.val := by
        have : ¬ skip.val < fl64.val := hs; rw [hfl64, cfl] at this; omega
      refine ⟨w, 0#u64, by simp only [hs, ↓reduceIte]; rfl, sh, re, rfl, rfl, by simp, by simp,
        heldList_nil w sh h0, by simp; omega⟩
  rw [bind_pair_ok hw1]
  have hcnt : count.val = min (high.val - low.val) budget.val := hcountv
  have hsk : skip.val = low.val - first.val := hskipv.1
  simp only [hlh', ↓reduceIte]
  by_cases hmore : done1 < count
  -- The second slice.
  · simp only [hmore, ↓reduceIte]
    have hmore' : done1.val < count.val := hmore
    have hfrom : skip.val + done1.val - L1 = skip.val - L1 := by
      rw [hdone]; omega
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (U64.add_spec (x := skip) (y := done1) (by
      have : skip.val + done1.val ≤ high.val := by rw [hdone, hsk, hcnt]; omega
      scalar_tac))
    obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := i2) (y := fl64) (by
      rw [hi2v, hfl64, cfl, hdone]; omega))
    have hi3v' : i3.val = skip.val - L1 := by rw [hi3v.1, hi2v, hfl64, cfl, hfrom]
    have fv : (UScalar.cast .Usize i3).val = i3.val := narrow i3 (by
      rw [hi3v']; have : skip.val - L1 ≤ sl2.val.length := by
        rw [hsl2l]; rw [hskipv.1]; omega
      omega)
    obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := count) (y := done1) (by omega))
    obtain ⟨w2, h, sh2, re2, st2, hc2, ry2, nx2, hl2⟩ := append_refines w1 sh1 re1 (by rw [hc1]; exact h0)
      sl2 (UScalar.cast .Usize i3) i4 (by
        have := congrArg List.length ry1
        simp only [readyList, List.length_map, List.length_range, List.length_append,
          List.length_take, List.length_drop] at this
        rw [this, hi4v.1]; omega)
      (by rw [fv, hi3v', hi4v.1]; show _ ≤ sl2.val.length; rw [hsl2l, hdone, hskipv.1]; omega)
    refine ⟨count, w2, ?_, hcnt, sh2, re2, by rw [st2, st1], by rw [hc2, hc1],
      ?_, ?_, hl2⟩
    · simp only [hi2, bind_ok, hi3, hsl2, hi4, h]
    · rw [ry2, ry1, List.append_assoc, fv, hi3v', hi4v.1, List.map_take, List.map_drop, hsl2v]
      simp only [payload]
      rw [drop_take_append, hskipv.1]
      congr 2
      · rw [hdone]; congr 1; omega
      · rw [hdone]; congr 1; omega
    · rw [nx2, nx1, hi4v.1]; omega
  · simp only [hmore, ↓reduceIte]
    have hmore' : count.val ≤ done1.val := by have : ¬ done1.val < count.val := hmore; omega
    have dc : done1.val = count.val := by rw [hdone] at hmore' ⊢; omega
    refine ⟨count, w1, ?_, hcnt, sh1, re1, st1, hc1, ?_, by rw [nx1, dc], hl1⟩
    · rfl
    · rw [ry1, dc]
      simp only [payload]
      rw [drop_take_append, hskipv.1]
      have : min count.val (L1 - (low.val - first.val)) = count.val := by rw [← hskipv.1]; omega
      rw [this, Nat.sub_self, List.take_zero, List.append_nil]

#print axioms append_text_spec

end TcpEngineRefines
