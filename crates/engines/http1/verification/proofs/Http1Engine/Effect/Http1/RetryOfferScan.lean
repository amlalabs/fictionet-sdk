import Http1Engine.Effect.Http1.RetryOfferLines

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {H L : Usize} {bd : Bounds} {s t : Scanner} {rs rt : Array Row L} {f : Found}

theorem scan {bytes} (lim : Limits H bd) (held : Scan H bd s rs)
    (run : s.scan bytes rs bd = ok (f, t, rt)) : After H bd f t rt := by
  unfold Scanner.scan at run
  cases ph : s.phase <;> simp only [ph, bind_ok, uncurry_apply_pair,
    Http1BridgeLines.with_phase s _ ph, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at run
  all_goals obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  all_goals try exact lines lim held run
  split at run
  case isFalse => exact lines lim held run
  obtain ⟨n, read, run⟩ := bind_eq_ok.mp run
  have size : n.val ≤ bytes.val.length - s.at.val := by
    have bound {C : Type} {ci : fictionet_codec.ascii.Class C} {pc : U8 → Bool}
        (test : ∀ b, ci.has b = ok (pc b)) (h : http1.class.scan ci bytes s.at = ok n) :
        n.val ≤ bytes.val.length - s.at.val := by
      obtain ⟨_, count, eq⟩ := scan_spec ci pc test bytes s.at
      cases Result.ok_injective (h.symm.trans count)
      rw [eq, ← List.length_drop]
      exact CodecInputProofs.cnt_le _ _
    split at read
    · exact bound FieldByte_has read
    · exact bound WordByte_has read
  have inc := wadd_val s.at n (by scalar_tac)
  have more := held.move (phase := .Plain) (i := core.num.Usize.wrapping_add s.at n)
    (by omega) (by simp)
  simp only [lift, bind_ok] at run
  split at run
  · cases ok_eq_ok.mp run; exact more.after
  · exact lines lim more run

/-- A buffered step can scan twice. Both scans extend the same sequence of rows. -/
theorem decodeScan {d next : http1.decoder.Decoder H L} {bytes n}
    (lim : Limits H bd) (held : Scan H bd d.scanner d.rows)
    (run : d.scan bytes bd = ok ((f, n), next)) :
    After H bd f next.scanner next.rows := by
  simp only [http1.decoder.Decoder.scan, lift, bind_ok, Array.to_slice_mut] at run
  split at run
  · iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
    refine (bind_eq_ok.mp run).elim fun result pair => ?_
    obtain ⟨a, s, rs⟩ := result
    obtain ⟨step, run⟩ := pair
    have after := scan lim held step
    obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
    cases a <;> invert run <;> cases ok_eq_ok.mp run <;> exact after
  · refine (bind_eq_ok.mp run).elim fun result pair => ?_
    obtain ⟨a, s, rs⟩ := result
    obtain ⟨step, run⟩ := pair
    have after := scan lim held step
    simp only [uncurry_apply_pair] at run
    cases a <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    · have ready := after.2 rfl
      iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
      refine (bind_eq_ok.mp run).elim fun out pair => ?_
      obtain ⟨b, t, rt⟩ := out
      obtain ⟨read, run⟩ := pair
      have last := scan lim ready read
      obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
      cases b <;> invert run <;> cases ok_eq_ok.mp run <;> exact last
    all_goals obtain ⟨_, _, run⟩ := bind_eq_ok.mp run; cases ok_eq_ok.mp run; exact after

end Http1EnginePorts.Offer
