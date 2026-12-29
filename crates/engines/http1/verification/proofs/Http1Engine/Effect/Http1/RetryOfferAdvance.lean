import Http1Engine.Effect.Http1.RetryOfferClose

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {H L : Usize} {bd : Bounds} {s t : Scanner} {rs rt : Array Row L} {f : Found}

private theorem stop {bytes e} (scan : Scan H bd s rs)
    (run : s.stop bytes e = ok (f, t)) : After H bd f t rs := by
  simp only [Scanner.stop, lift, bind_ok] at run
  split at run
  · cases ok_eq_ok.mp run; exact scan.after
  have inc := wadd_val s.at 1#usize (by scalar_tac)
  have cur := scan.cursor
  obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_eq_ok.mp run
    apply Scan.after
    exact { scan with cursor := by dsimp; scalar_tac, cr := by dsimp; scalar_tac }
  split at run
  · cases ok_eq_ok.mp run; exact scan.after
  · cases ok_eq_ok.mp run
    apply Scan.after
    exact { scan with cursor := by dsimp; scalar_tac, cr := by simp }

theorem advance {bytes e} (lim : Limits H bd) (scan : Scan H bd s rs)
    (atLt : s.at.val < e.val) (cap : e.val < H.val)
    (first : s.started = false → e.val ≤ bd.max_method.val + bd.max_target.val + 15)
    (run : s.advance bytes rs bd e = ok (f, t, rt)) : After H bd f t rt := by
  obtain ⟨p, take, pv⟩ := part_spec bytes 0#usize e
  obtain ⟨rest, drop, rv⟩ := tail_spec p s.at
  have move {pc : U8 → Bool} {i : Usize} (size : i.val = CodecInputProofs.cnt pc
      (rest.val.drop (0#usize).val)) :
      s.at.val ≤ (core.num.Usize.wrapping_add s.at i).val ∧
        (core.num.Usize.wrapping_add s.at i).val ≤ e.val := by
    have len := CodecInputProofs.cnt_le pc rest.val
    have width : p.val.length ≤ e.val := by rw [pv, range]; split <;> simp
    simp at size
    rw [← size, rv, List.length_drop] at len
    rw [wadd_val _ _ (by scalar_tac)]
    scalar_tac
  have cur := scan.cursor
  simp only [Scanner.advance, take, drop, bind_ok, lift, Http1Bridge.at_eq] at run
  cases hp : s.phase <;> rw [hp] at run <;> dsimp only at run <;> try rw [← hp] at run
  · obtain ⟨i, read, size⟩ := scan_spec http1.class.FieldByte.Insts.Fictionet_codecAsciiClass
      _ FieldByte_has rest 0#usize
    rw [read, bind_ok] at run
    obtain ⟨le, hi⟩ := move size
    split at run
    · rename_i yes
      have lt := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp yes).1).1
      have inc := wadd_val (core.num.Usize.wrapping_add s.at i) 1#usize (by scalar_tac)
      exact close lim (scan.run le) (by dsimp; scalar_tac) (by scalar_tac)
        (fun h => by have := first h; scalar_tac) run
    · obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok.mp run
      cases ok_eq_ok.mp done
      exact stop (scan.run le) step
  · obtain ⟨_, read, size⟩ := scan_spec http1.class.NotCrLf.Insts.Fictionet_codecAsciiClass
      _ NotCrLf_has rest 0#usize
    rw [read, bind_ok] at run
    obtain ⟨⟨_, _⟩, step, done⟩ := bind_eq_ok.mp run
    cases ok_eq_ok.mp done
    exact stop (scan.run (move size).1) step
  · have line := scan.cr (.inl hp)
    split at run
    · exact close lim scan line (by omega) (fun h => by have := first h; omega) run
    split at run
    · cases ok_eq_ok.mp run
      have inc := wadd_val s.at 1#usize (by scalar_tac)
      apply Scan.after
      exact { scan with cursor := by dsimp; scalar_tac, cr := by dsimp; scalar_tac }
    split at run
    · cases ok_eq_ok.mp run
      apply Scan.after
      exact { scan with cr := fun _ => line }
    · cases ok_eq_ok.mp run; exact scan.after
  · obtain ⟨_, read, size⟩ := scan_spec http1.class.NotLf.Insts.Fictionet_codecAsciiClass
      _ NotLf_has rest 0#usize
    rw [read, bind_ok] at run
    have le := (move size).1
    have line := lt_of_lt_of_le (scan.cr (.inr hp)) le
    split at run
    · split at run
      · cases ok_eq_ok.mp run; exact (scan.move le (fun _ => line)).after
      · cases ok_eq_ok.mp run; exact (scan.run le).after
    split at run
    · exact close lim (scan.run le) line (by scalar_tac)
        (fun h => by have := first h; scalar_tac) run
    · cases ok_eq_ok.mp run; exact (scan.run le).after

end Http1EnginePorts.Offer
