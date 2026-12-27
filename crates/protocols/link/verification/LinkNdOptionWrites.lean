import LinkNdEmitRfc
import CodecMeaning.Emit
import CodecMeaning.Seq

/-! # What a `PutOption` writes

`PutOption::emit` (`crates/protocols/link/src/ndp.rs`) writes an option's type
and length octets and its fixed fields, and then, for a Redirected Header
or an option of an unknown type, the data it was given. `Left` says what a
state has left to write, and every call keeps it (`left_step`), so a state
`Left` holds of writes those octets (`put_writes`). -/

open Aeneas Aeneas.Std Result Wire
open fictionet_proto_link fictionet_codec CodecMeaning Library

namespace LinkNdOptionWrites

/-- The emitter of two `PutArray`s. -/
abbrev seqI (N : Usize) := parse.Seq.Insts.Fictionet_codecEmitEmit
  (emit.PutArray.Insts.Fictionet_codecEmitEmit 2#usize) (emit.PutArray.Insts.Fictionet_codecEmitEmit N)

abbrev putI := ndp.PutOption.Insts.Fictionet_codecEmitEmit

abbrev bytesI := emit.PutBytes.Insts.Fictionet_codecEmitEmit

/-- What a `PutOption` state has left to write. -/
def Left : ndp.PutOption → Bytes → Prop
  | .Link s, W => Writes (seqI 6#usize) s W
  | .Mtu s, W => Writes (seqI 6#usize) s W
  | .Prefix s, W => Writes (seqI 30#usize) s W
  | .Redirected h pb, W => ∃ WA WB, Writes (seqI 6#usize) h WA ∧ Writes bytesI pb WB ∧ W = WA ++ WB
  | .Unknown h pb, W => ∃ WA WB,
      Writes (emit.PutArray.Insts.Fictionet_codecEmitEmit 2#usize) h WA ∧
      Writes bytesI pb WB ∧ W = WA ++ WB

/-- A head then borrowed data, the step of the last two arms of `emit`. -/
theorem then_step {A : Type} (IA : emit.Emit A) (mk : A → emit.PutBytes → ndp.PutOption)
    (head : A) (pb : emit.PutBytes) (WA WB : Bytes) (ha : Writes IA head WA)
    (hb : Writes bytesI pb WB) (out : Slice U8) :
    ∃ (n : Usize) (done : Bool) (h' : A) (pb' : emit.PutBytes) (out' : Slice U8),
      (do
        let ((used, done1), head1, out1) ← IA.emit head out
        if done1 then
          let (s, room_back) ← emit.room out1 used
          let ((more, done2), pb1, s1) ← emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb s
          let i ← lift (core.num.Usize.saturating_add used more)
          let out2 := room_back s1
          ok ((i, done2), mk head1 pb1, out2)
        else ok ((used, false), mk head1 pb, out1)) = ok ((n, done), mk h' pb', out') ∧
      n.val = min out.val.length (WA ++ WB).length ∧
      out'.val = (WA ++ WB).take n.val ++ out.val.drop n.val ∧
      (done = true ↔ n.val = (WA ++ WB).length) ∧
      ∃ WA' WB', Writes IA h' WA' ∧ Writes bytesI pb' WB' ∧ (WA ++ WB).drop n.val = WA' ++ WB' := by
  obtain ⟨c, d, t, out1, h1, h2, h3, h4, h5⟩ := ha.step out
  rw [h1, bind_ok]
  cases d
  · have hc : c.val < WA.length := by
      have := h4.not.mp (by simp); omega
    simp only
    refine ⟨c, false, t, pb, out1, rfl, by simp; omega, ?_, by simp; omega, ?_⟩
    · rw [h3, List.take_append_of_le_length (by omega)]
    · exact ⟨_, WB, h5, hb, by rw [List.drop_append_of_le_length (by omega)]⟩
  · have hc : c.val = WA.length := h4.mp rfl
    simp only
    obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out1 c (by rw [h3]; simp; omega)
    obtain ⟨c1, d1, t1, s1, g1, g2, g3, g4, g5⟩ := hb.step rest
    have g1' : emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb rest = ok ((c1, d1), t1, s1) :=
      g1
    have hrl : rest.val.length = out.val.length - WA.length := by
      rw [hrv, h3]; simp; omega
    have hsum : (core.num.Usize.saturating_add c c1).val = c.val + c1.val := by
      rw [usize_sat_add_val]
      have : c.val + c1.val ≤ out.val.length := by omega
      have := out.property
      omega
    simp only [hr, bind_ok, g1', uncurry_apply_pair, lift]
    refine ⟨_, d1, t, t1, _, rfl, by rw [hsum]; simp; omega, ?_, ?_, ?_⟩
    · have hA : out1.val.take c.val = WA := by rw [h3, hc]; simp
      have hR : rest.val = out.val.drop WA.length := by rw [hrv, h3, hc]; simp
      rw [hback s1 (by rw [g3]; simp; omega), hsum, g3, hA, hR, hc, List.drop_drop,
        List.take_length_add_append, List.append_assoc]
    · rw [hsum, g4, List.length_append]; omega
    · refine ⟨[], _, ?_, g5, ?_⟩
      · have := h5
        rwa [hc, List.drop_length] at this
      · rw [hsum, hc, List.drop_length_add_append, List.nil_append]

theorem left_step (e : ndp.PutOption) (W : Bytes) (h : Left e W) : EmitStep putI Left e W := by
  intro out
  cases e with
  | Link s =>
    obtain ⟨c, d, t, out1, h1, h2, h3, h4, h5⟩ := Writes.step h out
    exact ⟨c, d, .Link t, out1, by
      simp only [ndp.PutOption.Insts.Fictionet_codecEmitEmit.emit]
      rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ s out = ok ((c, d), t, out1) from h1]
      simp only [bind_ok]
      rfl, h2, h3, h4, h5⟩
  | Mtu s =>
    obtain ⟨c, d, t, out1, h1, h2, h3, h4, h5⟩ := Writes.step h out
    exact ⟨c, d, .Mtu t, out1, by
      simp only [ndp.PutOption.Insts.Fictionet_codecEmitEmit.emit]
      rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ s out = ok ((c, d), t, out1) from h1]
      simp only [bind_ok]
      rfl, h2, h3, h4, h5⟩
  | Prefix s =>
    obtain ⟨c, d, t, out1, h1, h2, h3, h4, h5⟩ := Writes.step h out
    exact ⟨c, d, .Prefix t, out1, by
      simp only [ndp.PutOption.Insts.Fictionet_codecEmitEmit.emit]
      rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ s out = ok ((c, d), t, out1) from h1]
      simp only [bind_ok]
      rfl, h2, h3, h4, h5⟩
  | Redirected hd pb =>
    obtain ⟨WA, WB, ha, hb, rfl⟩ := h
    obtain ⟨n, done, h', pb', out', he, h2, h3, h4, h5⟩ :=
      then_step (seqI 6#usize) ndp.PutOption.Redirected hd pb WA WB ha hb out
    exact ⟨n, done, .Redirected h' pb', out', he, h2, h3, h4, h5⟩
  | Unknown hd pb =>
    obtain ⟨WA, WB, ha, hb, rfl⟩ := h
    obtain ⟨n, done, h', pb', out', he, h2, h3, h4, h5⟩ :=
      then_step (emit.PutArray.Insts.Fictionet_codecEmitEmit 2#usize) ndp.PutOption.Unknown
        hd pb WA WB ha hb out
    exact ⟨n, done, .Unknown h' pb', out', he, h2, h3, h4, h5⟩

theorem put_writes (e : ndp.PutOption) (W : Bytes) (h : Left e W) : Writes putI e W :=
  writes_of_step Left left_step h

end LinkNdOptionWrites
