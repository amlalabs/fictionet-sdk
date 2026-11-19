import IpRustView

/-! # The engine takes any range a caller gives

`Ip::step` cuts both ranges of a `Send` or a `Probe` to their buffers
(`Held::clipped`, `Send::clipped`) before it reads them. `held_clipped_spec`:
the cut range lies inside its buffer (`HeldIn`) and holds the octets the
range held (`held`, the buffer's octets from the start up to the end or the
buffer's end), and a range already inside its buffer is unchanged.
`send_clipped_spec` lifts it to a request: `SendIn` holds after the cut and
the spec's view of the request is the same. So the send and probe step
theorems take no premise on the caller's ranges. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Clip

variable {B : Type} (bytes : B → List U8)

theorem held_clipped_spec {Draft : Type} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft) (h : types.Held B) :
    ∃ h', types.Held.clipped inst.coreconvertAsRefSelfSliceU8Inst h = ok h' ∧
      h'.buf = h.buf ∧ HeldIn bytes h' ∧ held bytes h' = held bytes h ∧
      (HeldIn bytes h → h' = h) := by
  obtain ⟨sl, hsl, hv⟩ := laws.read h.buf
  have len : (Slice.len sl).val = (bytes h.buf).length := by
    rw [Slice.len_val, Slice.length, hv]
  unfold types.Held.clipped
  simp only [hsl, bind_ok]
  by_cases past : h.span.end > Slice.len sl
  · simp only [past, ↓reduceIte, bind_ok]
    split_ifs with rev
    · simp only [ok.injEq, exists_eq_left']
      refine ⟨trivial, ?_, ?_, ?_⟩
      · simp only [HeldIn]; scalar_tac
      · simp only [held]
        rw [List.drop_of_length_le (by scalar_tac), List.drop_of_length_le (by scalar_tac)]
        simp
      · intro hin; simp only [HeldIn] at hin; scalar_tac
    · simp only [ok.injEq, exists_eq_left']
      refine ⟨trivial, ?_, ?_, ?_⟩
      · simp only [HeldIn]; scalar_tac
      · simp only [held]
        rw [List.take_of_length_le (by simp; scalar_tac),
          List.take_of_length_le (by simp; scalar_tac)]
      · intro hin; simp only [HeldIn] at hin; scalar_tac
  · simp only [past, ↓reduceIte, bind_ok]
    split_ifs with rev
    · simp only [ok.injEq, exists_eq_left']
      refine ⟨trivial, ?_, ?_, ?_⟩
      · simp only [HeldIn]; scalar_tac
      · simp only [held]
        rw [Nat.sub_self, Nat.sub_eq_zero_of_le (by scalar_tac)]; simp
      · intro hin; simp only [HeldIn] at hin; scalar_tac
    · simp only [ok.injEq, exists_eq_left']
      refine ⟨trivial, ?_, trivial, fun _ => trivial⟩
      simp only [HeldIn]; scalar_tac

theorem send_clipped_spec {Draft : Type} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft) (r : engine.Send B) :
    ∃ r', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      SendIn bytes r' ∧ send bytes r' = send bytes r ∧ (SendIn bytes r → r' = r) := by
  obtain ⟨o, ho, -, oin, oheld, osame⟩ := held_clipped_spec bytes inst laws r.options
  obtain ⟨p, hp, -, pin, pheld, psame⟩ := held_clipped_spec bytes inst laws r.payload
  unfold engine.Send.clipped
  simp only [ho, hp, bind_ok, ok.injEq, exists_eq_left']
  refine ⟨⟨oin, pin⟩, ?_, ?_⟩
  · simp only [send, oheld, pheld]
  · rintro ⟨oi, pi⟩
    rw [osame oi, psame pi]

end Clip

end IpRust

#print axioms IpRust.held_clipped_spec
#print axioms IpRust.send_clipped_spec
