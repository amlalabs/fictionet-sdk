import StackProofs.Effect.Ingress.DeliverShortEthLoop
import LayerRfc

/-! # The padding of a complete short Ethernet frame

`deliver_short_eth` copies a frame shorter than `MIN_FRAME` (60 octets) into
a zeroed 60-octet buffer (`deliver_short_eth_loop`) and hands the link the
whole buffer: the frame zero-padded to 60 octets, `pad 60 frame` (RFC 894;
ruling S5). `short_pad`: the loop from a buffer that holds the first `i`
octets of the frame, then zeros, returns the padded frame. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

private theorem ok_of_spec' {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem set_prefix (f : List U8) (i : Nat) (hi : i < f.length) (hi60 : i < 60) :
    (f.take i ++ List.replicate (60 - i) 0#u8).set i f[i] =
      f.take (i + 1) ++ List.replicate (60 - (i + 1)) 0#u8 := by
  have hlen : (f.take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self]
  have e : 60 - i = (60 - (i + 1)) + 1 := by omega
  rw [e, List.replicate_succ, List.set_cons_zero]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.append_assoc,
    List.singleton_append]

/-- **The loop pads.** From a buffer holding the frame's first `i` octets
then zeros, `deliver_short_eth_loop` returns the frame zero-padded to 60
octets. -/
theorem short_pad (frame : Slice U8) (hlen : frame.val.length < 60) :
    ∀ (n : Nat) (i : Usize) (padded : Std.Array U8 60#usize), frame.val.length - i.val = n →
      i.val ≤ frame.val.length →
      padded.val = frame.val.take i.val ++ List.replicate (60 - i.val) 0#u8 →
      ∃ out : Std.Array U8 60#usize, Stack.deliver_short_eth_loop frame padded i = ok out ∧
        out.val = pad 60 frame.val := by
  intro n
  induction n with
  | zero =>
    intro i padded hn hi hp
    have hieq : i.val = frame.val.length := by omega
    refine ⟨padded, ?_, ?_⟩
    · rw [StackEffect.deliver_short_eth_loop_eq]
      have : ¬ (i < Slice.len frame) := by
        intro h
        have : i.val < (Slice.len frame).val := h
        simp [Slice.len] at this
        omega
      simp [this]
    · rw [hp, hieq, pad, List.take_of_length_le (Nat.le_refl _)]
  | succ n ih =>
    intro i padded hn hi hp
    have hlt' : i.val < frame.val.length := by omega
    have hlt : i.val < frame.length := hlt'
    obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec frame i hlt)
    obtain ⟨i', hi', hi'v⟩ := ok_of_spec' (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hl : i.val < padded.val.length := by rw [padded.property]; simp; omega
    have hupd : Std.Array.update padded i v = ok (padded.set i v) := by
      simp [Std.Array.update, List.getElem?_eq_getElem hl]
      rfl
    have hvf : v = frame.val[i.val] := by
      rw [hvv]
    have hi'1 : i'.val = i.val + 1 := by simpa using hi'v
    obtain ⟨out, hout, hval⟩ := ih i' (padded.set i v) (by omega) (by omega) (by
      rw [hi'1, Std.Array.set_val_eq, hp, hvf, set_prefix frame.val i.val hlt' (by omega)])
    refine ⟨out, ?_, hval⟩
    rw [StackEffect.deliver_short_eth_loop_eq]
    have c1 : i < Slice.len frame := by
      show i.val < (Slice.len frame).val
      simp [Slice.len]
      exact hlt
    have c2 : i < fictionet_layer_link.MIN_FRAME := by
      show i.val < fictionet_layer_link.MIN_FRAME.val
      unfold fictionet_layer_link.MIN_FRAME
      simp
      omega
    simp only [c1, c2, decide_true, Bool.and_self, ↓reduceIte, hv, hupd, hi', hout, bind_ok]

end StackDriven
