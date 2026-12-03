import FictionetLayerUdp
import Entropy

/-! # The draw of an ephemeral port

`ephemeral_draw key step` (RFC 6056 Algorithm 1's draw for the ephemeral bind
numbered `step`) reads the first four octets of block `step` of the `ChaCha20`
keystream under `key`, the ports' own key. It always succeeds: the block is
`EntropyProofs.chacha20_block_spec`'s. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEphemeral

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- `ephemeral_draw` always succeeds with a 32-bit unsigned integer. -/
theorem ephemeral_draw_total (key : Std.Array U8 32#usize) (step : U64) :
    ∃ r : U32, ephemeral_draw key step = ok r := by
  obtain ⟨out, hout, -⟩ := EntropyProofs.chacha20_block_spec key step
  have hl : out.val.length = 64 := out.property
  obtain ⟨b0, h0, -⟩ := ok_of_spec (Std.Array.index_usize_spec out 0#usize (by simp [hl]))
  obtain ⟨b1, h1, -⟩ := ok_of_spec (Std.Array.index_usize_spec out 1#usize (by simp [hl]))
  obtain ⟨b2, h2, -⟩ := ok_of_spec (Std.Array.index_usize_spec out 2#usize (by simp [hl]))
  obtain ⟨b3, h3, -⟩ := ok_of_spec (Std.Array.index_usize_spec out 3#usize (by simp [hl]))
  unfold ephemeral_draw
  simp only [hout, bind_ok, h0, h1, h2, h3]
  exact ⟨_, rfl⟩

#print axioms ephemeral_draw_total

end UdpEphemeral
