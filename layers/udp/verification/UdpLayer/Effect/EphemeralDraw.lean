import FictionetLayerUdp
import Entropy

/-! # Effect of `ephemeral_draw`

The draw of RFC 6056 Algorithm 1's ephemeral bind number `step`: the first
four octets of `ChaCha20` keystream block `step` under the ports' own key.
It always answers. The only proof that unfolds `ephemeral_draw`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpLayerSim

/-- `ephemeral_draw` always answers a 32-bit draw. -/
theorem ephemeral_draw_total (key : Std.Array U8 32#usize) (step : U64) :
    ∃ r : U32, ephemeral_draw key step = ok r := by
  obtain ⟨out, hout, -⟩ := EntropyProofs.chacha20_block_spec key step
  unfold ephemeral_draw
  simp only [hout, bind_ok, Std.Array.index_usize]
  simp

end UdpLayerSim
