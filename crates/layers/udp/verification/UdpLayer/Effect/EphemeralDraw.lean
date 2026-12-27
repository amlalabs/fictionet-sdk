import FictionetLayerUdp
import Entropy
import Table

/-! # Effect of `ephemeral_draw`

The draw of RFC 6056 Algorithm 1's ephemeral bind number `step`: the first
four octets of `ChaCha20` keystream block `step` under the ports' own key,
read as a little-endian 32-bit number. It always answers: `ephemeral_draw_eq`
states the answer as `drawOf`. The only proof that unfolds `ephemeral_draw`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- Keystream block `step` under `key`, as the crypto spec writes it. -/
def keystreamOf (key : Std.Array U8 32#usize) (step : U64) : List U8 :=
  CryptoSpec.chachaBlock key.val (step.val % 2 ^ 32)
    (Wire.leBytes 4 (step.val / 2 ^ 32) ++ Wire.leBytes 8 0)

/-- The draw for bind number `step` under `key`: the first four octets of its
keystream block, little-endian. -/
def drawOf (key : Std.Array U8 32#usize) (step : U64) : U32 :=
  core.num.U32.from_le_bytes (Std.Array.make 4#usize
    [(keystreamOf key step).getD 0 0#u8, (keystreamOf key step).getD 1 0#u8,
      (keystreamOf key step).getD 2 0#u8, (keystreamOf key step).getD 3 0#u8])

/-- `ephemeral_draw` answers `drawOf`. -/
theorem ephemeral_draw_eq (key : Std.Array U8 32#usize) (step : U64) :
    ephemeral_draw key step = ok (drawOf key step) := by
  obtain ⟨block, keystream, hblock⟩ := EntropyProofs.chacha20_block_spec key step
  have octet : ∀ i : Usize, i.val < 64 →
      Std.Array.index_usize block i = ok ((keystreamOf key step).getD i.val 0#u8) := by
    intro i hi
    obtain ⟨b, h, hb⟩ := TableProofs.ok_of_spec (Std.Array.index_usize_spec block i (by simpa using hi))
    rw [h, hb, keystreamOf, ← hblock, List.getD_eq_getElem]
  unfold ephemeral_draw drawOf
  rw [keystream, bind_ok, octet 0#usize (by simp), bind_ok, octet 1#usize (by simp), bind_ok,
    octet 2#usize (by simp), bind_ok, octet 3#usize (by simp), bind_ok]
  rfl

end UdpLayerSim
