import StackProofs.Top.Glue.PollReturnsAsk
import Entropy
import StackProofs.Top.Glue.PollEgressState

/-! # Drawing a local port returns while the stream has four bytes left

The stream of port numbers has 2^70 bytes, and a draw past its end panics. So `draw_port` needs
a premise, and `connect` needs it when the caller names no local port. `PortsLeft` says it with
the stream's own question, `can_draw(4)`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The stream of port numbers has the four bytes of one draw left. -/
def PortsLeft (cx : iface.context.Context) : Prop :=
  entropy.Stream.can_draw entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator cx.ports 4#u64 = ok true

private abbrev position (stream : entropy.Stream entropy.ChaCha20) : Nat :=
  64 * stream.counter.val + stream.used.val

private theorem next_byte_returns {stream : entropy.Stream entropy.ChaCha20} {left : Nat}
    (room : position stream + (left + 1) ≤ 2 ^ 70) :
    ∃ byte next, entropy.Stream.next_byte entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator stream =
      ok (byte, next) ∧ position next + left ≤ 2 ^ 70 := by
  obtain ⟨ready, fills, unread, kept⟩ : ∃ ready, (if stream.used ≥ 64#usize then
      entropy.Stream.next_block entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator stream else ok stream) = ok ready ∧
      ready.used.val < 64 ∧ position ready ≤ position stream := by
    split
    · rename_i full
      have full : 64 ≤ stream.used.val := by simpa using (UScalar.le_equiv _ _).mp full
      unfold position at room
      have below : stream.counter < core.num.U64.MAX := by
        rw [UScalar.lt_equiv]; simp [core.num.U64.MAX, U64.rMax]; omega
      obtain ⟨counter, adds, value⟩ := Library.ok_of_spec (U64.add_spec (x := stream.counter) (y := 1#u64)
        (by simp [U64.max, U64.numBits]; omega))
      obtain ⟨block, blocks, _⟩ := EntropyProofs.chacha20_computes.1 stream.seed counter
      have blocks : entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block stream.generator stream.seed counter =
        ok block := blocks
      refine ⟨{ stream with counter, block, used := 0#usize }, ?_, by simp, ?_⟩
      · simp [entropy.Stream.next_block, massert, below, adds, blocks]
      · simp [position, value]; omega
    · rename_i more
      refine ⟨stream, rfl, ?_, Nat.le_refl _⟩
      have := (UScalar.le_equiv 64#usize stream.used).not.mp more
      simpa using this
  have inside : ready.used.val < ready.block.val.length := by simp; omega
  obtain ⟨used, adds, value⟩ := Library.ok_of_spec (Usize.add_spec (x := ready.used) (y := 1#usize) (by scalar_tac))
  refine ⟨ready.block.val[ready.used.val], { ready with used }, ?_, ?_⟩
  · unfold entropy.Stream.next_byte
    rw [fills, Std.bind_ok]
    simp [Array.index_usize, List.getElem?_eq_getElem inside, adds]
  · unfold position at *
    simp [value]; omega

theorem random_u32_returns {stream : entropy.Stream entropy.ChaCha20}
    (left : entropy.Stream.can_draw entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator stream 4#u64 = ok true) :
    ∃ draw next, entropy.Stream.random_u32 entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator stream =
      ok (draw, next) := by
  rw [EntropyProofs.can_draw_spec] at left
  have room : position stream + 4 ≤ 2 ^ 70 := by
    simpa [EntropyProofs.view, EntropySpec.keystreamLength, position] using left
  obtain ⟨x0, s1, run0, room⟩ := next_byte_returns (left := 3) room
  obtain ⟨x1, s2, run1, room⟩ := next_byte_returns (left := 2) room
  obtain ⟨x2, s3, run2, room⟩ := next_byte_returns (left := 1) room
  obtain ⟨x3, s4, run3, _⟩ := next_byte_returns (left := 0) room
  have h0 : (UScalar.cast .U32 x0).val = x0.val := by simp
  have h1 : (UScalar.cast .U32 x1).val = x1.val := by simp
  have h2 : (UScalar.cast .U32 x2).val = x2.val := by simp
  have h3 : (UScalar.cast .U32 x3).val = x3.val := by simp
  have b0 : x0.val < 256 := by scalar_tac
  have b1 : x1.val < 256 := by scalar_tac
  have b2 : x2.val < 256 := by scalar_tac
  have b3 : x3.val < 256 := by scalar_tac
  obtain ⟨i4, e4, v4⟩ := Library.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 x1) (y := 256#u32)
    (by simp only [h1]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i5, e5, v5⟩ := Library.ok_of_spec (U32.add_spec (x := UScalar.cast .U32 x0) (y := i4)
    (by simp only [h0, v4, h1]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i6, e6, v6⟩ := Library.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 x2) (y := 65536#u32)
    (by simp only [h2]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i7, e7, v7⟩ := Library.ok_of_spec (U32.add_spec (x := i5) (y := i6)
    (by simp only [v5, h0, v4, h1, v6, h2]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i8, e8, v8⟩ := Library.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 x3) (y := 16777216#u32)
    (by simp only [h3]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i9, e9, _⟩ := Library.ok_of_spec (U32.add_spec (x := i7) (y := i8)
    (by simp only [v7, v5, h0, v4, h1, v6, h2, v8, h3]; simp [U32.max, U32.numBits]; omega))
  refine ⟨i9, s4, ?_⟩
  unfold entropy.Stream.random_u32
  simp only [run0, run1, run2, run3, Std.bind_ok, uncurry_apply_pair, lift, EntropyProofs.from_u8, e4, e5, e6, e7, e8, e9]

theorem draw_port_returns {cx : iface.context.Context} (left : PortsLeft cx) :
    ∃ port next, iface.context.Context.draw_port cx = ok (port, next) := by
  obtain ⟨draw, ports, draws⟩ := random_u32_returns left
  obtain ⟨part, parts, value⟩ := Library.ok_of_spec (U32.rem_spec draw (y := 16384#u32) (by decide))
  have small : part.val < 16384 := by rw [value]; exact Nat.mod_lt _ (by decide)
  have cast : (UScalar.cast .U16 part).val = part.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  obtain ⟨port, adds, _⟩ := Library.ok_of_spec (U16.add_spec (x := fictionet_layer_tcp.user.EPHEMERAL_FIRST)
    (y := UScalar.cast .U16 part) (by
      rw [cast]; unfold fictionet_layer_tcp.user.EPHEMERAL_FIRST; simp [U16.max, U16.numBits]; omega))
  refine ⟨port, { cx with ports }, ?_⟩
  unfold iface.context.Context.draw_port ephemeral_port fictionet_layer_tcp.user.ephemeral_port
  simp only [draws, parts, adds, Std.bind_ok, uncurry_apply_pair, lift]

theorem PublicAsk.drawPort_returns {p : PublicProfile} {before : p.State} (left : PortsLeft before.ifaceState.cx) :
    (PublicAsk.drawPort : PublicAsk p).Returns before := draw_port_returns left

#print axioms PublicAsk.drawPort_returns

end StackGlue.Poll
