import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.StepClock

/-! # `choose_len` with a reply owed and nothing put off -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerStepClock (effNow stepped_eq)

set_option autoImplicit false

namespace TcpLayerQueue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s : Tcp M Bf Rn Rw Ow}

/-- With nothing put off it goes straight to the choice while replies are owed. -/
theorem choose_len_none_put_off (some_ : 0 < s.owed_len.val) (free : s.deferred_mask = 0#u8) (now : U64) :
    Tcp.choose_len mem s now =
      TcpEffect.Tcp.chooseOwing mem { s with clock := effNow s now } (effNow s now) := by
  have owing : s.owed_len > 0#usize := some_
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok,
    ite_eq_left (by simp [owing]), TcpLayerStepClock.step_clock_clockAt, bind_ok]
  simp only [uncurry_apply_pair, stepped_eq]
  rw [ite_eq_right (by simp [free]), bind_ok, ite_eq_left owing]

/-- It chooses the first reply when it is their turn. -/
theorem choose_len_first (ring : TcpLayerTopInv.OwedRing lw s) (some_ : 0 < s.owed_len.val)
    (turn : s.reply_last = false) (free : s.deferred_mask = 0#u8) {reply : Owed}
    (read : TcpLayerTopInv.owedAt lw s 0 = some reply) (now : U64) :
    Tcp.choose_len mem s now = ok (some (TcpEffect.wireLen reply),
      { s with clock := effNow s now, prepared := .Reset }) := by
  rw [choose_len_none_put_off some_ free]
  exact TcpEffect.Tcp.chooseOwing_first (s := { s with clock := effNow s now })
    ⟨ring.start_lt, ring.len_le⟩ some_ turn (by dsimp only; rw [free]; simp) read

end TcpLayerQueue
