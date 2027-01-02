import FictionetLayerTcpCounted.Tcp_row_waits_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import TcpLayer.Effect.Tcp.OwedWithin

/-! # Rounds of `Tcp.row_waits_loop`

One reply a round, read and its ends compared. A run that answers read no place past the ring, so its rounds are at
most twice the places. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem Tcp.row_waits_loop_rounds_le (self : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (nth : Std.Usize) {O : Nat}
    (hO : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok places → places.length ≤ O) :
    Bounded (Tcp.row_waits_loop mem self.rows self.owed self.owed_start self.owed_len self.owed_behind self.reply_last
      self.key self.cookies self.cookie_sent_at self.generation self.turn self.prepared self.built self.reports_owed
      self.advice_owed self.too_big self.device_mtu self.micros self.deferred_mask self.deferred_at self.text_untimed
      self.clock self.flows ends nth) ((2 * O - nth.val) * (1 + Tcp.owed_at.cost + same_ends.cost)) := by
  generalize left : 2 * O - nth.val = k
  induction k using Nat.strong_induction_on generalizing nth with
  | _ k ih =>
  subst left
  rw [Tcp.row_waits_loop]
  bound_ite
  · rename_i below
    unfold Counted.Bounded
    intro waits cost run
    obtain ⟨_, _, _, tick, run, cost0⟩ := Counted.run_bind_inv_explicit run
    have one := Bounded.tick.run_le tick
    obtain ⟨owed, _, _, read, run, cost1⟩ := Counted.run_bind_inv_explicit run
    have found := (Tcp.owed_at.bounded mem self nth).run_le read
    have within := TcpEffect.Tcp.owed_at_within_room hO ((Tcp.owed_at.erase mem self nth _).mpr ⟨_, read⟩)
    obtain ⟨next, more, nextVal⟩ := Loop.loopIndex_next nth self.owed_len below
    have step := Counted.mul_step (1 + Tcp.owed_at.cost + same_ends.cost) nextVal within
    have IH := ih _ (by omega) next rfl
    clear ih
    have rest : _ ≤ (2 * O - next.val) * (1 + Tcp.owed_at.cost + same_ends.cost) + same_ends.cost :=
      Bounded.run_le (by bound_done) run
    omega
  · bound_done

end fictionet_layer_tcp.Counted
