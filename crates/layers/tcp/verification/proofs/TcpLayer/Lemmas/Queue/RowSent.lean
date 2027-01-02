import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Queue.QueueStays
import TcpLayer.Lemmas.Queue.ReplyOrRow

/-! # A segment of a row leaves the replies owed

It goes, is refused, or is put off: the queue stays as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerQueue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {now : U64}
  {at_ : Usize} {chosen : Prepared}

/-- The queue of the replies owed. -/
private abbrev queue (s : Tcp M Bf Rn Rw Ow) : Ow × Usize × Usize := (s.owed, s.owed_start, s.owed_len)

private theorem deferred_queue (row : s.prepared = .Row at_) (run : Tcp.deferred_chosen mem s now = ok t) : queue t = queue s := by
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at run
  simp only [uncurry_apply_pair, TcpLayerStepClock.stepped_eq, row] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run <;> (obtain rfl := Library.ok_inj run; rfl)

private theorem unsent_chosen_queue (row : s.prepared = .Row at_) (run : Tcp.unsent_chosen mem s now = ok t) :
    queue t = queue s := by
  rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at run
  simp only [uncurry_apply_pair, TcpLayerStepClock.stepped_eq, row] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run <;> (obtain rfl := Library.ok_inj run; rfl)

private theorem too_large_queue {limit : icmp.Limit} (row : s.prepared = .Row at_)
    (run : Tcp.too_large_chosen mem s now limit = ok t) : queue t = queue s := by
  rw [TcpEffect.Tcp.too_large_chosen_eq, row] at run
  obtain ⟨⟨conn, _⟩, _, run⟩ := Library.bind_ok_inv run
  rw [uncurry_apply_pair] at run
  cases conn with
  | none => exact (unsent_chosen_queue (at_ := at_) (by exact rfl) run).trans rfl
  | some conn =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
      rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq] at clock
      cases Library.ok_inj clock
      cases Library.ok_inj run
      rfl
    · exact (unsent_chosen_queue (at_ := at_) (by exact rfl) run).trans rfl

private theorem stays_of_queue (same : queue t = queue s) : TcpEffect.QueueStays mem s t := by
  obtain ⟨owed, rest⟩ := Prod.mk.inj same
  obtain ⟨start, len⟩ := Prod.mk.inj rest
  exact .of_same owed start len

private theorem grown_queue (run : Tcp.grow_sent mem s chosen = ok t) : queue t = queue s := by
  rw [TcpEffect.Tcp.grow_sent_rest mem run]

/-- The segment of the row was put off. -/
theorem stays_of_deferred (row : s.prepared = .Row at_) (run : (tcpTakes mem).LayerInst.deferred s now = ok t) :
    TcpEffect.QueueStays mem s t :=
  stays_of_queue (deferred_queue row ((TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans run))

/-- The segment of the row was put off, and waits for the address of its next hop. -/
theorem stays_of_waiting {marked : Tcp M Bf Rn Rw Ow} {token : U128} (row : s.prepared = .Row at_)
    (marks : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok marked)
    (run : (tcpTakes mem).LayerInst.deferred marked now = ok t) : TcpEffect.QueueStays mem s t := by
  obtain rfl | ⟨_, _, _, _, rfl⟩ := TcpEffect.waiting_v6_effect mem marks
  · exact stays_of_deferred row run
  · refine .trans ?_ (stays_of_deferred (at_ := at_) (by exact row) run)
    exact .of_same rfl rfl rfl

/-- The segment of the row went. -/
theorem stays_of_emit {out out' : Slice U8} (row : s.prepared = .Row at_)
    (run : (tcpTakes mem).LayerInst.emit s now out = ok (t, out')) : TcpEffect.QueueStays mem s t := by
  obtain ⟨owed, start, len, -⟩ := emit_row row run
  exact .of_same owed start len

/-- The segment of the row was refused. -/
theorem stays_of_unsent {why : Nr} (row : s.prepared = .Row at_) (run : (tcpTakes mem).LayerInst.unsent s now why = ok t) :
    TcpEffect.QueueStays mem s t := by
  obtain ⟨_, run, grow⟩ := TcpEffect.Tcp.layer_unsent_ok.mp run
  refine stays_of_queue ((grown_queue grow).trans ?_)
  cases why with
  | TooLarge => exact too_large_queue row run
  | Arguments | NoRoute => simp only [TcpEffect.Tcp.refusedChosen, row] at run; exact deferred_queue row run
  | LocalNetwork => exact unsent_chosen_queue row run
  | AddressUnreachable6 =>
    simp only [TcpEffect.Tcp.refusedChosen, row] at run
    obtain ⟨⟨_, _, _⟩, moved, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, moved⟩ := Library.bind_ok_inv moved
    obtain ⟨⟨_, _⟩, _, moved⟩ := Library.bind_ok_inv moved
    cases Library.ok_inj moved
    exact (unsent_chosen_queue (at_ := at_) (by exact rfl) run).trans rfl

end TcpLayerQueue
