import TcpLayer.Top.Wake.Now
import TcpLayer.Top.Wake.PutOff

/-! # Before the host wakes, the first reset it owes waits for the layer below

RFC 9293 3.10.7.1 and 3.5.2: the resets the host owes leave in order. At a time before the wake the first of them, a
reply or the reset of an ABORT, is one the layer below put off at the host's clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64} {t : Nat}

private theorem asleep (run : (tcpTakes mem).LayerInst.wake s = ok w) (later : t < w.val) :
    (tcpTakes mem).LayerInst.wake s ≠ ok 0#u64 := fun zero => by
  rw [Library.ok_inj (run.symm.trans zero)] at later; exact absurd later (Nat.not_lt_zero _)

/-- A reset in the ring is put off: `DEFERRED_OWED` is the mark of the first one alone. -/
theorem owed_put_off (run : (tcpTakes mem).LayerInst.wake s = ok w) (later : t < w.val) (waits : s.owed_len > 0#usize) :
    ResetPutOff s :=
  ⟨by_contra fun moved => asleep run later (wake_deferred_clock_moved_reset mem waits moved),
    fun free => asleep run later (wake_owed_reset mem (TcpEffect.chosenOwed_first free ▸ waits))⟩

/-- The first reset still owed is put off. -/
theorem nothing_left_reset (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (later : t < w.val) {st : OwedState}
    (state : owedState (project l) = some st) {q : QueuedReply} {rest : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) :
    ResetPutOff s := by
  obtain ⟨-, _, inv, -⟩ := id rel
  obtain ⟨_, same, length, -, -, aborts, -⟩ := inv.toRel.host_queue.owed_match
  obtain rfl := Option.some.inj (state.symm.trans same)
  refine owed_put_off run later ?_
  by_contra none_
  have empty : s.owed_len.val = 0 := Nat.eq_zero_of_not_pos none_
  have noReply : st.replies = [] := List.eq_nil_of_length_eq_zero (length.trans empty)
  -- An abort reset stands on a CLOSED row, which the layer below never puts off.
  cases waiting : st.aborts with
  | nil => rw [noReply, waiting] at first; cases first
  | cons p _ =>
    obtain ⟨i, row, _, _, _, _, _, _, _, present, -, reset, -⟩ :=
      aborts p.1 p.2 (by rw [waiting]; exact List.mem_cons_self)
    have reset : row.reset ≠ conn.Reset.None := by rw [reset]; exact nofun
    obtain ⟨_, -, rows, -, due⟩ := inv.toRel.witness
    have closed : row.incarnation.state = .Closed := by
      by_contra open_; exact reset (rows.live_no_reset i row present open_)
    have free := ((rows.slot_wf i row present).closed closed).2.2
    obtain ⟨count, counted, inside, found⟩ := id present
    refine asleep run later (wake_ready_row rel counted inside found (due.pending_reset_tracked i row present reset)
      (.inr (UScalar.eq_of_val_eq ((UScalar.val_and _ _).trans free)))
      (.inr ⟨reset, .inr ⟨_, (owedLaw laws).as_ref s.owed, ?_⟩⟩))
    have room := inv.toRel.clock_inv.owed_cap_pos
    change s.owed_len.val < _
    rw [empty]
    exact room

end TcpTop
