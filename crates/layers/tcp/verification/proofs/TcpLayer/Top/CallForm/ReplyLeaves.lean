import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Top.CallForm.ClosedStep

/-! # A chosen reset is sent, refused or put off, on a host whose rows are all closed -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow stepped stepped_eq)
open TcpLayerTopInv (ChosenReply OwedRing)
open TcpEffect (chosenOwed)

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow Secret : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst}
  {s : Tcp M Bf Rn Rw Ow} {o : Owed} {now : U64}

private theorem stepped_settled (settled : effNow s now = s.clock) : stepped s now = s := by
  rw [stepped_eq, settled]

/-- `emit` writes the chosen reset, which leaves the queue. -/
theorem emit_closed (ring : OwedRing lw s) (chosen : ChosenReply lw s o)
    (prepared : s.prepared = .Reset) (reset : o.syn_mss = 0#u16)
    (settled : effNow s now = s.clock) {out : Slice U8} (room : out.length = (owedLen o).val) :
    ∃ s' out', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out =
        ok (s', out') ∧ ReplyLeft lw s s' ∧ out'.length = (owedLen o).val ∧
      octsN out'.val = owedBytes o := by
  obtain ⟨_, _, _, take, taken⟩ := TcpEffect.Tcp.take_owed_spec ring chosen.below chosen.read
  obtain ⟨out', write, size, octets⟩ := write_reset_closed reset take room
  refine ⟨_, out', ?_, ⟨_, _, _, taken, rfl⟩, size, octets⟩
  rw [TcpEffect.Tcp.layer_emit_not_row out (by simp [prepared]), TcpEffect.Tcp.write_chosen_eq, TcpLayerStepClock.step_clock_eq,
    stepped_settled settled, bind_ok]
  simp only [uncurry_apply_pair, prepared, write, bind_ok]

private theorem unsent_chosen_closed (ring : OwedRing lw s) (chosen : ChosenReply lw s o)
    (prepared : s.prepared = .Reset) (settled : effNow s now = s.clock) :
    ∃ s', Tcp.unsent_chosen mem s now = ok s' ∧ ReplyLeft lw s s' := by
  obtain ⟨_, _, _, take, taken⟩ := TcpEffect.Tcp.take_owed_spec ring chosen.below chosen.read
  exact ⟨_, TcpEffect.Tcp.unsent_chosen_reset prepared (by rw [stepped_settled settled]; exact take),
    _, _, _, taken, rfl⟩

/-- A refused reset leaves the queue. -/
theorem unsent_closed (ring : OwedRing lw s) (chosen : ChosenReply lw s o)
    (prepared : s.prepared = .Reset) (settled : effNow s now = s.clock) (why : Nr) :
    ∃ s', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s now why =
      ok s' ∧ ReplyLeft lw s s' := by
  rw [TcpEffect.Tcp.layer_unsent_not_row mem s now why (by simp [prepared])]
  exact unsent_chosen_closed ring chosen prepared settled

variable {cfgOf : Secret → TcpProtoSpec.HostForm.NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : TcpProtoSpec.EndpointConfig}
  {cap : Nat} {n : Usize} {s₀ : Tcp M Bf Rn Rw Ow} {rowsOk : Rw → Prop}
  {q : List QueuedReply} {l : List (CallsEv Msg)}
  {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr)}

/-- A reset put off waits in the queue. At the clock's ceiling no later time comes: it is the
first of the queue, and dropped. -/
theorem ClosedHost.deferred
    (host : ClosedHost mem lw cap n s₀ (form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk q s l h)
    (start : s₀.clock.val < seq.FAR.val - 1) (chosen : ChosenReply lw s o)
    (prepared : s.prepared = .Reset) (settled : effNow s now = s.clock)
    (fresh : s.deferred_mask ≠ 0#u8 → s.deferred_at = s.clock) :
    ∃ s' e, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem s now =
        ok s' ∧
      OwnEvent ((form Msg cfgOf secret tolPpm cfg).clock l now) e ∧
      topRel mem lw cap n s₀ (form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk s' (l ++ [e]) h := by
  rw [TcpEffect.Tcp.layer_deferred_eq]
  by_cases early : (effNow s now).val < seq.FAR.val - 1
  · have run := TcpLayerTopTimersChosen.deferred_chosen_reset mem s now prepared early
    rw [stepped_settled settled] at run
    have mask : s.deferred_mask ||| DEFERRED_OWED = DEFERRED_OWED := by
      rcases host.putOff with free | ⟨waits, -⟩
      · rw [free, DEFERRED_OWED_eq]; decide
      · rw [waits, DEFERRED_OWED_eq]; decide
    refine ⟨_, _, run, .tick, q, ?_⟩
    rw [← List.append_nil h]
    exact host.step (left := q) .tick rfl ⟨rfl, rfl, rfl⟩ .nil host.rows host.rowsHold host.reports
      (.inr ⟨mask, Nat.zero_lt_of_lt chosen.below, early⟩) (host.queue.frame rfl rfl rfl)
      (Nat.le_max_right _ _)
  · have late := Nat.le_of_not_lt early
    obtain ⟨s', run, gone⟩ := unsent_chosen_closed host.queue.ring chosen prepared settled
    rw [← TcpLayerTopTimersChosen.deferred_chosen_reset_ceiling mem s now prepared late] at run
    have free : s.deferred_mask = 0#u8 := host.putOff.resolve_right fun ⟨waits, _, before⟩ => by
      rw [fresh (by rw [waits, DEFERRED_OWED_eq]; decide), ← settled] at before
      exact early before
    have first : (chosenOwed s).val = 0 := by
      rw [TcpEffect.chosenOwed_first (by rw [free]; simp)]; rfl
    have ceiling := TcpLayerTopClock.clock_ceiling _ host.clock start
      (late.trans (TcpLayerStepClock.effNow_val s now).le)
    refine ⟨s', _, run, .dropped, ?_⟩
    rw [← List.append_nil h]
    refine host.replyLeft chosen.below gone .dropped ?_ ⟨rfl, rfl, rfl⟩ .nil
    have some_ : q ≠ [] := fun none_ => by
      have length_ := host.queue.q_len
      rw [none_] at length_
      have := chosen.below
      simp at length_
      omega
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil some_
    rw [first, owedStep, ite_eq_left ceiling]
    rfl

end TcpLayerTop
