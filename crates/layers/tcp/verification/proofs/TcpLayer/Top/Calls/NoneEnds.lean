import TcpLayer.Effect.Tcp.SetDeviceMtu
import TcpLayer.Top.Join.InPlace.HeldTextWaits
import TcpLayer.Top.Join.Learned
import TcpLayer.Top.Join.RowsKeptResolution

/-! # The steps that end no connection

`NoneEnds mem before after`: each row after the step is let go, and in its state, as the row was before (`StandsAs`), and
owes a reset if that did. It holds of the calls that a stack makes without an arrival or a segment to send: a pull, a
lookup that failed, what TCP learned, the MTU of the device, the wait of held text, the word that it may send. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}

structure StandsAs (old row : conn.Conn Bf Rn) : Prop where
  orphaned : row.orphaned = old.orphaned
  state : row.incarnation.state = old.incarnation.state

def NoneEnds (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem after i row →
    ∃ old, SlotSome mem before i old ∧ StandsAs old row ∧ (row.reset = .None → old.reset = .None)

theorem NoneEnds.refl (s : Tcp M Bf Rn Rw Ow) : NoneEnds mem s s := fun _ row slot => ⟨row, slot, ⟨rfl, rfl⟩, id⟩

theorem NoneEnds.trans {a b c : Tcp M Bf Rn Rw Ow} (first : NoneEnds mem a b) (second : NoneEnds mem b c) :
    NoneEnds mem a c := fun i _ slot =>
  have ⟨mid, held, late, owed⟩ := second i _ slot
  have ⟨old, prior, early, owes⟩ := first i mid held
  ⟨old, prior, ⟨late.orphaned.trans early.orphaned, late.state.trans early.state⟩, owes ∘ owed⟩

theorem NoneEnds.of_rel {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (rel : RowsRel mem R before after)
    (back : ∀ i old row, R i old row → StandsAs old row ∧ (row.reset = .None → old.reset = .None)) :
    NoneEnds mem before after := fun i row slot =>
  have ⟨old, held, same⟩ := rel.back i row slot
  ⟨old, held, back i old row same⟩

theorem NoneEnds.of_rows (same : after.rows = before.rows) : NoneEnds mem before after :=
  .of_rel (RowsRel.of_rows (R := fun _ => Eq) (fun _ _ => rfl) same) fun _ _ _ same => same ▸ ⟨⟨rfl, rfl⟩, id⟩

theorem NoneEnds.of_learned {lesson} (run : (tcpLearns mem).learned before = ok (lesson, after)) :
    NoneEnds mem before after := by
  rw [learned_eq] at run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  exact .of_rows rfl

theorem NoneEnds.of_device_mtu {mtu : U32} (run : Tcp.set_device_mtu mem before mtu = ok after) :
    NoneEnds mem before after := by
  rw [TcpEffect.Tcp.set_device_mtu_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_rows rfl

theorem NoneEnds.of_unblocked (laws : TcpStorageLaws mem) (run : (tcpTakes mem).LayerInst.unblocked before = ok after) :
    NoneEnds mem before after :=
  .of_rel (.of_unblocked laws (R := fun old row => StandsAs old row ∧ (row.reset = .None → old.reset = .None))
    (fun _ => ⟨⟨rfl, rfl⟩, id⟩) (fun marked row => by
      obtain ⟨_, _, walked⟩ := TcpLayerTopTimersDeferred.walkRow_eq marked row
      rw [walked]
      exact ⟨⟨rfl, rfl⟩, id⟩) run) fun _ _ _ back => back

theorem NoneEnds.of_failed (laws : TcpStorageLaws mem) {now : U64} {token : U128}
    (run : (tcpTakes mem).LayerInst.failed_v6 before now token = ok after) : NoneEnds mem before after := by
  by_cases zero : token = 0#u128
  · subst zero
    obtain rfl := Library.ok_inj ((TcpEffect.failed_v6_zero mem before now).symm.trans run)
    exact .refl _
  · obtain ⟨count, countRead⟩ := TcpEffect.failed_v6_count mem (now := now) zero run
    obtain ⟨_, native, _, counted, _, reads⟩ := TcpEffect.failed_v6_effect mem laws.rows before now zero countRead
    obtain rfl := Library.ok_inj (native.symm.trans run)
    intro i row slot
    obtain ⟨old, held, rfl⟩ := (failed_slots laws.rows (counted.trans countRead.symm) reads i row).mp slot
    refine ⟨old, held, ?_⟩
    unfold TcpEffect.failIfWaiting
    split <;> exact ⟨⟨rfl, rfl⟩, id⟩

theorem NoneEnds.of_pull (laws : TcpStorageLaws mem) {now : U64} {up}
    (run : (tcpTakes mem).pull before now = ok (up, after)) : NoneEnds mem before after :=
  .of_rel (.of_pull laws run) fun _ _ _ ⟨_, same⟩ => by subst same; exact ⟨⟨rfl, rfl⟩, id⟩

theorem NoneEnds.of_held_text_waits (laws : TcpStorageLaws mem) {now : U64}
    (run : Tcp.held_text_waits mem before now = ok after) : NoneEnds mem before after :=
  .of_rel (held_text_waits_rows laws (R := fun _ old row => StandsAs old row ∧ (row.reset = .None → old.reset = .None))
    (fun _ _ => ⟨⟨rfl, rfl⟩, id⟩) (fun _ _ _ held => by
      obtain ⟨_, _, _, _, _, _, _, _, -, -, rfl⟩ := held.frame
      exact ⟨⟨rfl, rfl⟩, id⟩) run) fun _ _ _ back => back

#print axioms NoneEnds.of_unblocked
#print axioms NoneEnds.of_failed
#print axioms NoneEnds.of_pull
#print axioms NoneEnds.of_held_text_waits

end TcpTop
