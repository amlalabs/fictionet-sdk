import TcpLayer.Top.Calls.RowOver
import TcpLayer.Top.Join.InPlace.HeldTextWaits
import TcpLayer.Top.Join.Learned
import TcpLayer.Top.Join.RowsKeptResolution

/-! # The steps that end no connection

`OverBack mem before after`: a row with nothing left after the step had nothing left before it. It holds of the calls
that a stack makes without an arrival or a segment to send: a pull, a lookup that failed, what TCP learned, the MTU of
the device, the wait of held text. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}

def OverBack (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem after i row → RowOver row → ∃ old, SlotSome mem before i old ∧ RowOver old

theorem OverBack.refl (s : Tcp M Bf Rn Rw Ow) : OverBack mem s s := fun _ row slot over => ⟨row, slot, over⟩

theorem OverBack.trans {a b c : Tcp M Bf Rn Rw Ow} (first : OverBack mem a b) (second : OverBack mem b c) :
    OverBack mem a c := fun i _ slot over =>
  have ⟨mid, held, still⟩ := second i _ slot over
  first i mid held still

theorem OverBack.of_rel {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (rel : RowsRel mem R before after)
    (back : ∀ i old row, R i old row → RowOver row → RowOver old) : OverBack mem before after := fun i row slot over =>
  have ⟨old, held, same⟩ := rel.back i row slot
  ⟨old, held, back i old row same over⟩

theorem OverBack.of_rows (same : after.rows = before.rows) : OverBack mem before after :=
  .of_rel (RowsRel.of_rows (R := fun _ => Eq) (fun _ _ => rfl) same) fun _ _ _ same over => same ▸ over

theorem OverBack.of_learned {lesson} (run : (tcpLearns mem).learned before = ok (lesson, after)) :
    OverBack mem before after := by
  rw [learned_eq] at run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  exact .of_rows rfl

theorem OverBack.of_device_mtu {mtu : U32} (run : Tcp.set_device_mtu mem before mtu = ok after) :
    OverBack mem before after := by
  rw [TcpEffect.Tcp.set_device_mtu_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_rows rfl

theorem OverBack.of_failed (laws : TcpStorageLaws mem) {now token : U64}
    (run : (tcpTakes mem).LayerInst.failed_v6 before now token = ok after) : OverBack mem before after := by
  by_cases zero : token = 0#u64
  · subst zero
    obtain rfl := Library.ok_inj ((TcpEffect.failed_v6_zero mem before now).symm.trans run)
    exact .refl _
  · obtain ⟨count, countRead⟩ := TcpEffect.failed_v6_count mem (now := now) zero run
    obtain ⟨_, native, _, counted, _, reads⟩ := TcpEffect.failed_v6_effect mem laws.rows before now zero countRead
    obtain rfl := Library.ok_inj (native.symm.trans run)
    intro i row slot over
    obtain ⟨old, held, rfl⟩ := (failed_slots laws.rows (counted.trans countRead.symm) reads i row).mp slot
    refine ⟨old, held, ?_⟩
    unfold TcpEffect.failIfWaiting at over
    split at over <;> exact over

theorem OverBack.of_pull (laws : TcpStorageLaws mem) {now : U64} {up}
    (run : (tcpTakes mem).pull before now = ok (up, after)) : OverBack mem before after :=
  .of_rel (.of_pull laws run) fun _ _ _ ⟨_, same⟩ over => by subst same; exact over

theorem OverBack.of_held_text_waits (laws : TcpStorageLaws mem) {now : U64}
    (run : Tcp.held_text_waits mem before now = ok after) : OverBack mem before after :=
  .of_rel (held_text_waits_rows laws (R := fun _ old row => RowOver row → RowOver old) (fun _ _ => id)
    (fun _ _ _ _ first second over => first (second over)) (fun _ row over => by
      obtain ⟨_, _, _, -, shape, -⟩ := TcpEffect.heldRow_shape (TcpLayerStepClock.effNow before now) row
      rwa [shape] at over) run) fun _ _ _ back => back

#print axioms OverBack.of_failed
#print axioms OverBack.of_pull
#print axioms OverBack.of_held_text_waits

end TcpTop
