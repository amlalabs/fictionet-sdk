import TcpLayer.Lemmas.Close.Spec.AbortAtSpec
import TcpLayer.Top.Calls.NoneEnds
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.SettleOthers

/-! # A row that no program holds

The program let its connection go, or the row is CLOSED. So it is after an ABORT by place and after a RELEASE that TCP
took. It stays so while the row is held as it was, and through a settlement. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {now : U64} {old row : conn.Conn Bf Rn}

def GivenUp (row : conn.Conn Bf Rn) : Prop := row.orphaned = true ∨ row.incarnation.state = .Closed

theorem GivenUp.held_as (given : GivenUp old) (held : HeldAs old row) : GivenUp row :=
  given.imp held.orphaned.trans held.closed

theorem GivenUp.stands (given : GivenUp old) (stands : StandsAs old row) : GivenUp row :=
  given.imp stands.orphaned.trans stands.state.trans

theorem abort_at_given_up (laws : TcpStorageLaws mem) {said : Option Bool}
    (run : stream.Tcp.abort_at mem before now at_ = ok (said, after)) (slot : SlotSome mem after at_ row) : GivenUp row := by
  obtain ⟨_, _, _, read⟩ := slot
  unfold stream.Tcp.abort_at at run
  obtain ⟨⟨_, clocked⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨found, back⟩, select, run⟩ := Library.bind_ok_inv run
  cases found with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨_, _, was, lent⟩ := laws.rows.1 clocked.rows at_
    cases Library.ok_pair_inj (lent.symm.trans select) |>.1
    rw [laws.rows.2.2.2 _ _ _ select] at read
    cases Library.ok_inj (was.symm.trans read)
  | some found =>
    have wrote new : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some new)) at_ = ok (some new) :=
      ((laws.rows.2.1 _ _ _ _ select _).2 at_).trans (ite_eq_left rfl)
    obtain ⟨⟨_, _⟩, state, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · rename_i over
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      cases Library.ok_inj ((wrote _).symm.trans read)
      cases is : found.incarnation.state <;> rw [is] at state <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj state <;> first
        | exact .inr rfl
        | exact .inl over
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨ticked, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, abort, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      cases Library.ok_inj ((wrote _).symm.trans read)
      obtain ⟨_, _, again, over, live⟩ := TcpLayerTopCloseSpec.abort_spec _ _ _ _ ticked
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans abort)
      by_cases closed : ticked.state = .Closed
      · exact .inr ((over closed).2 ▸ closed)
      · exact .inr ((live closed).2.1 ▸ rfl)

theorem release_given_up (laws : TcpStorageLaws mem) {nm : fictionet_interface_streams.tcp.TcpName}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    (run : Tcp.host_call mem before now (.Release nm) = ok (.Taken, after)) (slot : SlotSome mem after nm.row row) :
    GivenUp row := by
  cases callRows_host_call laws counted run with
  | kept _ _ over => cases (over nm rfl rfl).1
  | opened answered => cases answered
  | released asked _ _ _ _ held holder =>
    cases asked
    cases SlotSome.unique held slot
    exact .inl holder.1

theorem settle_given_up (laws : TcpStorageLaws mem) {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
    {sizes : Option RowPlaces} {did : Bool} (given : ∀ row, SlotSome mem before at_ row → GivenUp row)
    (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) (row) (slot : SlotSome mem after at_ row) :
    GivenUp row := by
  have counted := slot.imp fun _ held => (settle_others laws run).count.symm.trans held.1
  rcases settle_rows laws counted run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩ | ⟨-, -, -, step⟩
  · exact given row slot
  · exact .inr (cleared.closed row slot)
  · obtain ⟨old, prior, held⟩ := step.kept.holders.back at_ row slot
    exact (given old prior).held_as held

#print axioms abort_at_given_up
#print axioms release_given_up

end TcpTop
