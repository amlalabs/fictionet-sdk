import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.Seated
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Top.Join.Unopened

/-! # No step takes the row out of a place

`SeatsKept` of a call and of a settlement. A settlement of an unopened row lets it go: the row is CLOSED,
has no report to pull and owes no reset. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {before after : Tcp M Bf Rn Rw Ow}
  {at_ : Usize} {did : Bool}
  {sizes : Option RowPlaces}

theorem SeatsKept.trans {a b c : Tcp M Bf Rn Rw Ow} (first : SeatsKept mem a b) (second : SeatsKept mem b c) :
    SeatsKept mem a c :=
  ⟨fun i old slot => (first.row i old slot).elim (second.row i), fun n counted => second.count n (first.count n counted)⟩

theorem RowsRel.seats {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (step : RowsRel mem R before after) :
    SeatsKept mem before after :=
  ⟨fun i old slot => (step.forth i old slot).imp fun _ found => found.1, fun _ counted => step.count.trans counted⟩

theorem Cleared.seats (cleared : Cleared mem at_ before after) : SeatsKept mem before after := by
  refine ⟨fun i old slot => ?_, fun _ counted => cleared.count.trans counted⟩
  by_cases here : i = at_
  · subst here
    exact cleared.seat old slot
  · exact (cleared.others.forth i old here slot).imp fun _ found => found.1

theorem settle_seats (laws : TcpStorageLaws mem) (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) :
    SeatsKept mem before after := by
  have kept {n} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n) :
      SeatsKept mem before after := by
    rcases settle_rows laws ⟨n, counted⟩ run with ⟨_, rfl, _⟩ | ⟨_, cleared, _⟩ | ⟨_, _, _, step⟩
    · exact (HoldersKept.refl _).seats
    · exact cleared.seats
    · exact step.rows.seats
  exact ⟨fun i old slot => (kept slot.choose_spec.1).row i old slot, fun n counted => (kept counted).count n counted⟩

/-- A settlement of an unopened row lets it go. -/
theorem settle_unopened (laws : TcpStorageLaws mem) (run : settleWith mem memoryOf before at_ sizes = ok (did, after))
    (sized : SettleSized mem memoryOf sizes) (fits : LengthsFit sizes) {row : conn.Conn Bf Rn} (slot : SlotSome mem before at_ row) (unopened : TcpEffect.Unopened row) : did = true := by
  rcases settle_rows laws (slot.imp fun _ held => held.1) run with ⟨_, _, busy⟩ | ⟨did, _⟩ | ⟨did, _⟩
  · obtain ⟨_, _, _, read⟩ := slot
    exact (busy sized fits ⟨row, read, unopened.closed, unopened.reports, .inl unopened.reset⟩).elim
  all_goals exact did

theorem SeatsKept.of_call (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call before now question = ok (answer, after)) :
    SeatsKept mem before after := by
  match question with
  | .inl (_, _) =>
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (callRows_in_place laws counted inner).seats
  | .inr (.inl (_, _)) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact settle_seats laws settle
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (RunsKept.of_pull laws pull).holders.seats

end TcpLayerTopJoin
