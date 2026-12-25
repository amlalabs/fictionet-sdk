import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Runs.RunHolds

/-! # The first run of ready octets over a call of the host's API

`RunHolds.call`: a RECEIVE takes from it what it answers (`takenBy`), and no other call shortens it. An OPEN leaves
the whole ring (`RunHolds.opened`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config}
  {s next : Tcp M Bf Rn Rw Ow} {i : Usize} {k : Nat}

/-- How many octets a call took from the place `i`: a RECEIVE says it. -/
def takenBy (question : TcpSettleCall) (answer : TcpSettleAnswer) (i : Usize) : Nat :=
  match question, answer with
  | .inl (call, _), .inl (told, _) => takenAt call told i
  | _, _ => 0

private theorem RunHolds.of_callRows {call answer} (holds : RunHolds mem config s i k)
    (fits : k ≤ config.receive_bytes.val) (inside : RunHolds mem config next i 0)
    (rows : CallRows mem s next call answer) : RunHolds mem config next i (k - takenAt call answer i) := by
  cases rows with
  | kept rows => exact holds.of_taken inside rows
  | opened _ _ others slot _ _ front =>
    exact (holds.of_but fits others fun row found => SlotSome.unique slot found ▸ front).mono (Nat.sub_le _ _)
  | @released who _ _ _ _ others prior _ slot holder =>
    refine RunHolds.mono (fun row found => ?_) (Nat.sub_le _ _)
    by_cases here : i = who.row
    · subst here
      obtain rfl := SlotSome.unique found slot
      exact (Nat.add_le_add_right holder.2.front k).trans (holds _ prior)
    · obtain ⟨old, before, same⟩ := others.back i row here found
      exact (Nat.add_le_add_right same.front k).trans (holds old before)

/-- A call of the API takes from the run of ready octets what it answers that it took. -/
theorem RunHolds.call (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (holds : RunHolds mem config s i k) (fits : k ≤ config.receive_bytes.val) (inside : RunHolds mem config next i 0)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem mtu).call s now question = ok (answer, next)) :
    RunHolds mem config next i (k - takenBy question answer i) := by
  match question with
  | .inr (.inl at_) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact holds.settle laws fits settle
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact holds.of_runs (.of_pull laws pull)
  | .inl (_, _) =>
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact holds.of_callRows fits inside (callRows_in_place laws counted inner)

/-- After an OPEN the whole receive ring lies ahead. -/
theorem RunHolds.opened (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {now : U64} {q : HostQ} {who : fictionet_interface_streams.tcp.TcpName} {out : List U8}
    (opens : opensCall q.1 = true)
    (run : (tcpHostApiWithSettleOn mem mtu).call s now (.inl q) = ok (.inl (.Named who, out), next)) :
    RunHolds mem config next who.row config.receive_bytes.val := fun row found => by
  obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
  obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
  obtain rfl := Sum.inl.inj said
  cases callRows_in_place laws counted inner with
  | kept _ unnamed => exact (unnamed opens who rfl).elim
  | opened answered _ _ slot _ _ front =>
    cases answered
    rw [SlotSome.unique found slot, front]
    simp
  | released _ answered => cases answered

#print axioms RunHolds.call
#print axioms RunHolds.opened

end TcpTop
