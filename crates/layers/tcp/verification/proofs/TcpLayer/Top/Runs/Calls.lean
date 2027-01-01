import TcpLayer.Top.Answers.Receive
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Runs.Read

/-! # The first run of ready octets over a call of the host's API

`RunHolds.call`: a RECEIVE takes from it the octets it gives (`takenBy`), and no other call shortens it. An OPEN leaves
the whole ring (`RunHolds.opened`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {places : RowPlaces} {s next : Tcp M Bf Rn Rw Ow} {nm : fictionet_interface_streams.tcp.TcpName} {k : Nat}

/-- How many octets a call took from the place `i`: a RECEIVE says it. -/
def takenBy (question : TcpSettleCall) (answer : TcpSettleAnswer) (i : Usize) : Nat :=
  match question, answer with
  | .inl (.ReceiveRead who _, _), .inl (.Received count, out) => if i = who.row then (out.take count.val).length else 0
  | _, _ => 0

/-- A RECEIVE gives the octets it says. -/
private theorem received_length {key cookieKey mtu log h} (rel : TcpRel mem laws config key cookieKey mtu s log h)
    {now : U64} {who : fictionet_interface_streams.tcp.TcpName} {asked count : Usize} {data : Slice U8} {out : List U8}
    (run : inPlaceCall mem s now (.ReceiveRead who asked, data) = ok ((.Received count, out), next)) :
    count.val ≤ out.length := by
  obtain ⟨⟨first, second⟩, runs, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
  obtain ⟨said, -⟩ := Library.ok_pair_inj run
  cases said
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok] at called
  change Tcp.host_receive mem (TcpLayerStepClock.stepped s now) _ who asked = _ at called
  have same : (TcpLayerStepClock.stepped s now).rows = s.rows := congrArg (·.rows) (TcpLayerStepClock.stepped_eq s now)
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  obtain ⟨place, back, read, lent⟩ := laws.rows.1 s.rows who.row
  cases place with
  | none =>
    rw [TcpEffect.Tcp.host_receive_eq, same, lent, Std.bind_ok, Std.uncurry_apply_pair] at called
    cases (Library.ok_pair_inj called).1
  | some row =>
    obtain ⟨other, owned⟩ := TcpLayerAnswers.receive_answer rows.rows same
      (slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read) called
    by_cases owns : TcpEffect.ownsName row who.generation
    · cases why : TcpEffect.receiveRefusal row with
      | some e =>
        obtain ⟨_, -, is⟩ := (owned owns).1 e why
        cases is
      | none =>
        obtain ⟨_, is, size⟩ := (owned owns).2 why
        cases is
        exact (size.trans_le (Nat.min_le_right _ _)).trans_eq (owned_runs rel read owns runs).2.symm
    · cases other owns

private theorem RunHolds.of_callRows {call answer} (holds : RunHolds mem places s nm k)
    (fits : k ≤ places.receive_bytes.val) (inside : RunHolds mem places next nm 0)
    (rows : CallRows mem s next call answer) : RunHolds mem places next nm (k - takenAt call answer nm.row) := by
  cases rows with
  | kept rows => exact holds.of_taken inside rows
  | opened _ _ others slot _ _ front =>
    exact (holds.of_but fits others fun row found => SlotSome.unique slot found ▸ front).mono (Nat.sub_le _ _)
  | @released who _ _ _ _ others prior _ slot holder =>
    refine RunHolds.mono (fun row found own open_ => ?_) (Nat.sub_le _ _)
    by_cases here : nm.row = who.row
    · rw [here] at found
      obtain rfl := SlotSome.unique found slot
      have named := (UScalar.eq_of_val_eq holder.2.generation.symm).trans own
      exact (Nat.add_le_add_right holder.2.front k).trans (holds _ (here ▸ prior) named fun spent =>
        open_ ⟨holder.2.closed spent.1, fun owned => nomatch holder.1.symm.trans owned⟩)
    · obtain ⟨old, before, same⟩ := others.back nm.row row here found
      exact (Nat.add_le_add_right same.front k).trans
        (holds old before (same.generation.symm.trans own) (open_before same.toHeldAs open_))

/-- A call of the API takes from the run of ready octets what it answers that it took. -/
theorem RunHolds.call (laws : TcpStorageLaws mem) {key cookieKey mtu log h}
    (rel : TcpRel mem laws config key cookieKey mtu s log h) (holds : RunHolds mem places s nm k)
    (fits : k ≤ places.receive_bytes.val) (inside : RunHolds mem places next nm 0)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call s now question = ok (answer, next)) :
    RunHolds mem places next nm (k - takenBy question answer nm.row) := by
  match question with
  | .inr (.inl (_, _)) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact holds.settle laws fits settle
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact holds.of_runs (.of_pull laws pull)
  | .inl (call, _) =>
    obtain ⟨⟨⟨said, _⟩, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨-, _, base, -⟩ := id rel
    obtain ⟨_, _, rows, -⟩ := base.witness
    have left := holds.of_callRows fits inside (callRows_in_place laws (rows.rows.count_ok.imp fun _ => And.left) inner)
    refine left.mono (Nat.sub_le_sub_left ?_ k)
    cases call with
    | ReceiveRead =>
      cases said with
      | Received =>
        refine le_of_eq ?_
        simp only [takenAt, takenBy, List.length_take, min_eq_left (received_length rel inner)]
      | _ => exact Nat.zero_le _
    | _ => exact Nat.zero_le _

/-- After an OPEN the whole receive ring lies ahead. -/
theorem RunHolds.opened (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {now : U64} {q : HostQ} {who : fictionet_interface_streams.tcp.TcpName} {out : List U8}
    (opens : opensCall q.1 = true)
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call s now (.inl q) = ok (.inl (.Named who, out), next)) :
    RunHolds mem places next who places.receive_bytes.val := fun row found _ _ => by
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

/-- A RECEIVE of no more octets than wait takes that many from the run at the row of its name. -/
theorem takenBy_receive (laws : TcpStorageLaws mem) {row : conn.Conn Bf Rn}
    (ring : RingWf (bufLaw laws) row.recv_buffer) {count : Usize} (held : count.val ≤ row.recv_buffer.len.val)
    (i : Usize) (data : Slice U8) :
    takenBy (.inl (.ReceiveRead nm count, data))
      (.inl (.Received count, TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer)) i =
        if i = nm.row then count.val else 0 := by
  simp only [takenBy, List.length_take, TcpLayerTopDataRing.ringBytes_length _ _ ring, min_eq_left held]

#print axioms RunHolds.call
#print axioms RunHolds.opened

end TcpTop
