import CoreProofs.Lemmas.RowsGrown
import TcpLayer.Lemmas.Settle.Swap
import TcpLayer.Top.Calls.ClosedWithFlight
import TcpLayer.Top.Join.SettleRel

/-! # The table of rows grows

The caller of the host may put more rows at the end of its table between two calls. A row that comes so is CLOSED and
has no memory. No clause of the relation tells such a row from a place without one, so the relation stays, with the log
and with what the host is configured with (`OpenResolutionRelWithSettle.grown`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopStart

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {rows : Rw} {added : List (conn.Conn Bf Rn)}

/-- `row` is as `Conn::closed_with_flight` makes it from memory that has no place. -/
def RowWithoutMemory (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) : Prop :=
  ∃ receive send early scoreboard flights,
    MemoryHas mem receive send early scoreboard ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ ∧
    conn.Conn.closed_with_flight mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      receive send early scoreboard flights = ok row

theorem RowWithoutMemory.fresh {row : conn.Conn Bf Rn} (made : RowWithoutMemory mem row) :
    InitialRowFacts laws ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ row ∧ row.orphaned = false := by
  obtain ⟨receive, send, early, scoreboard, flights, has, made⟩ := made
  obtain ⟨owned, clear⟩ := TcpEffect.closed_with_flight_clear made
  obtain ⟨_, again, on⟩ := TcpEffect.closed_with_flight_on mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst early scoreboard flights
    has.1.choose_spec.1 has.2.1.choose_spec.1
  cases Library.ok_inj (made.symm.trans again)
  have places : ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ = placesOf laws row :=
    MemoryHas.eq_placesOf laws (by rw [on.receive, on.send, on.early, on.sacked]; exact has)
  exact ⟨places ▸ initialRowFacts_of_reset laws (places ▸ ⟨Nat.zero_le _, Nat.zero_le _⟩) clear, owned⟩

theorem RowWithoutMemory.closed {row : conn.Conn Bf Rn} (laws : TcpStorageLaws mem) (made : RowWithoutMemory mem row) :
    row.state = .Closed :=
  (made.fresh (laws := laws)).1.state

/-- No OPEN numbered it, and no user let go of it. -/
theorem RowWithoutMemory.unnumbered {row : conn.Conn Bf Rn} (laws : TcpStorageLaws mem) (made : RowWithoutMemory mem row) :
    row.generation = 0#u64 ∧ row.orphaned = false :=
  (made.fresh (laws := laws)).imp_left (·.unnumbered)

/-- A longer table has the rows it had, in their places, and after them those that came. -/
theorem grown_slots (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (grown : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added) :
    (∀ i row, SlotSome mem s i row → SlotSome mem { s with rows } i row) ∧
      ∀ i row, SlotSome mem { s with rows } i row → SlotSome mem s i row ∨ row ∈ added := by
  obtain ⟨n, counted⟩ := counted
  obtain ⟨n', counted', longer, reads⟩ := grown n counted
  refine ⟨fun i row ⟨m, counted₁, inside, read⟩ => ?_, fun i row ⟨_, _, _, read⟩ => ?_⟩
  · cases Library.ok_inj (counted.symm.trans counted₁)
    exact ⟨n', counted', by omega, by rw [reads i, ite_eq_left inside]; exact read⟩
  · rw [reads i] at read
    split at read
    · exact .inl (slotSome_of_read laws ⟨n, counted⟩ read)
    · exact .inr (List.mem_of_getElem? (Library.ok_inj read))

private theorem top_grown {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (grown : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added)
    (without : ∀ row ∈ added, RowWithoutMemory mem row) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with rows } l h := by
  obtain ⟨_, -, ⟨before, -⟩, -, -⟩ := H.witness
  obtain ⟨n, counted, enough, none_⟩ := before.count_ok
  obtain ⟨n', counted', longer, reads⟩ := grown n counted
  have place {i row} (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row)) :
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) ∨
        n.val ≤ i.val ∧ row ∈ added := by
    rw [reads i] at read
    split at read
    · exact .inl read
    · exact .inr ⟨by omega, List.mem_of_getElem? (Library.ok_inj read)⟩
  refine TcpLayerSettle.swap_keeps rows s.prepared H
    ⟨n', counted', by omega, fun i past => none_ i (by omega)⟩ (fun m m' counted₁ counted₂ => ?_)
    (fun i row read => (place read).imp (⟨_, ·, .same, rfl⟩) fun ⟨past, member⟩ => ?_)
    (fun i row read => .inl ⟨row, ?_, .same⟩) (fun i row ⟨_, _, _, read⟩ g ungiven => ?_) rfl .refl
  · cases Library.ok_inj (counted.symm.trans counted₁)
    cases Library.ok_inj (counted'.symm.trans counted₂)
    omega
  · obtain ⟨_, counted₁, inside, -⟩ := slotSome_of_read laws ⟨n, counted⟩ read
    cases Library.ok_inj (counted.symm.trans counted₁)
    rw [reads i, ite_eq_left inside]
    exact read
  · rcases place read with read | ⟨past, member⟩
    · exact before.ungiven_places i row (slotSome_of_read laws ⟨n, counted⟩ read) g ungiven
    · exact (none_ i past g).trans (without row member).fresh.1.places.symm
  · rw [slotRecordId, none_ i past]
    exact (without row member).fresh.1

private theorem NamesOk.grown {settled : Nat → Nat → Prop} {after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (ok : NamesOk mem settled s l) (numbered : ∀ i, tcpNameId ⟨i, 0#u64⟩ ∉ HostForm.names (toHostLog l))
    (forth : ∀ i row, SlotSome mem s i row → SlotSome mem after i row)
    (back : ∀ i row, SlotSome mem after i row →
      SlotSome mem s i row ∨ row.generation = 0#u64 ∧ row.orphaned = false) : NamesOk mem settled after l :=
  { ok with
    names := fun nm => (ok.names nm).imp_right (.imp_right fun ⟨i, row, slot, holds⟩ => ⟨i, row, forth i row slot, holds⟩)
    numbered := fun i row slot given => (back i row slot).elim (ok.numbered i row · given) fun fresh =>
      absurd fresh.1 given
    released := fun i row slot gone => (back i row slot).elim (ok.released i row · gone) fun fresh =>
      nomatch gone.symm.trans fresh.2
    rows := fun i row slot => (back i row slot).elim (ok.rows i row) fun fresh =>
      .of_fresh fresh.1 fresh.2 fun ⟨_, member, _⟩ => numbered i (by
        have named := mem_names_of_conn_mem (Uniq.mem_subLog member)
        rwa [slotRecordId, fresh.1] at named) }

/-- More rows without memory at the end of the table keep the relation, with the same log. -/
theorem OpenResolutionRelWithSettle.grown {log : List TcpSettleEv} {h : List LayerEvSettle}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (grown : RowsGrown mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst s.rows rows added)
    (without : ∀ row ∈ added, RowWithoutMemory mem row) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu { s with rows } log h := by
  obtain ⟨kept, hBase, inv, named, waits, trace, agrees, accounted, held, lost, skips, leads⟩ := related
  obtain ⟨_, -, ⟨before, -⟩, -, -⟩ := inv.witness
  obtain ⟨forth, back⟩ := grown_slots laws (before.count_ok.imp fun _ found => found.1) grown
  have back i row slot := (back i row slot).imp_right fun member => (without row member).fresh (laws := laws)
  refine ⟨kept, hBase, top_grown inv grown without, named.grown (fun i member => ?_) forth fun i row slot =>
    (back i row slot).imp_right (.imp_left (·.unnumbered)), waits, trace, agrees, fun i row slot marked => ?_,
    ⟨held.named, fun i row token slot live => ?_⟩, lost, skips,
    ⟨fun i j row owing _ slot four slot' owes => ?_, leads.syns, leads.waits.of_same_log inv (.of_same rfl rfl rfl)
      fun i row slot four => ⟨row, (back i row slot).resolve_right fun fresh => ?_, .refl four⟩,
      fun i row slot => (back i row slot).elim (leads.known.settled ·) fun fresh => .of_rest fun _ => by
        simp [TcpRowKept.Opening, fresh.1.state],
      fun i row slot taken => leads.known.heeds ((back i row slot).resolve_right fun fresh =>
        nomatch fresh.1.state.symm.trans taken) taken⟩⟩
  · exact absurd (before.gen_mono i 0#u64 member).1 (by decide)
  · exact (back i row slot).elim (accounted i row · marked) fun fresh => absurd fresh.1.wait_v6 marked
  · exact (back i row slot).elim (held.marked i row token · live) fun fresh => absurd fresh.1.state live
  · have before := (back i row slot).resolve_right fun fresh => by rw [fresh.1.state] at four; exact four
    have before' := (back j owing slot').resolve_right fun fresh => by rw [fresh.1.reset] at owes; cases owes
    exact leads.free before four before' owes
  · rw [fresh.1.state] at four; exact four

end TcpLayerTopJoin
