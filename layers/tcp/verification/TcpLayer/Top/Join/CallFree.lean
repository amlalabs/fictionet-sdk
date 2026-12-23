import TcpLayer.Top.Join.NamesSettle

/-! # A call on a name that no row holds is answered "connection does not exist" -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}

/-- The name that a call is on; an OPEN is on none. -/
def calledName : fictionet_interface_streams.tcp.TcpHostCall → Option fictionet_interface_streams.tcp.TcpName
  | .OpenActive .. | .OpenPassive .. => none
  | .SendWritten nm _ _ | .ReceiveRead nm _ | .Close nm | .Release nm | .Abort nm | .Status nm
  | .Set nm _ => some nm

/-- No row holds the name for its application. -/
def Free (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (who : fictionet_interface_streams.tcp.TcpName) : Prop :=
  ∀ row, SlotSome mem s who.row row → ¬ TcpEffect.ownsName row who.generation

/-- The host answers a call on such a name by itself: the connection does not exist
(RFC 9293 3.10.2 to 3.10.6, CLOSED STATE). -/
theorem host_call_free (laws : TcpStorageLaws mem) {who : fictionet_interface_streams.tcp.TcpName}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    (free : Free mem before who) {now : U64} {c : fictionet_interface_streams.tcp.TcpHostCall}
    (asked : calledName c = some who) {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem before now c = ok (x, after)) : x = .Refused .ConnectionDoesNotExist := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have rows := (step_clock_rows clock).1
  -- The guard of a row that is read is false.
  have stale : ∀ {row : conn.Conn Bf Rn},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows who.row = ok (some row) →
      (!row.orphaned && decide (row.generation = who.generation)) = false := fun {row} read =>
    Bool.eq_false_of_not_eq_true fun owned => free row
      (slotSome_of_read laws counted (rows ▸ read)) ((TcpEffect.matchesName_iff row who.generation).mp owned)
  have staleMut : ∀ {row : conn.Conn Bf Rn} {back},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows who.row = ok (some row, back) →
      (!row.orphaned && decide (row.generation = who.generation)) = false := fun {row back} select => by
    obtain ⟨entry, _, read, again⟩ := laws.rows.1 s1.rows who.row
    obtain rfl : entry = some row := congrArg Prod.fst (Library.ok_inj (again.symm.trans select))
    exact stale read
  cases c <;> dsimp only at run <;> cases asked
  case Status =>
    obtain ⟨answer, status, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
    rw [TcpEffect.Tcp.host_status_eq] at status
    obtain ⟨o, read, status⟩ := Library.bind_ok_inv status
    cases o with
    | none => exact (Library.ok_inj status).symm
    | some row =>
      simp only [conn.Conn.matches_name_eq, stale read, bind_ok] at status
      exact (Library.ok_inj status).symm
  case Release =>
    rw [TcpEffect.Tcp.host_release_eq] at run
    obtain ⟨⟨o, back⟩, named, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases o with
    | none => exact (Library.ok_pair_inj run).1.symm
    | some row =>
      have owned := TcpEffect.named_mut_live named
      cases (TcpEffect.named_mut_effect mem s1 _ _ _).mp named with
      | live select _ =>
        exact (Bool.eq_false_iff.mp (staleMut select) ((TcpEffect.matchesName_iff row _).mpr owned.2)).elim
  case Set setting =>
    have opens := run
    rw [TcpEffect.Tcp.host_set_eq] at opens
    obtain ⟨⟨o, back⟩, select, opens⟩ := Library.bind_ok_inv opens
    simp only [uncurry_apply_pair] at opens
    cases o with
    | none => exact (Library.ok_pair_inj opens).1.symm
    | some row =>
      have unowned : ¬ TcpEffect.ownsName row who.generation := fun owned =>
        Bool.eq_false_iff.mp (staleMut select) ((TcpEffect.matchesName_iff row who.generation).mpr owned)
      rw [TcpLayerHostSet.host_set_refused mem s1 now1 who _ select (.inl unowned)] at run
      exact (Library.ok_pair_inj run).1.symm
  all_goals
    first
      | rw [TcpEffect.Tcp.host_send_eq] at run
      | rw [TcpEffect.Tcp.host_receive_eq] at run
      | rw [TcpEffect.Tcp.host_close_eq] at run
      | rw [TcpEffect.Tcp.host_abort_eq] at run
    obtain ⟨⟨o, back⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases o with
    | none => exact (Library.ok_pair_inj run).1.symm
    | some row =>
      simp only [conn.Conn.matches_name_eq, staleMut select, bind_ok] at run
      exact (Library.ok_pair_inj run).1.symm

private theorem send_room_counted (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {slot : fictionet_interface_streams.tcp.TcpName} {room back}
    (run : stream.Tcp.send_room mem before slot = ok (room, back)) (written : Option (Slice U8 × Slice U8)) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back written).rows = ok n := by
  have named : ∀ {o restore}, stream.Tcp.named_mut mem before slot = ok (o, restore) → ∀ r,
      ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (restore r).rows = ok n := by
    intro o restore named r
    cases (TcpEffect.named_mut_effect mem before slot _ _).mp named with
    | missing select => dsimp only; rw [laws.rows.2.2.2 _ _ _ select]; exact counted
    | stale select _ => dsimp only; rw [(laws.rows.2.1 _ _ _ _ select _).1]; exact counted
    | live select _ =>
      cases r <;> (dsimp only [Option.orElse]; rw [(laws.rows.2.1 _ _ _ _ select _).1]; exact counted)
  cases (TcpEffect.send_room_effect mem before slot room back).mp run with
  | missing found => exact named found _
  | live found _ => exact named found _

theorem in_place_call_free (laws : TcpStorageLaws mem) {who : fictionet_interface_streams.tcp.TcpName}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    (free : Free mem before who) {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    (asked : calledName q.1 = some who) {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (run : inPlaceCall mem before now q = ok (x, after)) : x.1 = .Refused .ConnectionDoesNotExist := by
  obtain ⟨c, data⟩ := q
  unfold inPlaceCall at run
  cases c <;> dsimp only at run asked
  case SendWritten =>
    obtain ⟨⟨room, back⟩, roomRun, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, hostRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
    have written : ∀ r, RowsKept mem before (back r) := rowsKept_send_room laws roomRun
    have still : ∀ r, Free mem (back r) who := fun r row slot owned => by
      obtain ⟨old, prior, kept⟩ := (written r).back _ row slot
      exact free old prior ⟨kept.generation.symm.trans owned.1, kept.orphaned.symm.trans owned.2⟩
    cases room <;>
      exact host_call_free laws (send_room_counted laws counted roomRun _) (still _) (by exact asked) hostRun
  case ReceiveRead =>
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, hostRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
    exact host_call_free laws counted free asked hostRun
  all_goals
    obtain ⟨⟨_, _⟩, hostRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
    exact host_call_free laws counted free asked hostRun

end TcpLayerTopJoin
