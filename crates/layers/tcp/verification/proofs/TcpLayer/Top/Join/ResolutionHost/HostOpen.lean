import TcpLayer.Top.Join.ResolutionHost.CallRows
import TcpLayer.Top.Join.ResolutionHost.OpenWaiter
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Lemmas.Tier1.RowsAfterFlush

/-! # Passive OPEN takes its place or keeps the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTier1 (OwesNone)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

private theorem flush_row_reset_frame (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) :
    RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧ StableWaiters mem s s1 := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp flush with
  | vacant slot => exact ⟨.of_vacant laws slot rfl, rfl, congrArg _ (laws.rows.2.2.2 _ _ _ slot),
      .of_rows (fun _ _ => rfl) (laws.rows.2.2.2 _ _ _ slot)⟩
  | quiet slot _ => exact ⟨.of_same_back laws slot rfl, rfl, (laws.rows.2.1 _ _ _ _ slot _).1,
      .of_write laws slot rfl (fun _ _ => rfl) rfl⟩
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact ⟨.of_write laws slot rfl (.of_waiter (by keeps_row)), rfl, (laws.rows.2.1 _ _ _ _ slot _).1,
      .of_write laws slot rfl (fun _ _ => rfl) rfl⟩

theorem rowsKept_flush_row_reset (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) :
    RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows :=
  let frame := flush_row_reset_frame laws flush
  ⟨frame.1, frame.2.1, frame.2.2.1⟩

theorem flush_resets_first_frame (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize} {ends : conn.Ends}
    {opens : Bool} (flush : Tcp.flush_resets_first mem s at_ ends opens = ok s1) :
    RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧ StableWaiters mem s s1 :=
  TcpEffect.flush_resets_first_induct (P := fun s1 => RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧ StableWaiters mem s s1) flush
    (fun one ⟨kept, generation, count, stable⟩ =>
      have ⟨kept', generation', count', stable'⟩ := flush_row_reset_frame laws one
      ⟨kept.trans kept', generation'.trans generation, count'.trans count,
        StableWaiters.trans stable stable'⟩)
    (fun marked ⟨kept, generation, count, stable⟩ => by
      obtain ⟨_, rfl⟩ := TcpEffect.owed_go_first_frame marked
      exact ⟨{ kept with }, generation, count, stable.trans (.of_rows (fun _ _ => rfl) rfl)⟩)
    ⟨.refl s, rfl, rfl, .of_rows (fun _ _ => rfl) rfl⟩

theorem rowsKept_flush_resets_first (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize} {ends : conn.Ends}
    {opens : Bool} (flush : Tcp.flush_resets_first mem s at_ ends opens = ok s1) :
    RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows :=
  let frame := flush_resets_first_frame laws flush
  ⟨frame.1, frame.2.1, frame.2.2.1⟩

/-- `Tcp::flush_row_reset` changes no other place. -/
theorem flush_row_reset_elsewhere (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) :
    ∀ i row, i ≠ at_ → (SlotSome mem s1 i row ↔ SlotSome mem s i row) := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp flush with
  | vacant slot => exact fun _ _ _ => by simp only [SlotSome, laws.rows.2.2.2 _ _ _ slot]
  | quiet slot _ => exact (slot_write laws slot rfl).1
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact (slot_write laws slot rfl).1

theorem waiter_flush_row_reset (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) : WaiterKept mem s s1 :=
  .of_rowsKept (rowsKept_flush_row_reset laws flush).1

/-- The row an OPEN took, in the next generation of the host, once the resets of its pair went to the queue. -/
theorem CallRows.of_open (laws : TcpStorageLaws mem) {s s1 after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {g : U64} {call answer} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (flushed : RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) (next : s1.generation + 1#u64 = ok g)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) (holder : TcpEffect.waiter row = (g.val, 0#u128, false))
    (listening : TcpEffect.ListenEmpty row) (front : row.recv_buffer.start = 0#usize)
    (owes : OwesNone mem s1 at_) (same : row.reset = old.reset)
    (alone : HasFourTuple row.state → ∀ {i owing}, SlotSome mem s1 i owing → TcpEffect.resetEnds owing.reset ≠ some row.ends)
    (marked : HasFourTuple row.state → ∃ mid marked, Tcp.owed_go_first mem mid row.ends = ok marked ∧
      (after.owed, after.owed_start, after.owed_len) = (marked.owed, marked.owed_start, marked.owed_len))
    (answered : answer = .Named { row := at_, generation := g })
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    CallRows mem s after call answer := by
  obtain ⟨kept, generation, count⟩ := flushed
  obtain ⟨_, _, read, edit⟩ := laws.rows.1 s1.rows at_
  obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans select))
  have mid := slotSome_of_read laws (counted.imp fun _ => count.trans) read
  have none_ : TcpEffect.resetEnds row.reset = none := by rw [same, owes _ read]; rfl
  refine .opened answered ?_ ((kept.but at_).trans (.of_write laws select written))
    ((slot_write laws select written).2.2 _ mid).2 holder listening front none_ (fun four i owing slot => ?_) marked
  · have grown := TcpLayerScoreboard.add_ok _ _ _ next
    rw [generation] at grown
    exact grown
  · by_cases here : i = at_
    · subst here
      rw [((slot_write laws select written).2.1 _ slot).1, none_]; nofun
    · exact alone four (((slot_write laws select written).1 i owing here).mp slot)

/-- A new OPEN leaves all markers of existing records alone. -/
theorem CallWaitersKept.of_open (laws : TcpStorageLaws mem) {s s1 after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {g : U64} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (stable : StableWaiters mem s s1) (generation : s1.generation = s.generation)
    (next : s1.generation + 1#u64 = ok g)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) (holder : TcpEffect.waiter row = (g.val, 0#u128, false)) :
    CallWaitersKept mem s after :=
  .after_stable stable generation (.of_write laws select written fun older _ => by
    have fresh := TcpLayerScoreboard.add_ok _ _ _ next
    have number : row.generation.val = g.val := congrArg (·.1) holder
    rw [number, fresh, generation] at older
    exact (Nat.not_succ_le_self s.generation.val older).elim)

theorem callRows_host_open_passive_with_markers (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer} {call}
    (run : Tcp.host_open_passive mem s at_ port bound = ok (x, s')) :
    CallRows mem s s' call x ∧ CallWaitersKept mem s s' := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s at_ port bound x s').mp run with
  | unfilled | refused | busy =>
    exact ⟨.of_rowsKept (.refl s) (fun _ _ named => by cases named) (fun _ _ taken => by cases taken), .of_rows rfl⟩
  | gone _ _ _ _ flush _ slot =>
    obtain ⟨kept, gen, _, stable⟩ := flush_row_reset_frame laws flush
    exact ⟨.of_rowsKept (kept.trans (.of_vacant laws slot rfl))
      (fun _ _ named => by cases named) (fun _ _ taken => by cases taken),
      .after_stable stable gen (.of_rows (laws.rows.2.2.2 _ _ _ slot))⟩
  | opened _ _ _ _ flush next slot _ opened =>
    obtain ⟨kept, gen, count, stable⟩ := flush_row_reset_frame laws flush
    have ⟨holder, same⟩ := (TcpEffect.open_passive_waiter opened).2 rfl
    have ⟨listening, front, state⟩ := TcpEffect.open_passive_listening opened
    exact ⟨.of_open laws ⟨kept, gen, count⟩ next slot rfl holder listening front
      (TcpLayerTier1.resetsTaken_of_flush laws flush).2 same (fun four => by rw [conn.Conn.state, state] at four; exact four.elim)
      (fun four => by rw [conn.Conn.state, state] at four; exact four.elim) rfl counted,
      CallWaitersKept.of_open laws stable gen next slot rfl holder⟩
  | failed _ _ _ _ flush _ slot _ failed _ =>
    obtain ⟨kept, gen, _, stable⟩ := flush_row_reset_frame laws flush
    have same := (TcpEffect.open_passive_waiter failed).1 _ rfl
    exact ⟨.of_rowsKept (kept.trans (.of_write laws slot rfl (.of_waiter (TcpEffect.Keeps.of_eq same))))
      (fun _ _ named => by cases named) (fun _ _ taken => by cases taken),
      .after_stable stable gen (.of_write laws slot rfl fun _ _ => congrArg (·.incarnation.wait_v6) same)⟩

theorem callRows_host_open_passive (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer} {call}
    (run : Tcp.host_open_passive mem s at_ port bound = ok (x, s')) : CallRows mem s s' call x :=
  (callRows_host_open_passive_with_markers laws counted run).1

end TcpLayerTopJoin
