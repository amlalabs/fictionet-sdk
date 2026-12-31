import TcpLayer.Top.Calls.FailedV6
import TcpLayer.Top.Calls.SingleRowIdleWake
import TcpLayer.Top.Join.InPlace.HeldTextWaits
import TcpLayer.Top.Wake.Rests

/-! # A host with nothing to do before a saved wake

`IdleUntil mem s wake`: the host owes nothing, puts nothing off, and no timer is over before `wake`. The wake
read from a host at rest is such a time (`RestsAt.idle_until`, `quick_wake_idle`). A step that gives no work
keeps it, and the host is at rest at every time before `wake` (`IdleUntil.rests`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} {wake : U64}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- A row that owes nothing and whose timers are not over before `wake`. -/
abbrev RowIdle (wake : U64) (row : conn.Conn Bf Rn) : Prop :=
  row.owes = false ∧ row.reset = .None ∧ wake.val ≤ row.incarnation.timers.wake.val

/-- The host has nothing to do before `wake`. -/
structure IdleUntil (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (wake : U64) : Prop where
  owed : s.owed_len = 0#usize
  mask : s.deferred_mask = 0#u8
  counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  rows : ∀ i row, SlotSome mem s i row → RowIdle wake row

theorem IdleUntil.rests (idle : IdleUntil mem s wake) {t : Nat} (before : t < wake.val) : RestsAt mem s t where
  far := by have := seq.FAR_val; scalar_tac
  owed := by rw [idle.owed]; exact Nat.zero_le _
  putOff some_ := absurd idle.mask some_
  timeouts some_ := absurd idle.mask some_
  rows i row slot := ⟨.inl (idle.rows i row slot).1, fun _ => before.trans_le (idle.rows i row slot).2.2⟩

/-- A step that owes no more and puts nothing off keeps the host idle, when each row is idle or has the debts
and the wake of an old one. -/
theorem IdleUntil.frame (idle : IdleUntil mem s wake) (length : next.owed_len = s.owed_len := by rfl)
    (mask : next.deferred_mask = s.deferred_mask := by rfl)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by rfl)
    (rows : ∀ i row, SlotSome mem next i row →
      RowIdle wake row ∨
        ∃ old, SlotSome mem s i old ∧ row.owes = old.owes ∧ row.reset = old.reset ∧
          row.incarnation.timers.wake = old.incarnation.timers.wake) :
    IdleUntil mem next wake where
  owed := length.trans idle.owed
  mask := mask.trans idle.mask
  counted := by rw [count]; exact idle.counted
  rows i row slot := by
    rcases rows i row slot with here | ⟨old, prior, owes, reset, same⟩
    · exact here
    · unfold RowIdle; rw [owes, reset, same]; exact idle.rows i old prior

theorem IdleUntil.of_gives_no_work (idle : IdleUntil mem s wake) (step : GivesNoWork mem s next) :
    IdleUntil mem next wake :=
  idle.frame step.length step.mask step.count fun i row slot => (step.rows i row slot).imp
    (fun ⟨owes, empty, far, _⟩ => ⟨owes, empty, by have := seq.FAR_val; rw [far]; scalar_tac⟩)
    fun ⟨old, prior, owes, reset, same⟩ => ⟨old, prior, owes, reset, by rw [same]⟩

/-- A table that reads the same. -/
theorem IdleUntil.of_rows_agree (idle : IdleUntil mem s wake) {rows : Rw}
    (same : Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows) :
    IdleUntil mem { s with rows } wake where
  owed := idle.owed
  mask := idle.mask
  counted := idle.counted.imp fun _ => same.count.trans
  rows i row := fun ⟨n, counted, inside, found⟩ =>
    idle.rows i row ⟨n, same.count.symm.trans counted, inside, (same.row i).symm.trans found⟩

/-- Rows that owe nothing owe no reset, in a host of the relation. -/
theorem TcpRel.idle_until (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (owed : s.owed_len = 0#usize)
    (mask : s.deferred_mask = 0#u8) (rows : ∀ i row, SlotSome mem s i row →
      row.owes = false ∧ wake.val ≤ row.incarnation.timers.wake.val) : IdleUntil mem s wake := by
  obtain ⟨_, _, base⟩ := id rel
  obtain ⟨_, _, held, _, _⟩ := base.1.toRel.witness
  refine ⟨owed, mask, held.count_ok.imp fun _ => And.left, fun i row slot => ?_⟩
  obtain ⟨idle, later⟩ := rows i row slot
  exact ⟨idle, by_contra fun some_ => (nomatch idle.symm.trans (rel.owes_reset slot some_)), later⟩

/-- A host at rest, with nothing put off, is idle until the wake it answers. -/
theorem RestsAt.idle_until {t : Nat} (rests : RestsAt mem s t)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (free : s.deferred_mask = 0#u8)
    (read : (tcpTakes mem).LayerInst.wake s = ok wake) : IdleUntil mem s wake := by
  have farVal := seq.FAR_val
  have most : wake.val ≤ seq.FAR.val := by rw [farVal]; scalar_tac
  have noMark : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by rw [free]; simp
  have owed : s.owed_len = 0#usize := TcpEffect.owed_none_of_free free rests.owed
  obtain ⟨_, _, base⟩ := id rel
  obtain ⟨_, _, rows, _, _⟩ := base.1.toRel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = _ at read
  rw [TcpEffect.Tcp.layer_wake_eq, TcpLayerTopTimersChosen.earliest_spec mem s count owed free counted] at read
  have plans : ∀ (j : Usize) (row : conn.Conn Bf Rn), (0#usize).val ≤ j.val → j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      row.owes = true → ∃ p, TcpLayerTopTimersWake.planOf mem row = ok p := fun j row _ inside found _ =>
    TcpLayerTopTimersPlan.planOf_total mem laws _ key rows ⟨count, counted, inside, found⟩
  refine rel.idle_until owed free fun i row slot => ⟨(rests.rows i row slot).1.resolve_right fun put => put.2.1 noMark, ?_⟩
  rcases TcpLayerTopTimersWake.earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp) plans with
    ⟨-, zero⟩ | ⟨-, least, below, ends⟩
  · obtain rfl := Library.ok_inj (read.symm.trans zero)
    exact Nat.zero_le _
  · have upTo : wake.val ≤ least.val := by
      rw [ends] at read
      unfold TcpLayerTopTimersWake.walkEnd at read
      split at read
      · rename_i far
        rw [far.1]; exact most
      · rw [Library.ok_inj read]
    obtain ⟨n, counted', inside, found⟩ := slot
    obtain rfl := Library.ok_inj (counted.symm.trans counted')
    exact upTo.trans (below.2.1 i row (Nat.zero_le _) inside found)

/-- A host with nothing to do at any time never asks to be woken, but near the end of time. -/
theorem IdleUntil.wake_far (idle : IdleUntil mem s seq.FAR)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (early : s.clock.val < seq.FAR.val / 2) :
    (tcpTakes mem).LayerInst.wake s = ok seq.FAR := by
  obtain ⟨_, _, base⟩ := rel
  obtain ⟨_, _, rows, _, _⟩ := base.1.toRel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = _
  rw [TcpEffect.Tcp.layer_wake_eq, TcpLayerTopTimersChosen.earliest_spec mem s count idle.owed idle.mask counted]
  rcases TcpLayerTopTimersWake.earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
      (fun _ _ _ inside found _ => TcpLayerTopTimersPlan.planOf_total mem laws _ key rows
        ⟨count, counted, inside, found⟩) with
    ⟨⟨j, row, _, _, inside, found, _, owes, _⟩, _⟩ | ⟨_, least, ⟨_, _, met⟩, ends⟩
  · exact absurd ((idle.rows j row ⟨count, counted, inside, found⟩).1.symm.trans owes) nofun
  · obtain rfl : least = seq.FAR := met.elim id fun ⟨j, row, _, inside, found, same⟩ => UScalar.eq_of_val_eq <| by
      have later := (idle.rows j row ⟨count, counted, inside, found⟩).2.2
      rw [← same] at later
      have := seq.FAR_val
      scalar_tac
    rw [ends]
    exact ite_eq_right fun late => by omega

/-- The host is idle until a quick wake that is not 0. -/
theorem quick_wake_idle (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (run : Tcp.single_row_idle_wake mem s = ok wake) (nonzero : wake ≠ 0#u64) : IdleUntil mem s wake := by
  obtain ⟨owed, free, -, ⟨count, counted, one⟩, single, present, idle, rfl⟩ := single_row_idle_wake_timer run nonzero
  refine rel.idle_until owed free fun i row ⟨n, counted', inside, found⟩ => ?_
  obtain rfl := Library.ok_inj (counted.symm.trans counted')
  obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by simp; omega)
  obtain rfl := Option.some.inj (Library.ok_inj (present.symm.trans found))
  exact ⟨idle, le_rfl⟩

/-- Clearing a place keeps the host idle. -/
theorem IdleUntil.settle (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {at_ : Usize} {did : Bool}
    (run : settleWith mem memoryOf s at_ sizes = ok (did, next)) : IdleUntil mem next wake :=
  idle.of_gives_no_work (settle_gives_no_work laws idle.counted (fun row slot _ => .inl (idle.rows at_ row slot).2.1) run).1

/-- Pulling a report keeps the host idle. -/
theorem IdleUntil.pull (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {now : U64} {up : _}
    (run : pull mem s now = ok (up, next)) : IdleUntil mem next wake :=
  idle.of_gives_no_work (pull_gives_no_work laws run).1

/-- The report that a next hop cannot be reached keeps the host idle. -/
theorem IdleUntil.failed_v6 (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {now : U64} {token : U128}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token = ok next) :
    IdleUntil mem next wake := by
  have shape := (TcpLayerTop.failed_v6_frame run).1
  obtain ⟨count, rows⟩ := TcpLayerTop.failed_v6_rows laws.rows run
  refine idle.frame (by rw [shape]) (by rw [shape]) count fun i row ⟨n, counted, inside, found⟩ => .inr ?_
  obtain ⟨old, read, found⟩ := Library.bind_ok_inv ((rows i).symm.trans found)
  cases old with
  | none => cases Library.ok_inj found
  | some old =>
    refine ⟨old, ⟨n, count.symm.trans counted, inside, read⟩, ?_⟩
    obtain rfl := Option.some.inj (Library.ok_inj found)
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> split <;> rfl

/-- The walk that lets held text wait leaves a row that owes nothing. -/
theorem IdleUntil.held_text_waits (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {now : U64}
    (run : Tcp.held_text_waits mem s now = ok next) : IdleUntil mem next wake := by
  cases untimed : s.text_untimed with
  | false =>
    obtain rfl := Library.ok_inj (((TcpEffect.held_text_waits_effect mem).mpr (.timed untimed)).symm.trans run)
    exact idle
  | true =>
    have rows := held_text_waits_walked laws untimed run
    cases (TcpEffect.held_text_waits_effect mem).mp run with
    | timed timed => exact idle
    | walk =>
      refine idle.frame (count := rows.count) (rows := fun i row slot => .inl ?_)
      obtain ⟨old, prior, held⟩ := rows.back i row slot
      have rests := idle.rows i old prior
      cases held with
      | still => exact rests
      | waits owes | opens owes => exact nomatch rests.1.symm.trans owes

#print axioms RestsAt.idle_until
#print axioms IdleUntil.wake_far
#print axioms quick_wake_idle
#print axioms IdleUntil.settle
#print axioms IdleUntil.pull
#print axioms IdleUntil.failed_v6
#print axioms IdleUntil.held_text_waits

end TcpTop
