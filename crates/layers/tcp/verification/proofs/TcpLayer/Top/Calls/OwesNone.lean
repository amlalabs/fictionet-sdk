import TcpLayer.Top.Calls.EmptyOwedKept
import TcpLayer.Top.Join.Unopened

/-! # A host whose rows no OPEN named has nothing to send

`OwesNone`: up to `t` TCP owes nothing, and has owed nothing since a state where it owed nothing. It holds of a host whose rows have
no generation (`OwesNone.of_unnamed`), every call of the stack that keeps `OwedFromPutOff` keeps it, and a host asked for a
segment then has none (`OwesNone.prepare`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s next : Tcp M Bf Rn Rw Ow}
  {log : List TcpSettleEv} {h : List LayerEvSettle} {t : Nat}

/-- TCP owes nothing, and no open connection has anything to do up to `t`. -/
def OwesNone (mem : memory.Memory M Bf Rn Rw Ow) (t : Nat) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ mid, mid.owed_len = 0#usize ∧ OwedFromPutOff mem t (fun _ _ => False) mid s

theorem OwesNone.of_unnamed (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (early : t < U64.max - 1)
    (clock : s.clock.val ≤ t) (owed : s.owed_len = 0#usize) (unnamed : ∀ i row, SlotSome mem s i row → row.generation = 0#u64) :
    OwesNone mem t s := by
  have closed {i row} (slot : SlotSome mem s i row) := rel.unopened i row slot (unnamed i row slot)
  obtain ⟨_, _, base⟩ := id rel
  have host := base.1.toRel
  obtain ⟨_, -, rows, -⟩ := host.witness
  obtain ⟨count, counted, -⟩ := rows.count_ok
  refine ⟨s, owed, early, clock, ⟨count, counted⟩, fun i row slot paired => ?_, fun i row _ _ _ _ _ _ _ slot some_ => ?_, ?_⟩
  · rw [(closed slot).closed] at paired
    exact paired.elim
  · cases (closed slot).reset.symm.trans some_
  · refine ⟨fun view read => ?_, fun _ _ now_ then_ => congrArg _ (Library.ok_inj (now_.symm.trans then_)), le_rfl,
      fun _ _ k below => absurd below (by simp [owed]), fun waits => (host.host_queue.deferred_owed_imp waits).1⟩
    obtain rfl := Library.ok_inj (read.symm.trans ((owedLaw laws).as_ref s.owed))
    exact ⟨host.clock_inv.owed_ring.start_lt, host.clock_inv.owed_ring.len_le⟩

/-- No reset is owed. -/
theorem OwesNone.owed (laws : TcpStorageLaws mem) (none_ : OwesNone mem t s) : s.owed_len = 0#usize := by
  obtain ⟨mid, empty, kept⟩ := none_
  have read := (owedLaw laws).as_ref s.owed
  by_contra some_
  have below : 0 < s.owed_len.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
  have start := (kept.ring.inside _ read).1
  have there := kept.ring.items _ read 0 below _ (List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)))
  simp [StandsSince, empty] at there

/-- **`prepare` finds nothing to send.** -/
theorem OwesNone.prepare (none_ : OwesNone mem t s) (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    (by_ : callTime now ≤ t) {offer} (run : (tcpTakes mem).LayerInst.prepare s now = ok (offer, next)) :
    offer = none ∧ OwesNone mem t next := by
  obtain ⟨mid, empty, kept⟩ := none_
  obtain ⟨kept, idle⟩ := kept.of_prepare laws by_ run
  have after : OwesNone mem t next := ⟨mid, empty, kept⟩
  refine ⟨?_, after⟩
  cases offer with
  | none => rfl
  | some header =>
    obtain ⟨_, _, base⟩ := id rel
    obtain ⟨-, -, chosen⟩ := TcpLayerTopTimersBurstHost.prepare_retry_flight_spec now base.1.toRel run
    obtain reset | ⟨i, row, same, slot, ready⟩ := chosen _ rfl
    · have below := idle.reply reset
      simp [after.owed laws] at below
    · have live := ready.live
      exact ((idle.rows i row slot live).resolve_left id row slot rfl (fun closed => by rw [closed] at live; exact live) same).elim

#print axioms OwesNone.of_unnamed
#print axioms OwesNone.prepare

end TcpTop
