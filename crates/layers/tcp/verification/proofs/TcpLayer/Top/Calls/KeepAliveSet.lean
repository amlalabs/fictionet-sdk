import TcpLayer.Effect.Alive.SetKeepAlive
import TcpLayer.Effect.Alive.ClampIdleMs
import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Top.Answers.Host
import TcpLayer.Top.Calls.EstablishedAcked
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Calls.Status
import TcpLayer.Top.Calls.WaitsBelow
import TcpLayer.Top.Join.ResolutionHost.SettingWaiter

/-! # A program sets a connection's options, and turns its keep-alives on

* `set_keeps`: a SET of any option leaves what STATUS tells of every connection, and what waits for the layer below.
* `keep_alive_timed`: after the SET that turns keep-alives on, a connection in ESTABLISHED with no text unsent or not
  acknowledged has a time for its next keep-alive (RFC 9293 3.8.4).

Left out of the second: a connection with text to send, or whose FIN went or came, and a clock in the upper half of its
range, where a time may lie past the end of the clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName TcpSetting TcpStatus TcpHostAnswer)
open TcpLayerStepClock (effNow step_clock_eq stepped_eq)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s next : Tcp M Bf Rn Rw Ow} {now ms : U64} {nm : TcpName}
  {setting : TcpSetting} {answer : TcpHostAnswer}

local notation "place" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row

/-- The SET that turns keep-alives on leaves the connection with the interval, and with no keep-alive to send yet. -/
private theorem keeps_alive {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)} {row set : conn.Conn B E}
    (on : ms ≠ seq.FAR) (applied : conn.Conn.apply_setting iR iM eR eM row (.KeepAliveMs ms) = ok set) :
    set.keep_alive_ms ≠ seq.FAR ∧ set.keep_alive_owed = .No := by
  rw [conn.Conn.apply_setting_eq] at applied
  cases (TcpEffect.set_keep_alive_effect iR iM eR eM _ _ _).mp applied with
  | done _ clamp settle arm =>
    rw [TcpEffect.clamp_idle_ms_eq] at clamp
    obtain rfl := Library.ok_inj clamp
    rw [TcpLayerSettleIdle.settle_idle_eq] at settle
    obtain rfl := Library.ok_inj settle
    rw [TcpEffect.arm_idle_eq] at arm
    obtain rfl := Library.ok_inj arm
    refine ⟨fun far => ?_, rfl⟩
    have value := TcpEffect.clampIdleMs_ne_far on
    rw [show TcpEffect.clampIdleMs ms = seq.FAR from far, seq.FAR_val] at value
    have most := U64.max_eq
    split at value <;> omega

/-- A SET writes the rows alone. One that is taken changes what the setting says of the connection of the name; any other
leaves every row. -/
private theorem set_written (laws : TcpStorageLaws mem) (run : Tcp.host_call mem s now (.Set nm setting) = ok (answer, next)) :
    next = { s with rows := next.rows, clock := effNow s now } ∧
      ((stream.Tcp.status mem s nm = ok none ∧ ∀ i, place next.rows i = place s.rows i) ∨
        ∃ old row, place s.rows nm.row = ok (some old) ∧ TcpEffect.statusReads row = TcpEffect.statusReads old ∧
          (∀ ms, setting = .KeepAliveMs ms → ms ≠ seq.FAR → row.keep_alive_ms ≠ seq.FAR ∧ row.keep_alive_owed = .No) ∧
          ∀ i, place next.rows i = if i = nm.row then ok (some row) else place s.rows i) := by
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, Std.bind_ok, stepped_eq, Std.uncurry_apply_pair] at run
  dsimp only at run
  obtain ⟨found, back, read, slot⟩ := laws.rows.1 s.rows nm.row
  have none_ (dead : ∀ row, found = some row → ¬ TcpEffect.namesLiveRow nm row) : stream.Tcp.status mem s nm = ok none :=
    status_none read fun row is named => by_contra fun live => dead row is ⟨live, named⟩
  cases found with
  | none =>
    rw [TcpEffect.Tcp.host_set_eq] at run
    simp only [slot, Std.bind_ok, Std.uncurry_apply_pair] at run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, .inl ⟨none_ (fun _ is => nomatch is), fun i => by rw [laws.rows.2.2.2 _ _ _ slot]⟩⟩
  | some old =>
    have wrote := fun row => (laws.rows.2.1 _ _ _ _ slot row).2
    by_cases live : TcpEffect.namesLiveRow nm old
    · have named := (TcpEffect.matchesName_iff old nm.generation).mpr live.2
      rw [TcpEffect.Tcp.host_set_eq] at run
      simp only [slot, Std.bind_ok, Std.uncurry_apply_pair, conn.Conn.matches_name_eq, named] at run
      obtain ⟨shut, closed, run⟩ := Library.bind_ok_inv run
      obtain rfl : shut = false := by
        have open_ := live.1
        cases state : old.incarnation.state <;> simp_all
      simp only [Bool.false_or, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨at_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨set, applied, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      have same := TcpEffect.apply_setting_status applied
      have alive (ms) (is : setting = .KeepAliveMs ms) (on : ms ≠ seq.FAR) := keeps_alive on (is ▸ applied)
      split at run
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        refine ⟨rfl, .inr ⟨old, _, read, ?_, ?_, wrote _⟩⟩ <;> assumption
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        refine ⟨rfl, .inr ⟨old, _, read, ?_, ?_, wrote _⟩⟩ <;> assumption
    · rw [TcpLayerHostSet.host_set_refused mem { s with clock := effNow s now } _ _ _ slot
          (by unfold TcpEffect.namesLiveRow at live; tauto)] at run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      refine ⟨rfl, .inl ⟨none_ fun _ is => Option.some.inj is ▸ live, fun i => (wrote old i).trans ?_⟩⟩
      split <;> simp_all

/-- A SET of any option leaves what STATUS tells of every connection and what waits for the layer below. -/
theorem set_keeps (laws : TcpStorageLaws mem) (run : Tcp.host_call mem s now (.Set nm setting) = ok (answer, next)) :
    (∀ who, stream.Tcp.status mem next who = stream.Tcp.status mem s who) ∧
      Tcp.waits_below mem next = Tcp.waits_below mem s := by
  obtain ⟨host, rows⟩ := set_written laws run
  refine ⟨fun who => ?_, by rw [host]; rfl⟩
  unfold stream.Tcp.status
  rcases rows with ⟨-, same⟩ | ⟨old, row, read, same, -, rows⟩
  · rw [same]
  · rw [rows]
    split
    · next here =>
      have told := TcpEffect.tcp_status_of_same mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst same
      simp only [TcpEffect.statusReads, Prod.mk.injEq] at same
      simp only [here, read, Std.bind_ok, told, conn.Conn.matches_name_eq, same.1, same.2.1]
    · rfl

variable {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {l : List TcpSettleEv} {h : List LayerEvSettle} {told : TcpStatus}

/-- After the SET that turns keep-alives on, a connection in ESTABLISHED with no text in its send buffer has a time for its
next keep-alive. -/
theorem keep_alive_timed (rel : TcpRel mem laws config key cookieKey deviceMtu next l h)
    (run : Tcp.host_call mem s now (.Set nm (.KeepAliveMs ms)) = ok (answer, next)) (on : ms ≠ core.num.U64.MAX)
    (status : stream.Tcp.status mem next nm = ok (some told)) (established : told.state = .Established)
    (empty : told.queued = 0#usize) (early : next.clock.val < U64.max / 2) :
    ∃ row, place next.rows nm.row = ok (some row) ∧ row.incarnation.keep_alive_at ≠ seq.FAR := by
  obtain ⟨row, read, on, no⟩ : ∃ row, place next.rows nm.row = ok (some row) ∧ row.keep_alive_ms ≠ seq.FAR ∧
      row.keep_alive_owed = .No := by
    rcases (set_written laws run).2 with ⟨none_, -⟩ | ⟨_, row, -, -, alive, rows⟩
    · cases Library.ok_inj (none_.symm.trans (((set_keeps laws run).1 nm).symm.trans status))
    · exact ⟨row, (rows _).trans (ite_eq_left rfl), alive ms rfl (seq.FAR_eq ▸ on)⟩
  have acked := rel.established_acknowledged (slot := nm.row)
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, rows, notBefore, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have wf := rows.rows.slot_wf nm.row row slot
  have live : row.incarnation.state ≠ .Closed := fun closed => by
    cases Library.ok_inj (status.symm.trans (status_none read fun _ is _ => Option.some.inj is ▸ closed))
  have owned : row.generation = nm.generation ∧ row.orphaned = false := by_contra fun other => by
    cases Library.ok_inj (status.symm.trans (status_none read fun _ is named => absurd (Option.some.inj is ▸ named) other))
  obtain ⟨_, answered, tells, -⟩ := status_live read owned live wf.send_ring.2.1
  obtain rfl := Option.some.inj (Library.ok_inj (answered.symm.trans status))
  have est : row.state = .Established := by
    have state := tells.state
    change row.incarnation.state = _
    cases at_ : row.incarnation.state <;> simp_all [TcpEffect.tcp_state_of_eq]
  have four : HasFourTuple row.state := by rw [est]; trivial
  have connected := wf.connected four
  have past : row.send.iss.val < row.send.una.val := by
    have said := Library.ok_inj ((row_syn_acknowledged_some read).symm.trans (acked (by
      rw [row_state_some read, show row.incarnation.state = .Established from est]; rfl)))
    simpa [hasSyn, show row.incarnation.state = .Established from est] using said
  have none_ : row.send_buffer.len.val = 0 := by rw [← tells.queued, empty]; rfl
  have fin := rows.rows.est_fin_none nm.row row slot est
  have rest : row.send.max = row.send.una := by
    have most := rows.rows.send_max_le_buf nm.row row slot four
    have := connected.una_le_next
    have := connected.next_le_max
    simp only [fin, none_, textStart] at most
    exact UScalar.eq_of_val_eq (by omega)
  have quiet : TcpEffect.probing row = false := Bool.eq_false_iff.mpr fun probes => by
    rcases (TcpEffect.probing_iff_waits.mp probes).2.2.2 with text | finWaits
    · simp only [conn.Conn.send] at *
      omega
    · simp [TcpEffect.finUnsent, show row.incarnation.send.fin = .None from fin] at finWaits
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot live
  obtain ⟨-, started, -, last, rests⟩ := active.2.2.2.alive_sync four
  have idle : row.idle = .On := by
    cases idle : row.idle with
    | On => rfl
    | Off => exact absurd (wf.idle_off_iff.mp idle).1 on
  have due := ((notBefore.idle_deadlines_exact nm.row row slot).2.2.2.1 idle).1
  have lastKeepAlive : row.last_keep_alive = seq.FAR ∨ row.last_keep_alive.val ≤ row.keep_alive_from.val := by
    cases sent : lastKeepAliveTime inc.agreed (entries inc.log) with
    | none => exact .inl ((rests (.inl est) rest).1 sent)
    | some t => exact .inr ((last (by rw [est]; nofun) t sent).trans_le ((started idle).2.2 t sent))
  have now := base.toRel.clock_inv.row_now_le nm.row row slot
  have from_ := connected.keep_alive_from
  have heard := connected.last_heard
  have rto := connected.rto_max
  have interval := wf.keep_alive_ms_ok.resolve_left on
  have between := wf.keep_alive_intvl_ms_ok
  have top : U64.max = seq.FAR.val := by rw [seq.FAR_val, U64.max_eq]
  have far : 240000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
  refine ⟨row, read, fun never => ?_⟩
  rw [show row.keep_alive_at = seq.FAR from never] at due
  simp only [keepAliveDeadline, est, on, rest, no, quiet, TcpEffect.fullMs] at due
  simp at due
  grind

end TcpTop

#print axioms TcpTop.set_keeps
#print axioms TcpTop.keep_alive_timed
