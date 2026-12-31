import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.QuietWaits
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.SynSentCrossingStepRecords

/-! Preserve the wait through a tick that leaves the handshake in
SYN-RECEIVED, then account for the segment on the same call. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv)
open TcpLayerTopRowsInvPlusArriveSynSent (tcpTopInvPlus_of_rowsEquiv)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- Every slot keeps the record and marker it had before the tick. -/
abbrev WaitMarkedRows (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  RowsRel mem (fun i old next => slotRecordId i next = slotRecordId i old ∧
    next.incarnation.wait_v6 = old.incarnation.wait_v6) before after

theorem WaitMarkedRows.of_reads {before after : Tcp M Bf Rn Rw Ow}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows)
    (reads : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i) :
    WaitMarkedRows mem before after :=
  RowsRel.of_reads (fun _ _ => ⟨rfl, rfl⟩) count fun i => .inl (reads i)

theorem WaitMarkedRows.trans {before mid after : Tcp M Bf Rn Rw Ow}
    (first : WaitMarkedRows mem before mid) (second : WaitMarkedRows mem mid after) :
    WaitMarkedRows mem before after :=
  first.comp second fun _ _ _ _ a b => ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem WaitMarkedRows.of_handshake_tick (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {current : conn.Conn Bf Rn} {closed : Bool}
    (run : Tcp.tick_row_for_take mem before at_ now = ok (closed, after))
    (present : SlotSome mem after at_ current) (handshake : current.incarnation.state = .SynReceived) :
    WaitMarkedRows mem before after := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem before at_ now closed after).mp run with
  | vacant selected =>
    exact RowsRel.of_rows (fun _ _ => ⟨rfl, rfl⟩) (laws.keep_vacant_row before.rows at_ _ selected)
  | @live old next back selected tick =>
    obtain ⟨_, _, _, actual⟩ := present
    obtain ⟨_, reads⟩ := laws.rows.2.1 before.rows at_ old back selected next
    have read := (reads at_).trans (ite_eq_left rfl)
    have same := Option.some.inj (Library.ok_inj (actual.symm.trans read))
    subst current
    refine RowsRel.of_write laws selected rfl (fun _ _ => ⟨rfl, rfl⟩) ?_
    dsimp only [TcpLayerTickRowForTake.TickRun] at tick
    split at tick
    · have generation : next.generation = old.generation :=
        UScalar.eq_of_val_eq (TcpEffect.tick_waiter tick).generation
      refine ⟨by unfold slotRecordId; rw [generation], (TcpEffect.tick_marker tick).resolve_right (fun ended => ?_)⟩
      rcases ended with closed | listens
      · exact conn.State.noConfusion (handshake.symm.trans closed)
      · exact conn.State.noConfusion (handshake.symm.trans listens)
    · obtain rfl := tick
      exact ⟨rfl, rfl⟩

private theorem clears_waits_after_tick {before ticked suffixFinal final : Tcp M Bf Rn Rw Ow}
    {earlyEvents suffix : List (CallsEv Msg)}
    (tick : WaitMarkedRows mem before ticked) (observed : TcpRowsEquiv mem final suffixFinal)
    (cleared : ClearsWaits mem ticked suffixFinal suffix) :
    ClearsWaits mem before final (earlyEvents ++ suffix) := by
  intro i old row early late same live changed
  obtain ⟨middle, selected, id, marker⟩ := tick.forth i old early
  obtain ⟨n, counted, inside, read⟩ := late
  exact (cleared i middle row selected
    ⟨n, observed.count.symm.trans counted, inside, (observed.row i).symm.trans read⟩
    (same.trans id.symm) live (fun eq => changed (eq.trans marker))).of_right

/-- Put the quiet segment back after its timer prefix. The native readback
matches the actual call to the segment on the ticked host. -/
theorem quiet_arrive_after_tick {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)}
    {h : List LayerEv} {now clock : U64} {b : Bl}
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (clockAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) clock = clock.val)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (prefixRows : WaitMarkedRows mem s after)
    (lift : ∀ final, Tcp.arrive_ready mem after clock b = ok (.Done, final) →
      ∃ actual, Tcp.arrive_ready mem s now b = ok (.Done, actual) ∧ TcpRowsEquiv mem actual final)
    (suffix : TakenQuietWaits mem laws config key cookieKey deviceMtu after (l ++ events) h clock b ∨
      (QuietArrive mem laws config key cookieKey deviceMtu after (l ++ events) h clock b ∧ OwesReply mem s now ∧
        MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
          (tcpReading.below (downs h) (.record b)))) :
    QuietArrive mem laws config key cookieKey deviceMtu s l h now b := by
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have atBoth {es : List (CallsEv Msg)} (atTime : form.At (form.clock (l ++ events) clock) es) :
      form.At (form.clock l now) (events ++ es) := by
    rw [clockAfter] at atTime
    rw [← clockBefore]
    intro e member t time
    rcases List.mem_append.mp member with early | late
    · exact priorAt e early t time
    · exact atTime e late t time
  have onBoth {es : List (CallsEv Msg)}
      (onTime : OnTime form (l ++ events) es (form.clock (l ++ events) clock) (form.clock (l ++ events) clock)) :
      OnTime form l (events ++ es) (form.clock l now) (form.clock l now) := by
    rw [clockAfter] at onTime
    rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  have taken
      (delivered : TakenQuietWaits mem laws config key cookieKey deviceMtu after (l ++ events) h clock b) :
      QuietArrive mem laws config key cookieKey deviceMtu s l h now b := by
    obtain ⟨final, es, run, kept, atTime, onTime, cleared⟩ := delivered
    obtain ⟨actual, arrival, observed⟩ := lift final run
    have keptActual := tcpTopInvPlus_of_rowsEquiv observed kept
    have ending := clears_waits_after_tick (earlyEvents := events) prefixRows observed cleared
    exact (show TakenQuietWaits mem laws config key cookieKey deviceMtu s l h now b from
      ⟨actual, events ++ es, arrival, by simpa only [List.append_assoc] using keptActual,
        atBoth atTime, onBoth onTime, ending⟩).toQuietArrive
  rcases suffix with delivered | ⟨offering, owes, control⟩
  · exact taken delivered
  obtain ⟨answer, final, run, _, branches⟩ := offering
  have done := TcpEffect.arrive_ready_answer_done mem run
  subst answer
  rcases branches with ⟨es, ⟨kept, cleared⟩, atTime, onTime, _, _⟩ |
    ⟨_, _, _, es, ⟨kept, cleared⟩, atTime, onTime⟩
  · exact taken ⟨final, es, run, kept, atTime, onTime, by simpa only [List.drop_left] using cleared⟩
  · obtain ⟨actual, arrival, observed⟩ := lift final run
    have keptActual := tcpTopInvPlus_of_rowsEquiv observed kept
    have ending := clears_waits_after_tick (earlyEvents := events) prefixRows observed
      (by simpa only [List.drop_left] using cleared)
    exact ⟨.Done, actual, arrival, trivial, .inr
      ⟨rfl, owes, control, events ++ es,
        ⟨by simpa only [List.append_assoc] using keptActual, by simpa only [List.drop_left] using ending⟩,
        atBoth atTime, onBoth onTime⟩⟩

end TcpLayerTopRowsInvPlusArriveSynRecv
