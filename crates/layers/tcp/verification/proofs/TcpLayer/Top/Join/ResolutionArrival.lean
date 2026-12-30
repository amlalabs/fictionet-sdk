import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Top.Join.FlushedRows
import TcpLayer.Top.Join.ResolutionReport
import TcpLayer.Top.Join.ResolutionTakeGeneral
import TcpLayer.Top.Join.ResolutionTakePredicted
import TcpLayer.Top.Join.SegmentRoute

/-! # The rows over `arrive`

`arrive` takes a segment by header prediction or by the general path, or it takes an ICMP error. `ArriveSteps.arrive`
puts the three together, and `RowsKept.of_arrive` says that each row is held as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {origin : Tcp M Bf Rn Rw Ow}

/-- The host answers no SYN with a cookie, and one row at most holds a connection. -/
structure SoleRows (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow) : Prop where
  key : host.cookies = none
  one : ∀ net sp dp, TcpLayerFlow.OneConnection mem host.rows net sp dp

/-- A row that is a segment's connection was it before. -/
private theorem SoleRows.of_reads {a b : Tcp M Bf Rn Rw Ow} (sole : SoleRows mem a) (key : b.cookies = a.cookies)
    (reads : ∀ j row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows j = ok (some row) →
      ∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows j = ok (some old) ∧
        (HasFourTuple row.state → HasFourTuple old.state ∧ row.ends = old.ends)) : SoleRows mem b where
  key := key.trans sole.key
  one net sp dp i j first second := by
    have back {i} (answers : TcpLayerFindFor.Answers mem b.rows net sp dp i .Connection) :
        TcpLayerFindFor.Answers mem a.rows net sp dp i .Connection := by
      obtain ⟨row, read, four, held⟩ := TcpLayerFlow.conn_row_of_answers answers
      obtain ⟨old, was, kept⟩ := reads i row read
      obtain ⟨four', ends⟩ := kept four
      obtain ⟨m, run, connection, -⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec old net sp dp
      obtain rfl := connection.mpr ⟨four', ends ▸ held⟩
      exact .inr ⟨old, was, run⟩
    exact sole.one net sp dp i j (back first) (back second)

/-- The resets that go before the answer to a SYN keep it so. -/
private theorem SoleRows.of_resets (laws : TcpStorageLaws mem) {a b : Tcp M Bf Rn Rw Ow} (sole : SoleRows mem a) {now : U64}
    {ends bytes ready} (run : Tcp.resets_before_answer mem a now ends bytes = ok (ready, b)) : SoleRows mem b := by
  refine ⟨(congrArg Prod.fst (TcpEffect.resets_before_answer_shows run)).trans sole.key, ?_⟩
  refine (TcpEffect.resets_before_answer_keeps (P := fun t => SoleRows mem { t with cookies := none }) ⟨rfl, sole.one⟩
    (fun kept step => ?_) (fun kept tick => ?_) (fun kept flush => ?_) run).one
  · obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem step
    exact ⟨rfl, kept.one⟩
  · refine kept.of_reads rfl fun j row read => ?_
    cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem _ _ _ _ _).mp tick with
    | vacant slot => exact ⟨row, laws.keep_vacant_row _ _ _ slot ▸ read, fun four => ⟨four, rfl⟩⟩
    | @live old next _ slot ran =>
      have wrote := (laws.rows.2.1 _ _ _ _ slot next).2 j
      split at wrote
      · next here =>
        subst here
        obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans read))
        refine ⟨old, read_of_select laws slot, fun four => ?_⟩
        dsimp only [TcpLayerTickRowForTake.TickRun] at ran
        split at ran
        · rcases TcpEffect.tick_ends ran with ⟨state, same⟩ | over | over
          · exact ⟨(show next.state = old.state from state) ▸ four, same⟩
          all_goals rw [show next.state = _ from over] at four; exact four.elim
        · cases ran; exact ⟨four, rfl⟩
      · exact ⟨row, wrote.symm.trans read, fun four => ⟨four, rfl⟩⟩
  · refine kept.of_reads rfl fun j row read => ?_
    rcases (TcpLayerTier1.resetsTaken_of_flush_first laws flush).row j with same | ⟨old, prior, next⟩
    · exact ⟨row, same.symm.trans read, fun four => ⟨four, rfl⟩⟩
    · cases Library.ok_inj (next.symm.trans read)
      exact ⟨old, prior, fun four => ⟨four, rfl⟩⟩

namespace TransportSteps

variable {alone : Prop} {key : Array U8 32#usize} {micros now : U64} {Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

/-- A row takes the segment by header prediction. -/
private theorem answered (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem)
    {before after : Tcp M Bf Rn Rw Ow}
    {i bytes seq ack w3 w4 offset header flags window now} {out : Arrived}
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now = ok (some out, after)) :
    RowsRel mem (fun _ => Taken) origin after :=
  steps.then_taken held (steps.predicted ((RowsKept.refl before).of_take_predicted (laws := laws) run) run)

private theorem take_with_mtu (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {ce : Bool} {mtu : U32} {out : Arrived}
    (steps : TransportSteps mem alone before.key before.micros (TcpLayerStepClock.effNow before now) Ready Taken)
    (one : alone → SoleRows mem before)
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_with_mtu mem before network bytes syns ce now mtu = ok (out, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  have moved {host : Tcp M Bf Rn Rw Ow} (start : ReadsAs mem before.rows host.rows) :
      RowsRel mem (fun _ => Ready) origin host :=
    steps.then_ held (.of_reads (fun _ => steps.refl) start.1 fun i => .inl (start.2 i))
  cases segmentRoute_of_take laws run with
  | general start shown named run rows =>
    refine taken_rows (steps.take_general_looked laws (fun one' decoded decode => ?_)
      (congrArg Prod.snd shown) (moved start) run) rows.symm
    obtain ⟨none_, sole⟩ := one one'
    exact ⟨(congrArg Prod.fst shown).trans none_, fun j row => named decoded j row decode (start.one (sole _ _ _))⟩
  | predicted start _ _ run rows => exact taken_rows (steps.answered laws (moved start) run) rows.symm

private theorem arrive_transport_ready (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {protocol datagram answer}
    (steps : TransportSteps mem alone before.key before.micros (TcpLayerStepClock.effNow before now) Ready Taken)
    (one : alone → SoleRows mem before)
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.arrive_ready mem before now (.Upward (.Transport protocol datagram)) = ok (answer, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  have done := TcpEffect.arrive_ready_answer_done mem run
  subst answer
  rw [TcpEffect.Tcp.arrive_ready_mtu_eq] at run
  dsimp only at run
  cases delivery : datagram.delivery with
  | Broadcast | Multicast =>
    rw [delivery] at run
    obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact TransportSteps.taken_rows (steps.none_taken held) (rows_of_step_clock step)
  | Unicast =>
    rw [delivery] at run
    obtain ⟨group, _, run⟩ := Library.bind_ok_inv run
    cases group
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact take_with_mtu laws steps one held take
    · obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact TransportSteps.taken_rows (steps.none_taken held) (rows_of_step_clock step)

private def PendingSyn (old row : conn.Conn Bf Rn) : Prop :=
  SameHolder old row ∧ (old.incarnation.state = .SynSent → row.incarnation.state ≠ .Closed →
    row.incarnation.state = .SynSent ∧ row.incarnation.wait_v6 = old.incarnation.wait_v6)

private def ArrivedSyn (old row : conn.Conn Bf Rn) : Prop :=
  SameHolder old row ∧ (old.incarnation.state = .SynSent → row.incarnation.state ≠ .Closed →
    row.incarnation.wait_v6 = old.incarnation.wait_v6)

/-- Until a segment is taken, a surviving SYN-SENT row keeps its state and marker. -/
private theorem synSent (laws : TcpStorageLaws mem) : TransportSteps mem False key micros now PendingSyn ArrivedSyn where
  refl row := ⟨.refl row, fun opened _ => ⟨opened, rfl⟩⟩
  trans early late := ⟨early.1.trans late.1, fun opened live => by
    obtain ⟨state, marker⟩ := early.2 opened (fun gone => live (late.1.closed gone))
    obtain ⟨still, same⟩ := late.2 state live
    exact ⟨still, same.trans marker⟩⟩
  weaken held := ⟨held.1, fun opened live => (held.2 opened live).2⟩
  after early late := ⟨early.1.trans late.1, fun opened live => by
    obtain ⟨state, marker⟩ := early.2 opened (fun gone => live (late.1.closed gone))
    exact (late.2 state live).trans marker⟩
  clocked _ := ⟨.of_waiter (by keeps_row), fun opened _ => ⟨opened, rfl⟩⟩
  ticked run := ⟨.of_waiter (TcpEffect.tick_waiter run), fun opened live =>
    (TcpEffect.tick_syn_sent_marker run opened).resolve_left live⟩
  seated _ held listens _ := ⟨held, fun opened _ => by cases listens.symm.trans opened⟩
  flushed _ := ⟨.of_waiter (by keeps_row), fun opened _ => ⟨opened, rfl⟩⟩
  ended held closed := ⟨held, fun _ live => (live closed).elim⟩
  segment held _ run settle := ⟨held, fun opened live =>
    have written := TcpEffect.settle_taken_syn_marker settle
    written.2.trans (TcpEffect.arrive_row_with_mtu_syn_sent_marker TcpEffect.arrive_text_waiter run opened
      (fun closed => live (written.1.trans closed)))⟩
  predicted kept run := (kept.and (take_predicted_syn_sent_marker laws run)).mono
    fun _ _ _ kept => ⟨kept.1, fun opened _ => kept.2 opened⟩

/-- The step before the answer to a SYN: the timers of a row run, and rows give their resets to the host. -/
theorem resets_before_answer (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    (steps : TransportSteps mem alone key micros (TcpLayerStepClock.effNow before now) Ready Taken) {ends bytes ready}
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.resets_before_answer mem before now ends bytes = ok (ready, after)) :
    RowsRel mem (fun _ => Ready) origin after := by
  obtain ⟨_, _, found, _, step, ticks, last⟩ := TcpEffect.resets_before_answer_inv run
  obtain ⟨rfl, rfl⟩ := TcpLayerStepClock.step_clock_ok mem step
  have held := steps.rows held (rows_of_step_clock step)
  have ticked := by
    cases found with
    | none => exact Library.ok_inj ticks ▸ held
    | some row =>
      obtain ⟨⟨_, _⟩, ran, done⟩ := Library.bind_ok_inv ticks
      exact Library.ok_inj done ▸ steps.tick_row laws held ran
  rcases last with rfl | ⟨_, _, flush⟩
  · exact ticked
  · exact steps.then_ ticked ((RowsRel.of_resetsTaken (TcpLayerTier1.resetsTaken_of_flush_first laws flush)).mono
      fun _ old _ same => same.elim (· ▸ steps.refl _) (· ▸ steps.flushed old))

end TransportSteps

namespace ArriveSteps

variable {alone : Prop} {now : U64} {Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

private theorem arrive_ready (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow} {b answer}
    (steps : ArriveSteps mem alone before.key before.micros (TcpLayerStepClock.effNow before now) Ready Taken)
    (one : alone → SoleRows mem before)
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.arrive_ready mem before now b = ok (answer, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  have done := TcpEffect.arrive_ready_answer_done mem run
  subst answer
  rw [TcpEffect.Tcp.arrive_ready_mtu_eq] at run
  cases b with
  | ProbeDue _ _ =>
    obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact TransportSteps.taken_rows (steps.toTransportSteps.none_taken held) (rows_of_step_clock step)
  | Upward b =>
    cases b with
    | Error _ error =>
      obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, report, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact steps.report laws (steps.rows held (rows_of_step_clock step)) report
    | Transport protocol datagram =>
      exact TransportSteps.arrive_transport_ready laws steps.toTransportSteps one held
        ((TcpEffect.Tcp.arrive_ready_mtu_eq mem before now (.Upward (.Transport protocol datagram))).trans run)

theorem arrive (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow} {b answer}
    (steps : ArriveSteps mem alone before.key before.micros (TcpLayerStepClock.effNow before now) Ready Taken)
    (one : alone → SoleRows mem before) (held : RowsRel mem (fun _ => Ready) origin before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) : RowsRel mem (fun _ => Taken) origin after := by
  cases TcpEffect.arrives_of_takes run with
  | plain run => exact arrive_ready laws steps one held run
  | after _ first run =>
    have same := TcpEffect.resets_before_answer_shows first
    simp only [Prod.mk.injEq] at same
    refine arrive_ready laws (before := _) ?_ (fun alone => (one alone).of_resets laws first)
      (TransportSteps.resets_before_answer laws steps.toTransportSteps held first) run
    rwa [same.2.1, same.2.2.1, TcpEffect.resets_before_answer_clock first]
  | left _ first => exact steps.toTransportSteps.none_taken (TransportSteps.resets_before_answer laws steps.toTransportSteps held first)

end ArriveSteps

include laws in
theorem RowsRel.of_arrive_syn_sent {before after : Tcp M Bf Rn Rw Ow} {now : U64} {protocol datagram answer}
    (run : Tcp.arrive_ready mem before now (.Upward (.Transport protocol datagram)) = ok (answer, after)) :
    RowsRel mem (fun _ old row => old.incarnation.state = .SynSent → row.incarnation.state ≠ .Closed →
      row.incarnation.wait_v6 = old.incarnation.wait_v6) before after := by
  have steps : TransportSteps mem False before.key before.micros (TcpLayerStepClock.effNow before now) _ _ := .synSent laws
  exact (TransportSteps.arrive_transport_ready laws steps nofun (.of_rows (fun _ row => steps.refl row) rfl) run).mono
    fun _ _ _ held => held.2

include laws in
theorem RowsKept.of_arrive_ready {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (held : RowsKept mem origin before)
    (run : Tcp.arrive_ready mem before now b = ok (answer, after)) : RowsKept mem origin after :=
  ArriveSteps.arrive_ready laws .holders nofun held run

include laws in
theorem RowsKept.of_arrive {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer} (held : RowsKept mem origin before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) : RowsKept mem origin after :=
  ArriveSteps.arrive laws .holders nofun held run

#print axioms RowsKept.of_arrive

end TcpLayerTopJoin
