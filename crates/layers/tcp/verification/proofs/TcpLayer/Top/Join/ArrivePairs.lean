import TcpLayer.Lemmas.Handshake.Specs.DecodedWords
import TcpLayer.Top.Join.FreeAfterResets
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Join.RowTaken

/-! # A segment opens no connection for the pair of a row that owes a reset

It opens one only as it asks to, or as it confirms a cookie. Then the resets owed for its pair went to the queue before
(`BeforeAnswer`), and its row, whose timers run once more, gives up no keep-alive at the same time. A connection of that pair
is in the row that takes the segment, or it hands its place over from TIME-WAIT and closes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost TcpLayerTakeGeneral TcpLayerFlow
open TcpLayerTopHandshakeSpecs (Opening ListenerTakes)
open TcpLayerTopTimersTickReset (GivesUp)
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopRowsInvPlusPrepare (TickDeferredReceiptPlus)
open fictionet_interface_datagrams (DatagramSharedASliceU8.datagram)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s host after : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
  {seg : arrive.Seg} {syns : Syns} {traffic : U8} {mtu : U32} {out : Arrived}

/-- The row at `at_` may open a connection for a pair of `opens`. Any other row opens none and keeps its reset. -/
private def OpensAt {B E : Type} (at_ : Usize) (opens : conn.Ends → Prop) (i : Usize) (old row : conn.Conn B E) : Prop :=
  SameHolder old row (fun ends => i = at_ ∧ opens ends) ∧ (i ≠ at_ → row.reset = old.reset)

private theorem opensAt_steps {micros : U64} (at_ : Usize) (opens : conn.Ends → Prop) :
    SegmentSteps mem False key micros now (· = at_) opens (OpensAt at_ opens) (OpensAt at_ opens) where
  refl _ row := ⟨.refl row, fun _ => rfl⟩
  trans first second := ⟨first.1.trans second.1, fun other => (second.2 other).trans (first.2 other)⟩
  weaken := id
  after first second := ⟨first.1.trans second.1, fun other => (second.2 other).trans (first.2 other)⟩
  seated _ here same _ _ _ := ⟨same.mono fun _ => .intro here, (absurd here ·)⟩
  ended same _ kept := ⟨same.mono fun _ => False.elim, fun _ => kept⟩
  segment here _ same _ _ _ := ⟨same.mono fun _ => .intro here, (absurd here ·)⟩

/-- The row found takes the segment, or hands it to a listener. -/
private theorem pairsFree_of_found (laws : TcpStorageLaws mem) (free : PairsFree mem host) (once : PairsOnce mem host)
    (one : OneConnection mem host.rows net decoded.fields.source_port decoded.fields.destination_port) {i : Usize}
    (look : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (gone : ∀ {ends}, ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends →
      Opening mem host ends seg now → ∀ {j row next}, SlotSome mem host j row → next = row ∨ TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now next →
      TcpEffect.resetEnds next.reset ≠ some ends)
    (run : Found mem host net bytes decoded seg syns traffic now mtu (ok (some i)) out after) : PairsFree mem after := by
  obtain ⟨closed, ticked, tick, since⟩ := SegmentSteps.since_tick (opensAt_steps · fun ends =>
    ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧ Opening mem host ends seg now) laws
        trivial nofun nofun rfl
    (fun _ _ _ named asks _ => ⟨named, .inl asks⟩)
    (fun tick _ named ⟨_, token, _, _, confirmed⟩ _ => ⟨named, .inr ⟨token, cookie_of_ticked tick ▸ confirmed⟩⟩) run
  have rows : PairsKept mem host ticked := ((RowsKept.refl host).of_tick_row laws tick).pairs
  have free : PairsFree mem ticked := free.of_rows once rows
  have once := PairsOnce.of_rows once rows
  rcases since with same | ⟨j, at_, lands, taken, handed⟩
  · exact free.of_rows once (.of_rows (fun _ _ => .refl _) same)
  refine free.of_opens (opens := fun i ends => i = at_ ∧ _) once (fun one two => one.1.trans two.1.symm) ?_
    fun i row slot => (taken.back i row slot).imp fun _ => .imp_right (·.1.pair)
  rintro at_ ends ⟨rfl, named, opening⟩ k old slot
  obtain ⟨was, before, kept⟩ := rows.back k old slot
  have ⟨_, counted, _⟩ := before
  obtain ⟨_, run', some_, -⟩ := TcpLayerTopHandshakeSpecs.find_for_spec laws.rows host _ counted net decoded.fields.source_port
    decoded.fields.destination_port
  cases Library.ok_inj (run'.symm.trans look)
  obtain ⟨found, there, -⟩ := some_ i rfl
  obtain ⟨c, there', ran, ended, others⟩ := slot_ticked laws there tick
  refine ⟨fun owed => ?_, fun four same => ?_⟩
  · by_cases here : k = i
    · subst here
      obtain rfl := SlotSome.unique slot there'
      exact gone named opening there (.inr ran) owed
    · exact gone named opening ((others k old here).mp slot) (.inl rfl) owed
  · obtain ⟨live, ends_⟩ := (kept.live ((paired_iff _).mpr four)).resolve_right id
    obtain rfl := Option.some.inj (Library.ok_inj (look.symm.trans (find_for_of_matched laws.rows one before
      (matched_of_ends named (ends_.symm.trans same) ((paired_iff _).mp live)))))
    obtain rfl := SlotSome.unique slot there'
    obtain ⟨-, rfl⟩ | ⟨rfl, -⟩ := lands
    · by_cases here : j = at_
      · exact .inl here
      · refine .inr fun row last => ⟨(handed.resolve_left (Ne.symm here)) row last, ?_⟩
        obtain ⟨_, first, -, reset⟩ := taken.back j row last
        exact SlotSome.unique first slot ▸ reset here
    · have closed : old.state = .Closed := (TcpLayerTopTimersTickRelOut.stateClosed_iff _).mp ended.symm
      rw [closed] at four
      exact four.elim

/-- A segment is taken where, if it opens a connection, no row owes a reset for its pair, before its timers or after them. -/
private theorem pairsFree_of_take (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (free : PairsFree mem s)
    (gone : ∀ {decoded seg ends i}, fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i) →
      Opening mem s ends seg (effNow s now) → ∀ {j row next}, SlotSome mem s j row → next = row ∨ TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) next →
      TcpEffect.resetEnds next.reset ≠ some ends)
    (run : Tcp.take mem s net bytes syns traffic now mtu = ok (out, after)) : PairsFree mem after := by
  obtain ⟨_, _, rows, -⟩ := H.witness
  have once : PairsOnce mem s := rows.1.unique_tcb
  have at_host {host : Tcp M Bf Rn Rw Ow} (start : ReadsAs mem s.rows host.rows) : PairsFree mem host ∧ PairsOnce mem host := by
    unfold PairsFree PairsOnce
    rw [start.slots]
    exact ⟨free, once⟩
  have last {host final : Tcp M Bf Rn Rw Ow} (free : PairsFree mem host) (same : final.rows = host.rows) : PairsFree mem final := by
    simpa only [PairsFree, SlotSome, same] using free
  cases segmentRoute_of_take laws run with
  | predicted start _ _ run rows =>
    obtain ⟨free, once⟩ := at_host start
    exact last (free.of_rows once ((RowsKept.refl _).of_take_predicted (laws := laws) run).pairs) rows.symm
  | @general host _ _ _ _ start shown named run =>
    obtain ⟨free, once⟩ := at_host start
    cases looked_to_run mem run with
    | dropped | ignored => exact free
    | @kept decoded _ _ _ decode read _ found =>
      have one := oneConnection_of_rowsInv rows.1 net decoded.fields.source_port decoded.fields.destination_port
      have one : OneConnection mem host.rows net decoded.fields.source_port decoded.fields.destination_port := by
        simpa only [OneConnection, TcpLayerFindFor.Answers, start.2] using one
      rw [show lookOf mem host net _ _ _ = _ from named _ decode one] at found
      rcases SegmentSteps.rows_of_found found with same | ⟨i, look⟩
      · exact last free same
      rw [look] at found
      obtain ⟨codec, sent⟩ : host.cookies = s.cookies ∧ host.cookie_sent_at = s.cookie_sent_at :=
        ⟨congrArg (·.1) shown, congrArg (·.2.1) shown⟩
      refine pairsFree_of_found laws free once one look (fun named opening _ _ _ slot => ?_) found
      refine gone decode read named (TcpLayerFindFor.find_for_congr_rows start.1.symm (fun j => (start.2 j).symm) look) ?_
        (start.slots ▸ slot)
      simpa only [Opening, cookie.Tcp.cookie_of, codec, sent] using opening

/-- A record is taken at a host that is free to answer it. -/
private theorem pairsFree_of_ready (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (free : PairsFree mem s)
    {b : Bl} {answer} (ready : FreeToTick mem s (effNow s now) b)
    (arrived : Tcp.arrive_ready mem s now b = ok (answer, after)) : PairsFree mem after := by
  obtain ⟨_, _, rows, -⟩ := H.witness
  cases readyRoute_of_arrive arrived with
  | still same => exact free.of_rows rows.1.unique_tcb (.of_rows (fun _ _ => .refl _) same)
  | reported _ same run =>
    exact free.of_rows rows.1.unique_tcb
        ((ArriveSteps.kept (key := s.key) (micros := s.micros) (now := now) |>.report laws (RowsKept.of_rows same) run).pairs)
  | taken is data run =>
    subst is
    refine pairsFree_of_take H free (fun decode read named look opening _ _ _ slot => ready.ticked _ ?_ _ _ _ slot) run
    refine opening.imp (fun asks => ?_) fun ⟨_, token⟩ => ⟨_, _, _, _, _, data, decode, read, named, look, token⟩
    cases TcpEffect.seg_of_to_run read
    exact ⟨_, _, _, data, TcpLayerTopHandshakeSpecs.asks_of_decoded decode asks,
      (TcpLayerTopHandshakeSpecs.decoded_words decode).2.1, named⟩

/-- **A record leaves no connection with the pair of a row that owes a reset.** -/
theorem _root_.TcpLayerTopRowsInvPlus.PairsFree.of_arrive (free : PairsFree mem s)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) (shut : OrphansShut mem s)
    {b : Bl} {answer} (run : (tcpTakes mem).arrive s now b = ok (answer, after)) : PairsFree mem after := by
  cases TcpEffect.arrives_of_takes run with
  | plain run never => exact pairsFree_of_ready H free (freeToTick_of_never shut never) run
  | left _ before =>
    obtain ⟨_, _, rows, -⟩ := H.witness
    exact free.of_rows rows.1.unique_tcb (ArriveSteps.kept.resets_before_answer laws (RowsKept.refl s) before).pairs
  | after may before run =>
    have ⟨⟨_, rel⟩, free, ready⟩ := free_after_resets H deferred shut free may before
    exact pairsFree_of_ready rel free ready run

end TcpLayerTopJoin
