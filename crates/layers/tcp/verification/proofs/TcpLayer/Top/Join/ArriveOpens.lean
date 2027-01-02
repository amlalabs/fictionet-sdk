import TcpLayer.Lemmas.Queue.GoFirst
import TcpLayer.Top.Join.ArriveRoute
import TcpLayer.Top.Join.ConnectionsStay
import TcpLayer.Top.Join.RowTaken
import TcpLayer.Top.Join.SynStays

/-! # What is owed for the pair of a connection that a segment opens is marked

A segment opens a connection at the row that a lookup finds, if that row listens or hands its place over from TIME-WAIT.
There the host marked what it owes for the pair (`BeforeAnswer`), and it gives the segment no reply. Any other row ran its due
timers, so they leave it as it is when the segment comes to it, and it opens none. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost TcpLayerFlow
open TcpLayerTopHandshakeSpecs (Opening)
open TcpRowKept (Settled Stays)
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopRowsInvPlusPrepare (TickDeferredReceiptPlus)
open fictionet_interface_datagrams (DatagramSharedASliceU8.datagram)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s host ticked after : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv} {now : U64}

/-- A segment for a row that its due timers leave alone lands there. -/
private theorem landed_fixed (laws : TcpStorageLaws mem) {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {i j : Usize} {row : conn.Conn Bf Rn} {closed : Bool}
    (slot : SlotSome mem host i row) (open_ : row.state ≠ .Closed) (fixed : TickFixed mem row now)
    (past : row.now.val ≤ now.val) (tick : Tcp.tick_row_for_take mem host i now = ok (closed, ticked))
    (lands : SegmentSteps.Lands mem ticked net decoded closed i j) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows j = ok (some { row with now }) := by
  obtain ⟨_, ⟨_, _, _, read⟩, ran, ended, -⟩ := slot_ticked laws slot tick
  obtain rfl := fixed past ran
  obtain ⟨-, rfl⟩ | ⟨rfl, -⟩ := lands
  · exact read
  · exact absurd ((TcpLayerTopTimersTickRelOut.stateClosed_iff _).mp ended.symm) open_

/-- What a record leaves in the place of `old`. A connection there was the one of `old`, with its SYN, or the record opened it for a
pair of `opens`. -/
def StaysOrOpens (opens : conn.Ends → Prop) (old row : conn.Conn Bf Rn) : Prop :=
  Settled row ∧ (HasFourTuple row.state → Continues old row ∧ Stays default row old ∨ opens row.ends)

theorem StaysOrOpens.of_kept {opens : conn.Ends → Prop} {old row : conn.Conn Bf Rn} (kept : SameHolder old row)
    (settled : StaysSettled old row) (steady : Steady old) : StaysOrOpens opens old row :=
  (settled steady).imp_right fun stays four =>
    .inl ⟨(Continues.of_held kept.toHeldAs kept.pair four).resolve_right id, stays⟩

/-- `rest` after a step in which no row takes a segment on the general path. -/
theorem StaysOrOpens.of_first {opens : conn.Ends → Prop} {old mid row : conn.Conn Bf Rn} (kept : SameHolder old mid)
    (stays : Stays default mid old) (rest : StaysOrOpens opens mid row) : StaysOrOpens opens old row :=
  rest.imp_right fun last four => (last four).imp_left fun ⟨same, stays'⟩ =>
    ⟨((Continues.of_held kept.toHeldAs kept.pair same.was).resolve_right id).trans same, stays'.trans stays⟩

/-- A connection after a record was one before, or the segment opened it for a pair of `opens`, and got no reply. -/
private theorem opened_of_ready (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (steady : ∀ ⦃i row⦄, SlotSome mem s i row → Steady row) {b : Bl} {answer} {opens : conn.Ends → Prop}
    (marks : ∀ {protocol d bytes decoded seg ends i row}, b = .Upward (.Transport protocol d) →
      DatagramSharedASliceU8.datagram d = ok bytes →
      fictionet_proto_tcp.segment.decode_received (TcpEffect.endpointsNetwork d.endpoints) bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ends_of (TcpEffect.endpointsNetwork d.endpoints) decoded.fields.source_port decoded.fields.destination_port = ok ends →
      Tcp.find_for mem s (TcpEffect.endpointsNetwork d.endpoints) decoded.fields.source_port decoded.fields.destination_port =
        ok (some i) →
      Opening mem s ends seg (effNow s now) → SlotSome mem s i row →
      (HasFourTuple row.state → TickFixed mem row (effNow s now)) ∧
        (row.state = .Listen ∨ row.state = .TimeWait ∧ TcpEffect.AsksToOpen seg.flags →
          after.owed_len = s.owed_len → opens ends))
    (run : Tcp.arrive_ready mem s now b = ok (answer, after)) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem after i row) : ∃ old, SlotSome mem s i old ∧ StaysOrOpens opens old row := by
  have early : effNow s now ≠ seq.FAR := fun last =>
    (TcpLayerStepClock.effNow_lt_far s now H.clock_inv.clock_lt_far).ne (congrArg UScalar.val last)
  obtain ⟨_, _, rows, -⟩ := H.witness
  cases arriveRoute_of_ready laws (oneConnection_of_rowsInv rows.1) run with
  | kept same settled =>
    obtain ⟨old, prior, kept⟩ := same.back i row slot
    obtain ⟨_, prior', settled⟩ := settled.back i row slot
    cases SlotSome.unique prior prior'
    exact ⟨old, prior, .of_kept kept settled (steady prior)⟩
  | @found _ _ _ decoded seg _ _ _ _ host k is data decode read start opening owed one look run =>
    have slots : SlotSome mem host = SlotSome mem s := start.slots
    obtain ⟨_, counted, -⟩ := rows.1.count_ok
    obtain ⟨_, look', some_, -⟩ := TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s _ counted _ decoded.fields.source_port
      decoded.fields.destination_port
    cases Library.ok_inj (look'.symm.trans look)
    obtain ⟨here, there, how⟩ := some_ k rfl
    have listens (free : ¬ HasFourTuple here.state) : here.state = .Listen :=
      how.elim (fun matched => absurd matched.1 free) (·.1.1)
    have past : here.now.val ≤ (effNow s now).val :=
      (H.clock_inv.row_now_le _ _ there).trans (by rw [effNow_val]; exact Nat.le_max_right ..)
    obtain ⟨closed, ticked, tick, since⟩ := SegmentSteps.since_tick (fun at_ => synStays_steps laws (TcpEffect.AsksToOpen seg.flags)
      at_ opens) laws id .inr (fun _ => ⟨fun _ _ slot matched => look.symm.trans
          (find_for_of_matched laws.rows one (slots ▸ slot) matched)⟩)
      rfl
      (fun tick lands may named asks same => by
        have marks := marks is data decode read named look (.inl asks) there
        by_cases live : HasFourTuple here.state
        · by_cases waits : here.state = .TimeWait
          · exact marks.2 (.inr ⟨waits, asks⟩) (same.trans owed)
          · have fixed := marks.1 live
            rcases may _ (landed_fixed laws (slots ▸ there) (fun is => by rw [is] at live; exact live) fixed past tick lands)
              with is | is | ⟨next, ran, is⟩
            · exact absurd is waits
            · rw [show here.state = _ from is] at live
              exact live.elim
            · obtain rfl := fixed le_rfl (ran early)
              rw [show here.state = _ from is] at live
              exact live.elim
        · exact marks.2 (.inl (listens live)) (same.trans owed))
      (fun tick lands named ⟨_, token, seen, hears, confirmed⟩ same => by
        have marks := marks is data decode read named look (opening (.inr ⟨token, cookie_of_ticked tick ▸ confirmed⟩)) there
        by_cases live : HasFourTuple here.state
        · cases Library.ok_inj (seen.symm.trans
            (landed_fixed laws (slots ▸ there) (fun is => by rw [is] at live; exact live) (marks.1 live) past tick lands))
          rw [show here.state = _ from hears] at live
          exact live.elim
        · have hears := listens live
          have idle : TickFixed mem here (effNow s now) := .of_early (by
            rintro (⟨-, early⟩ | ⟨waits, -⟩ | ⟨last, -⟩)
            · exact early.ne (congrArg UScalar.val ((rows.1.slot_wf k here there).listener hears).1)
            · cases hears.symm.trans waits
            · exact early last)
          refine marks.2 (.inl hears) ((same fun row is => ?_).trans owed)
          cases Library.ok_inj (is.symm.trans
            (landed_fixed laws (slots ▸ there) (by rw [hears]; nofun) idle past tick lands))
          exact rows.1.next_rtt_default k here there) run
    have before := (RowsKept.refl host).of_tick_row laws tick
    have still_ := (steady_steps (key := host.key) (micros := host.micros) laws).tick_row laws (.of_rows (steady_steps
      (key := host.key) (micros := host.micros) laws).refl rfl) tick
    rcases since with still | ⟨_, _, -, taken, -⟩
    · have slot' : SlotSome mem ticked i row := by simpa only [SlotSome, still] using slot
      obtain ⟨old, prior, kept⟩ := before.back i row slot'
      obtain ⟨_, prior', left⟩ := still_.back i row slot'
      cases SlotSome.unique prior prior'
      exact ⟨old, slots ▸ prior, .of_kept kept left.settled (steady (slots ▸ prior))⟩
    · obtain ⟨mid, first, held, stays⟩ := taken.back i row slot
      obtain ⟨old, prior, kept⟩ := before.back i mid first
      obtain ⟨_, prior', left⟩ := still_.back i mid first
      cases SlotSome.unique prior prior'
      obtain ⟨steady', stays', -⟩ := left (steady (slots ▸ prior))
      obtain ⟨settled, stays⟩ := stays steady'.settled fun _ => steady'.paced
      refine ⟨old, slots ▸ prior, .of_first kept stays' ⟨settled, fun four => ?_⟩⟩
      exact (Continues.of_held held.toHeldAs held.pair four).elim (fun last => stays.imp (⟨last, ·⟩) (· four)) .inr

/-- A record that may open no connection opens none. -/
theorem connections_of_ready (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (steady : ∀ ⦃i row⦄, SlotSome mem s i row → Steady row) {b : Bl} {answer}
    (never : ∀ {ends bytes}, ¬ TcpEffect.MayOpen mem s b ends bytes)
    (run : Tcp.arrive_ready mem s now b = ok (answer, after)) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem after i row) : ∃ old, SlotSome mem s i old ∧ StaysOrOpens (fun _ => False) old row := by
  refine opened_of_ready H steady (fun is data decode read _ _ opening _ => ?_) run slot
  exact (never ⟨_, _, is, rfl, data, TcpLayerTopHandshakeSpecs.may_open_of_opening decode read opening⟩).elim

/-- **A connection after a segment that may open one was one when the host was ready for it, or what is owed for its pair is
marked.** -/
theorem opened_of_arrive {mid : Tcp M Bf Rn Rw Ow} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) {b : Bl} {ends bytes answer}
    (may : TcpEffect.MayOpen mem s b ends bytes) (before : Tcp.resets_before_answer mem s now ends bytes = ok (true, mid))
    (steady : ∀ ⦃i row⦄, SlotSome mem mid i row → Steady row)
    (run : Tcp.arrive_ready mem mid now b = ok (answer, after)) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem after i row) : ∃ old, SlotSome mem mid i old ∧
      StaysOrOpens (fun ends => after.owed_len = mid.owed_len ∧ GoFirst mem mid ends mid.owed_len.val) old row := by
  obtain ⟨_, d, rfl, rfl, data, may⟩ := may
  obtain ⟨_, _, _, _, _, asks, step, named, words⟩ := before_answer_of_ready H deferred may before
  have time := TcpEffect.resets_before_answer_clock before
  refine opened_of_ready step.rel steady (fun {_ _ _ decoded _ _ _ _} is data' decode read named' look opening there => ?_) run slot
  cases is
  cases Library.ok_inj (data.symm.trans data')
  obtain ⟨rfl, rfl, asked⟩ := words decode
  cases Library.ok_inj (named.symm.trans named')
  obtain ⟨_, _, rows, -⟩ := step.rel.witness
  obtain ⟨_, counted, -⟩ := rows.1.count_ok
  obtain ⟨_, look', some_, -⟩ := TcpLayerTopHandshakeSpecs.find_for_spec laws.rows mid _ counted
    (TcpEffect.endpointsNetwork d.endpoints) decoded.fields.source_port decoded.fields.destination_port
  cases Library.ok_inj (look'.symm.trans look)
  obtain ⟨_, there', how⟩ := some_ _ rfl
  cases SlotSome.unique there there'
  rw [time] at opening ⊢
  refine ⟨fun live => step.fixed there (how.resolve_right fun takes => ?_), ?_⟩
  · rw [show _ = conn.State.Listen from takes.1.1] at live
    exact live
  rintro (listens | ⟨waits, opens⟩)
  · refine fun same => ⟨same, step.marks rfl ?_ look there (.inl listens)⟩
    rcases opening with opens | ⟨_, token⟩
    · cases TcpEffect.seg_of_to_run read
      exact .inl (asked opens)
    · have ⟨_, _, _, seen⟩ := there
      exact .inr ⟨_, _, there, how.resolve_left fun matched => by have := matched.1; rw [listens] at this; exact this,
        TcpLayerTopHandshakeSpecs.confirms_of_cookie decode read seen listens token⟩
  · cases TcpEffect.seg_of_to_run read
    exact fun same => ⟨same, step.marks rfl (.inl (asked opens)) look there (.inr waits)⟩

end TcpLayerTopJoin
