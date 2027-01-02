import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Conn.EndTimeWait
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Handshake.Cookie.SeatedAnswer
import TcpLayer.Top.Join.ArriveSteps
import TcpLayer.Top.Join.RowsKeptHost

/-! # The rows over the general receive path

A tick, the seat of a cookie's connection and the end of a TIME-WAIT go before the segment, and then one row takes it
(`ArriveSteps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {alone : Prop} {key : Array U8 32#usize} {micros now : U64} {At : Usize → Prop} {opens : conn.Ends → Prop}
  {Ready Taken : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} {Text : arrive.Seg → Prop}
  {origin before after : Tcp M Bf Rn Rw Ow}

namespace SegmentSteps

theorem rows_of_owe_with_ts {ends : conn.Ends} {reply : arrive.Reply} {tos : U8} {hop : Option U8}
    {present : Bool} {value echo : U32}
    (run : Tcp.owe_with_ts mem before ends reply tos hop present value echo = ok after) : after.rows = before.rows := by
  obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem run
  rfl

theorem rows_of_cookie_overflow {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {mtu : U32} {out : Option Arrived}
    (run : cookie.Tcp.cookie_overflow mem before network decoded seg now mtu = ok (out, after)) :
    after.rows = before.rows := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem before network decoded seg now mtu _).mp run with
  | queued _ _ _ _ _ _ _ _ queue | full _ _ _ _ _ _ _ _ queue =>
    cases (TcpEffect.queue_owed_effect mem _ _ _).mp queue
    all_goals rfl
  | _ => rfl

/-- A segment for which there is no row leaves the rows. -/
theorem rows_of_found {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns} {traffic : U8} {mtu : U32}
    {look : Result (Option Usize)} {out : Arrived}
    (run : Found mem before network bytes decoded seg syns traffic now mtu look out after) :
    after.rows = before.rows ∨ ∃ i, look = ok (some i) := by
  cases run with
  | untaken _ overflow | cookie _ overflow => exact .inl (rows_of_cookie_overflow overflow)
  | closed _ overflow _ _ _ _ owe => exact .inl ((rows_of_owe_with_ts owe).trans (rows_of_cookie_overflow overflow))
  | row find | moved find | gone find | goneCookie find | goneClosed find => exact .inr ⟨_, find⟩

/-- The row at `at_` listens, and the ACK `seg` confirms a cookie of the pair `ends`. -/
def Confirms (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (ends : conn.Ends) (seg : arrive.Seg)
    (now : U64) : Prop :=
  ∃ row token, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) ∧
    row.incarnation.state = .Listen ∧ cookie.Tcp.cookie_of mem s ends seg now = ok (some token)

private theorem tick_shows {at_ : Usize} {closed : Bool} (run : Tcp.tick_row_for_take mem before at_ now = ok (closed, after)) :
    (after.key, after.micros) = (before.key, before.micros) := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem before at_ now closed after).mp run <;> rfl

private theorem confirm_shows {i : Usize} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns} {mtu : U32}
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) :
    (after.key, after.micros) = (before.key, before.micros) := by
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu after).mp run <;> rfl

private theorem tick_owed_len {at_ : Usize} {closed : Bool} (run : Tcp.tick_row_for_take mem before at_ now = ok (closed, after)) :
    after.owed_len = before.owed_len := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem before at_ now closed after).mp run <;> rfl

private theorem confirm_owed_len {i : Usize} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns} {mtu : U32}
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) : after.owed_len =
        before.owed_len := by
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu after).mp run <;> rfl

private theorem hand_owed_len {i : Usize} {listener : Option Usize} {floor : Option U64}
    (run : HandOff mem before i listener after floor) : after.owed_len = before.owed_len := by
  cases run <;> rfl

private theorem hand_shows {i : Usize} {listener : Option Usize} {floor : Option U64}
    (run : HandOff mem before i listener after floor) : (after.key, after.micros) = (before.key, before.micros) := by
  cases run <;> rfl

/-- Only a row in LISTEN is confirmed by a cookie. -/
theorem listens_of_confirm {i : Usize} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns} {mtu : U32}
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) : after = before ∨
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i = ok (some row) ∧
        row.incarnation.state = .Listen := by
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu after).mp run with
  | noKey | flags | noRow | notListen => exact .inl rfl
  | noCookie _ _ slot state | noRoute _ _ slot state | synIgnored _ _ slot state | vacant _ _ slot state
  | seated _ _ slot state => exact .inr ⟨_, slot, state⟩

/-- The row in the place `i`, if there is one, may open a connection for a segment: it listens, at the latest once its timers
ran, or it may give the segment to a listener from TIME-WAIT. -/
def MayOpenAt (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (i : Usize) (now : U64) : Prop :=
  ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
    row.incarnation.state = .TimeWait ∨ row.incarnation.state = .Listen ∨ ∃ ticked,
      (now ≠ seq.FAR → TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now ticked) ∧ ticked.incarnation.state = .Listen

/-- A segment that asks for a connection confirms no cookie. -/
theorem _root_.TcpEffect.AsksToOpen.unconfirmed {flags : U8} (asks : TcpEffect.AsksToOpen flags) :
    TcpEffect.confirmBits flags ≠ arrive.ACK :=
  TcpLayerCookieListenSplit.confirmBits_ne_of_syn (Library.ok_inj ((TcpLayerHas.has_eq _ _).symm.trans asks.1))

/-- Without a cookie key, or for a segment that asks for a connection, no listener takes the connection of a cookie. -/
private theorem unconfirmed {i : Usize} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns} {mtu : U32}
    (bare : before.cookies = none ∨ TcpEffect.AsksToOpen seg.flags)
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) : before = after := by
  refine Library.ok_inj (((TcpEffect.open_cookie_listener_effect mem _ _ _ _ _ _ _ _ _).mpr ?_).symm.trans run)
  cases key : before.cookies with
  | none => exact .noKey key
  | some => exact .flags key (bare.resolve_left (key ▸ nofun)).unconfirmed

/-- A listener that takes the connection of a cookie opens the pair of the segment. -/
theorem confirm_cookie (steps : SegmentSteps mem alone key micros now At opens Ready Taken Text) (laws : TcpStorageLaws mem)
    {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {syns : Syns} {mtu : U32} (bare : alone → before.cookies = none ∨ TcpEffect.AsksToOpen seg.flags)
    (held : RowsRel mem Ready origin before)
    (pair : ∀ {row ends}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i = ok (some row) →
      row.incarnation.state = .SynReceived → Confirms mem before i ends seg now →
      ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends → At i ∧ opens ends)
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) :
    RowsRel mem Ready origin after := by
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu after).mp run with
  | vacant _ _ _ _ _ _ _ _ read => exact steps.rows held (laws.keep_vacant_row before.rows i _ read)
  | @seated _ _ _ _ seated _ _ _ _ _ sent cookies bits slot state ends cookie _ _ read accept _ seat _ =>
    obtain ⟨_, _, seen, edit⟩ := laws.rows.1 before.rows i
    obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans read))
    obtain rfl := Option.some.inj (Library.ok_inj (seen.symm.trans slot))
    obtain ⟨-, opening, -, -, due⟩ := TcpEffect.accept_syn_with_mtu_named accept
    obtain ⟨received, numbered⟩ : (TcpEffect.cookieSynAckSent seated sent now).incarnation.state = .SynReceived ∧
        (TcpEffect.cookieSynAckSent seated sent now).incarnation.isn = .Seated := by
      cases (TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp seat <;> exact ⟨opening, rfl⟩
    obtain ⟨here, opened⟩ := pair (((laws.rows.2.1 _ _ _ _ read _).2 i).trans (ite_eq_left rfl)) received
      ⟨_, _, slot, state, cookie⟩ ends
    have accepted := (TcpEffect.accept_syn_with_mtu_waiter accept state).mono fun _ is => is ▸ opened
    have seated := (TcpEffect.seat_iss_waiter seat due (.inr opening)).mono (more := opens) fun _ => False.elim
    refine steps.toRowSteps.write laws held read rfl
      (steps.seated (fun one => (bare one).elim (nomatch ·.symm.trans cookies) (·.unconfirmed bits)) here
        (.of_waiter (seated.trans (.trans ?_ accepted))) state received numbered)
    exact TcpEffect.Keeps.of_opening rfl rfl rfl (.inr opening)
  | _ => exact held

theorem hand_off (steps : SegmentSteps mem alone key micros now At opens Ready Taken Text) (laws : TcpStorageLaws mem) {i : Usize}
    {listener : Option Usize} {floor : Option U64} (held : RowsRel mem Ready origin before)
    (run : HandOff mem before i listener after floor) : RowsRel mem Ready origin after := by
  cases run with
  | none => exact held
  | vacant _ read => exact steps.rows held (laws.keep_vacant_row before.rows i _ read)
  | @live _ row next _ _ read ended =>
    rw [TcpEffect.end_time_wait_eq] at ended
    have kept : SameHolder row next := .of_waiter (TcpEffect.close_row_of ended rfl rfl rfl)
    rw [TcpEffect.close_row_eq] at ended
    obtain rfl := Library.ok_inj ended
    exact steps.toRowSteps.write laws held read rfl (steps.ended kept rfl rfl)

/-- A row that gives no reply leaves the queue as long as it was. -/
private theorem owed_len_of_arrive {last : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {reply : arrive.Reply} {tos : U8} {hop : Option U8} {value : U32} (none_ : reply = .None)
    (owe : Owe mem (if last.reports.pending then {before with rows := back (some last), reports_owed := true}
      else {before with rows := back (some last)}) network decoded seg reply tos hop value after) :
    after.owed_len = before.owed_len := by
  cases owe with
  | none => split <;> rfl
  | reset replied => exact absurd none_ replied

/-- A row that took the connection of a cookie gives the ACK no reply, and is not in TIME-WAIT, so it hands no place over. -/
private theorem unanswered_of_confirm (laws : TcpStorageLaws mem) {confirmed : Tcp M Bf Rn Rw Ow} {i : Usize} {out : Arrived}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {syns : Syns} {traffic : U8} {mtu : U32} {listener row : conn.Conn Bf Rn}
    (was : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i = ok (some listener))
    (listens : listener.incarnation.state = .Listen) (timed : listener.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (is : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row confirmed.rows i = ok (some row))
    (received : row.incarnation.state = .SynReceived)
    (confirm : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok confirmed)
    (run : AtRow mem confirmed i network bytes decoded seg traffic now mtu out after) : after.owed_len = before.owed_len := by
  have moved (same : confirmed.rows = before.rows) : False := by
    rw [same, was] at is
    obtain rfl := Option.some.inj (Library.ok_inj is)
    cases listens.symm.trans received
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu confirmed).mp confirm with
  | vacant _ _ _ _ _ _ _ _ read => exact (moved (laws.keep_vacant_row _ _ _ read)).elim
  | seated _ bits _ _ _ _ _ _ read accept _ seat end_ =>
    obtain rfl := Option.some.inj (Library.ok_inj ((read_of_select laws read).symm.trans was))
    obtain rfl := Option.some.inj (Library.ok_inj ((((laws.rows.2.1 _ _ _ _ read _).2 i).trans (ite_eq_left rfl)).symm.trans is))
    cases run with
    | refused | refusedSyn => rfl
    | taken handoff _ _ hand take =>
      rw [TcpEffect.time_wait_handoff_non_tw_eq mem _ _ _ _ _ _ _ _ _ is (by rw [received]; nofun)] at handoff
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj handoff
      cases hand with
      | vacant never | live never => cases never
      | none =>
        cases take with
        | vacant slot => cases Library.ok_inj ((read_of_select laws slot).symm.trans is)
        | live slot arrived _ _ owe =>
          obtain rfl := Option.some.inj (Library.ok_inj ((read_of_select laws slot).symm.trans is))
          exact owed_len_of_arrive
            (TcpLayerCookieSeated.seated_no_reply (bufLaw laws) listens timed accept seat end_ bits arrived) owe
  | _ => exact (moved rfl).elim

/-- The row that takes the segment opens its pair only for a SYN, and then it gives no reply. -/
theorem arrive_at (steps : SegmentSteps mem alone key micros now At opens Ready Taken Text) (laws : TcpStorageLaws mem) {i : Usize}
    (at_ : At i)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {traffic : U8} {mtu : U32} {tw : Bool} {floor : Option U64} (text : Text seg) (ticked : alone → TickedAt mem before i now)
    (shown : (before.key, before.micros) = (key, micros))
    (pair : MayOpenAt mem before i now → ∀ {ends}, ends_of network decoded.fields.source_port
      decoded.fields.destination_port = ok ends → TcpEffect.AsksToOpen seg.flags → after.owed_len = before.owed_len → opens ends)
    (held : RowsRel mem Ready origin before)
    (run : Arrive mem before i network bytes decoded seg traffic now mtu tw floor after) :
    RowsRel mem Taken origin after := by
  cases run with
  | vacant read => exact taken_rows (steps.none_taken held) (laws.keep_vacant_row before.rows i _ read)
  | @live row _ last back _ _ _ _ _ read take settle _ owed =>
    have kept := TcpEffect.arrive_row_with_mtu_waiter_of_states
      (TcpEffect.arrive_syn_sent_waiter_of_text TcpEffect.arrive_text_waiter) TcpEffect.arrive_open_with_waiter
      (fun ran listens named asks unanswered => pair (fun row seen => by
        cases Library.ok_inj (seen.symm.trans (read_of_select laws read))
        exact .inr (.inr ⟨_, ran, listens⟩)) named asks (owed_len_of_arrive unanswered owed)) take
    have first (one : alone) := ticked one row (read_of_select laws read)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj shown
    have written : RowsRel mem Taken origin
        (if last.reports.pending then {before with rows := back (some last), reports_owed := true}
          else {before with rows := back (some last)}) := by
      split <;> exact steps.write laws held read rfl
        (steps.segment at_ text (.of_waiter (((TcpEffect.settle_taken_syn_waiter settle).mono fun _ => False.elim).trans
            kept)) first take settle)
    cases owed with
    | none => exact written
    | reset _ _ owe => exact taken_rows written (rows_of_owe_with_ts owe)

/-- The place `j` that the segment comes to once the timers of the row found at `i` ran, and closed it if `closed`. -/
def Lands (mem : memory.Memory M Bf Rn Rw Ow) (ticked : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (closed : Bool) (i j : Usize) : Prop :=
  closed = false ∧ j = i ∨ closed = true ∧
    Tcp.find_for mem ticked network decoded.fields.source_port decoded.fields.destination_port = ok (some j)

/-- A TIME-WAIT that hands its place over is CLOSED after the segment. -/
private theorem closed_handed (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i j at_ : Usize} {floor next : Option U64}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {traffic : U8} {mtu : U32} {tw : Bool} (hand : HandOff mem before i (some j) h floor)
    (take : Arrive mem h at_ network bytes decoded seg traffic now mtu tw next after) {row : conn.Conn Bf Rn}
    (slot : SlotSome mem after i row) : row.incarnation.state = .Closed := by
  obtain ⟨old, there, kept⟩ := (ArriveSteps.holders.toSegmentSteps.arrive_at laws (At := fun _ => True) (opens := fun _ => True)
    trivial trivial nofun rfl (fun _ _ _ _ _ => trivial) (RowsKept.refl h) take).back i row slot
  refine kept.closed ?_
  cases hand with
  | vacant _ read =>
    obtain ⟨_, _, _, seen⟩ := there
    obtain ⟨_, _, vacant, edit⟩ := laws.rows.1 before.rows i
    obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans read))
    rw [laws.rows.2.2.2 _ _ _ read] at seen
    cases Library.ok_inj (seen.symm.trans vacant)
  | none hand => cases hand
  | live _ read ended =>
    rw [TcpEffect.end_time_wait_eq, TcpEffect.close_row_eq] at ended
    rw [((slot_write laws read rfl).2.1 _ there).1, ← Library.ok_inj ended]

/-- A take that finds a row ticks it first. Then the row takes the segment, or the one found when the timers closed it. A
TIME-WAIT hands the segment to the listener found, and closes. A segment that opens a connection gets no reply. -/
theorem since_tick {Ready Taken : Usize → Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    (steps : ∀ at_, SegmentSteps mem alone key micros now (· = at_) opens (Ready at_) (Taken at_) Text) (laws : TcpStorageLaws mem)
        {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {traffic : U8} {mtu : U32} {out : Arrived} (text : Text seg)
        (bare : alone → before.cookies = none ∨ TcpEffect.AsksToOpen seg.flags)
    (one : alone → Sole mem before network decoded.fields.source_port decoded.fields.destination_port (ok (some i)))
    (shown : (before.key, before.micros) = (key, micros))
    (asks : ∀ {closed ticked at_ ends}, Tcp.tick_row_for_take mem before i now = ok (closed, ticked) →
      Lands mem ticked network decoded closed i at_ → MayOpenAt mem ticked at_ now →
      ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends →
      TcpEffect.AsksToOpen seg.flags → after.owed_len = before.owed_len → opens ends)
    (confirms : ∀ {closed ticked at_ ends}, Tcp.tick_row_for_take mem before i now = ok (closed, ticked) →
      Lands mem ticked network decoded closed i at_ →
      ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends →
      Confirms mem ticked at_ ends seg now → ((∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows at_ =
        ok (some row) → row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT) → after.owed_len = before.owed_len) →
            opens ends)
    (run : Found mem before network bytes decoded seg syns traffic now mtu (ok (some i)) out after) :
    ∃ closed ticked, Tcp.tick_row_for_take mem before i now = ok (closed, ticked) ∧ (after.rows = ticked.rows ∨
      ∃ j at_, Lands mem ticked network decoded closed i j ∧ RowsRel mem (Taken at_) ticked after ∧
        (at_ = j ∨ ∀ row, SlotSome mem after j row → row.incarnation.state = .Closed)) := by
  have start (j : Usize) (at_ : Tcp M Bf Rn Rw Ow) : RowsRel mem (Ready j) at_ at_ := .of_rows (steps j).refl rfl
  have arrived {closed ticked confirmed} {j : Usize} (tick : Tcp.tick_row_for_take mem before i now = ok (closed, ticked))
      (lands : Lands mem ticked network decoded closed i j) (first : alone → TickedAt mem ticked j now)
      (confirm : cookie.Tcp.confirm_cookie mem ticked j network decoded seg syns now mtu = ok confirmed)
      (arrival : AtRow mem confirmed j network bytes decoded seg traffic now mtu out after) :
      ∃ j at_, Lands mem ticked network decoded closed i j ∧ RowsRel mem (Taken at_) ticked after ∧
        (at_ = j ∨ ∀ row, SlotSome mem after j row → row.incarnation.state = .Closed) := by
    have bare (one' : alone) : ticked.cookies = none ∨ TcpEffect.AsksToOpen seg.flags :=
      (bare one').imp_left (TcpLayerCookie.tick_row_for_take_cookies mem tick).trans
    have first (one' : alone) : TickedAt mem confirmed j now := unconfirmed (bare one') confirm ▸ first one'
    have shown : (confirmed.key, confirmed.micros) = (key, micros) :=
      (confirm_shows confirm).trans ((tick_shows tick).trans shown)
    have queue : ticked.owed_len = before.owed_len := tick_owed_len tick
    have seats {row ends} (is : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row confirmed.rows j = ok (some row))
        (received : row.incarnation.state = .SynReceived) (confirmed_ : Confirms mem ticked j ends seg now)
        (named : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends) : opens ends :=
      confirms tick lands named confirmed_ fun timed => by
        obtain ⟨_, _, was, listens, -⟩ := confirmed_
        exact (unanswered_of_confirm laws was listens (timed _ was) is received confirm arrival).trans queue
    cases arrival with
    | refused | refusedSyn =>
      exact ⟨j, j, lands, (steps j).none_taken
        ((steps j).confirm_cookie laws bare (start j _)
            (fun is received confirmed named => ⟨rfl, seats is received confirmed named⟩)
          confirm), .inl rfl⟩
    | @taken _ handed _ _ _ _ handoff _ _ hand take =>
      have first (one' : alone) := (first one').of_hand laws handoff hand
      -- A row that took the connection of a cookie is not in TIME-WAIT, so it does not hand its place over.
      have ready := (steps (handoffSlot handed j)).confirm_cookie laws bare (start _ _) (fun read state confirmed named => by
        refine ⟨?_, seats read state confirmed named⟩
        rw [TcpEffect.time_wait_handoff_non_tw_eq mem _ _ _ _ _ _ _ _ _ read (by rw [state]; nofun)] at handoff
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj handoff
        rfl) confirm
      have queue := (hand_owed_len hand).trans ((confirm_owed_len confirm).trans queue)
      refine ⟨j, _, lands, (steps _).arrive_at laws rfl text first ((hand_shows hand).trans shown)
        (fun may _ named asked same => asks tick lands (fun row read => ?_) named asked (same.trans queue))
        ((steps _).hand_off laws ready hand) take, ?_⟩
      · rcases listens_of_confirm confirm with rfl | ⟨_, there, listens⟩
        · cases hand with
          | none none_ => subst none_; exact may row read
          | _ =>
            refine .inl (of_not_not fun other => ?_)
            rw [TcpEffect.time_wait_handoff_non_tw_eq mem _ _ _ _ _ _ _ _ _ read other] at handoff
            cases (Library.ok_pair_inj handoff).2.trans ‹_›
        · cases Library.ok_inj (read.symm.trans there)
          exact .inr (.inl listens)
      cases handed with
      | none => exact .inl rfl
      | some => exact .inr fun _ => closed_handed laws hand take
  cases run with
  | untaken find | cookie find | closed find => cases Library.ok_inj find
  | row find tick confirm arrival =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, .inr (arrived tick (.inl ⟨rfl, rfl⟩) (fun _ => .of_tick laws tick) confirm arrival)⟩
  | moved find tick again confirm arrival =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, .inr (arrived tick (.inr ⟨rfl, again⟩) (fun one' => .of_again laws (one one') tick again)
      confirm arrival)⟩
  | gone find tick _ overflow | goneCookie find tick _ overflow =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, .inl (rows_of_cookie_overflow overflow)⟩
  | goneClosed find tick _ overflow _ _ _ _ _ owe =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, .inl ((rows_of_owe_with_ts owe).trans (rows_of_cookie_overflow overflow))⟩

end SegmentSteps

namespace TransportSteps

open SegmentSteps (taken_rows)

theorem tick_row (steps : TransportSteps mem alone key micros now Ready Taken At opens) (laws : TcpStorageLaws mem) {at_ : Usize}
    {closed : Bool} (held : RowsRel mem Ready origin before)
    (run : Tcp.tick_row_for_take mem before at_ now = ok (closed, after)) : RowsRel mem Ready origin after := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem before at_ now closed after).mp run with
  | vacant slot => exact steps.rows held (laws.rows.2.2.2 _ _ _ slot)
  | @live row _ _ slot tick =>
    have clocked : Ready at_ row { row with now := if now > row.now then now else row.now } :=
      steps.clocked (by split <;> scalar_tac)
    refine steps.toRowSteps.write laws held slot rfl ?_
    dsimp only [TcpLayerTickRowForTake.TickRun] at tick
    split at tick
    · exact steps.trans clocked (steps.ticked tick)
    · exact tick ▸ clocked

/-- After the timers of the row it finds, a take changes the rows by the steps of `arrive`. -/
theorem since_tick (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem) {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {traffic : U8} {mtu : U32} {out : Arrived}
    (one : alone → Alone mem before network decoded.fields.source_port decoded.fields.destination_port (ok (some i)))
    (shown : (before.key, before.micros) = (key, micros))
    (run : Found mem before network bytes decoded seg syns traffic now mtu (ok (some i)) out after) :
    ∃ closed ticked, Tcp.tick_row_for_take mem before i now = ok (closed, ticked) ∧ RowsRel mem Taken ticked after := by
  obtain ⟨closed, ticked, tick, since⟩ := SegmentSteps.since_tick (Ready := fun _ => Ready) (Taken := fun _ => Taken)
    (fun _ => steps.toSegmentSteps.mono (fun _ _ => trivial) fun _ _ => trivial) laws trivial (.inl ∘ (·.key) ∘ one)
    ((·.toSole) ∘ one) shown (opens := fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) run
  exact ⟨closed, ticked, tick, since.elim (taken_rows (steps.none_taken (.of_rows steps.refl rfl))) fun ⟨_, _, _, rows, _⟩ => rows⟩

private theorem found (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {traffic : U8} {mtu : U32} {look : Result (Option Usize)} {out : Arrived}
    (one : alone → Alone mem before network decoded.fields.source_port decoded.fields.destination_port look)
    (shown : (before.key, before.micros) = (key, micros)) (held : RowsRel mem Ready origin before)
    (run : Found mem before network bytes decoded seg syns traffic now mtu look out after) :
    RowsRel mem Taken origin after := by
  rcases SegmentSteps.rows_of_found run with same | ⟨_, rfl⟩
  · exact taken_rows (steps.none_taken held) same
  · obtain ⟨_, _, tick, since⟩ := steps.since_tick laws one shown run
    exact steps.then_taken (steps.tick_row laws held tick) since

theorem take_general_looked (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {traffic : U8} {mtu : U32} {looked : Lookup} {out : Arrived}
    (one : alone → ∀ decoded, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      Alone mem before network decoded.fields.source_port decoded.fields.destination_port
        (lookOf mem before network decoded.fields.source_port decoded.fields.destination_port looked))
    (shown : (before.key, before.micros) = (key, micros)) (held : RowsRel mem Ready origin before)
    (run : Tcp.take_general_looked mem before network bytes syns traffic now mtu looked = ok (out, after)) :
    RowsRel mem Taken origin after := by
  cases looked_to_run mem run with
  | dropped _ | ignored _ _ _ => exact steps.none_taken held
  | kept decode _ _ found => exact steps.found laws (fun one' => one one' _ decode) shown held found

end TransportSteps

/-- Reads outside the selected slot of an arrival. -/
private def OtherSlots (mem : memory.Memory M Bf Rn Rw Ow) (slot : Usize)
    (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows j

private theorem other_slots_after_cookie (laws : TcpStorageLaws mem) {slot : Usize}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32} {row : conn.Conn Bf Rn}
    (selected : SlotSome mem before slot row) (notTw : row.incarnation.state ≠ .TimeWait)
    (run : cookie.Tcp.confirm_cookie mem before slot net decoded seg syns now mtu = ok after) :
    OtherSlots mem slot before after ∧ ∃ next, SlotSome mem after slot next ∧ next.incarnation.state ≠ .TimeWait := by
  cases (TcpEffect.open_cookie_listener_effect mem before slot net decoded seg syns now mtu after).mp run with
  | vacant _ _ _ _ _ _ _ _ read =>
    have same := laws.keep_vacant_row _ _ _ read
    exact ⟨fun _ _ => by rw [same], row, by simpa only [SlotSome, same] using selected, notTw⟩
  | @seated _ initial listener accepted seated _ _ _ writeback _ sent _ _ read _ _ _ _ _ mutable accept _ seat _ =>
    obtain ⟨_, _, observed, actual⟩ := laws.rows.1 before.rows slot
    obtain rfl := congrArg Prod.fst (Library.ok_inj (actual.symm.trans mutable))
    obtain rfl := Option.some.inj (Library.ok_inj (observed.symm.trans read))
    let next := TcpEffect.cookieSynAckSent seated sent now
    obtain ⟨count, counted, inside, _⟩ := selected
    obtain ⟨sameCount, reads⟩ := laws.rows.2.1 _ _ _ _ mutable next
    have opened := (TcpEffect.accept_syn_with_mtu_named accept).2.1
    have placed : (TcpEffect.cookieSynAckSent seated sent now).incarnation.state = .SynReceived := by
      cases (TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp seat <;> exact opened
    exact ⟨fun j other => by rw [reads, ite_eq_right other],
      next, ⟨count, sameCount.trans counted, inside, by rw [reads, ite_eq_left rfl]⟩,
      fun went => conn.State.noConfusion (placed.symm.trans went)⟩
  | _ => exact ⟨fun _ _ => rfl, row, selected, notTw⟩

private theorem other_slots_of_take (laws : TcpStorageLaws mem) {slot : Usize}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {traffic : U8} {now : U64} {mtu : U32} {result : Arrived} {row : conn.Conn Bf Rn}
    (selected : SlotSome mem before slot row) (notTw : row.incarnation.state ≠ .TimeWait)
    (run : AtRow mem before slot net bytes decoded seg traffic now mtu result after) :
    OtherSlots mem slot before after := by
  cases run with
  | refused | refusedSyn => exact fun _ _ => rfl
  | taken handoff _ _ hand take =>
    obtain ⟨_, none_⟩ := Prod.mk.inj (Library.ok_inj
      (handoff.symm.trans (TcpEffect.time_wait_handoff_non_tw_eq mem _ _ net _ _ seg _ mtu _
        (by obtain ⟨_, _, _, read⟩ := selected; exact read) notTw)))
    subst none_
    cases hand with
    | vacant moved _ | live moved _ _ => cases moved
    | none =>
      cases take with
      | vacant read =>
        intro j _
        rw [laws.keep_vacant_row _ _ _ read]
      | @live old _ written back _ _ _ _ _ read _ _ _ owe =>
        have otherRows : OtherSlots mem slot before
            (if written.reports.pending then { before with rows := back (some written), reports_owed := true }
             else { before with rows := back (some written) }) := by
          intro j other
          obtain ⟨_, stored⟩ := laws.rows.2.1 _ _ _ _ read written
          have outside : j ≠ handoffSlot none slot := other
          split <;> exact (stored j).trans (ite_eq_right outside)
        cases owe with
        | none => exact otherRows
        | reset _ _ queued =>
          intro j other
          rw [SegmentSteps.rows_of_owe_with_ts queued]
          exact otherRows j other

/-- Lookup, cookie confirmation and arrival leave the other slots of a retained row alone. -/
theorem found_other_of_retained_tick (laws : TcpStorageLaws mem)
    {start ticked final : Tcp M Bf Rn Rw Ow} {slot : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {traffic : U8} {now : U64} {mtu : U32} {result : Arrived} {row : conn.Conn Bf Rn}
    (tick : Tcp.tick_row_for_take mem start slot now = ok (false, ticked))
    (selected : SlotSome mem ticked slot row) (notTw : row.incarnation.state ≠ .TimeWait)
    (found : Found mem start network bytes decoded seg syns traffic now mtu (ok (some slot)) result final) :
    ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows j := by
  cases found with
  | untaken no | closed no | cookie no => cases Library.ok_inj no
  | gone same tickRun | goneClosed same tickRun | goneCookie same tickRun | moved same tickRun =>
    obtain rfl := Option.some.inj (Library.ok_inj same)
    cases congrArg Prod.fst (Library.ok_inj (tickRun.symm.trans tick))
  | row same tickRun confirm arrival =>
    obtain rfl := Option.some.inj (Library.ok_inj same)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (tickRun.symm.trans tick))
    obtain ⟨beforeTake, row, selected, notTw⟩ := other_slots_after_cookie laws selected notTw confirm
    intro j other
    exact (other_slots_of_take laws selected notTw arrival j other).trans (beforeTake j other)

/-- When a tick retains the target and it is outside TIME-WAIT, confirmation and arrival write that slot alone. -/
theorem take_other_of_retained_tick (laws : TcpStorageLaws mem)
    {start clocked ticked final : Tcp M Bf Rn Rw Ow} {slot : Usize}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {syns : Syns} {traffic : U8} {now eff : U64} {mtu : U32} {result : Arrived} {row : conn.Conn Bf Rn}
    (clock : Tcp.step_clock mem start now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (accepted : syn_ignored seg.flags syns net = ok false)
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (false, ticked))
    (selected : SlotSome mem ticked slot row) (notTw : row.incarnation.state ≠ .TimeWait)
    (run : TcpEffect.takeGeneral mem start net bytes syns traffic now mtu = ok (result, final)) :
    ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows j := by
  cases TcpLayerTakeGeneral.to_run mem run with
  | dropped _ rejected => cases Library.ok_inj (rejected.symm.trans decode)
  | ignored _ decodedRun segRun ignored =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (decodedRun.symm.trans decode))
    obtain rfl := Library.ok_inj (segRun.symm.trans segment)
    cases Library.ok_inj (ignored.symm.trans accepted)
  | kept clockRun decodedRun segRun _ found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans clock))
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (decodedRun.symm.trans decode))
    obtain rfl := Library.ok_inj (segRun.symm.trans segment)
    rw [find] at found
    exact found_other_of_retained_tick laws tick selected notTw found

/-- The take after a completed tick keeps every row in the ticked host. -/
theorem rowsKept_after_take_tick (laws : TcpStorageLaws mem)
    {start clocked ticked final : Tcp M Bf Rn Rw Ow} {slot : Usize} {closed : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {syns : Syns} {traffic : U8} {now eff : U64} {mtu : U32} {result : Arrived}
    (clock : Tcp.step_clock mem start now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags syns net = ok false)
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (closed, ticked))
    (run : TcpEffect.takeGeneral mem start net bytes syns traffic now mtu = ok (result, final)) :
    RowsKept mem ticked final fun _ => True := by
  cases TcpLayerTakeGeneral.to_run mem run with
  | dropped _ rejected => cases Library.ok_inj (rejected.symm.trans decode)
  | ignored _ decodedRun segRun ignored =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (decodedRun.symm.trans decode))
    obtain rfl := Library.ok_inj (segRun.symm.trans segment)
    cases Library.ok_inj (ignored.symm.trans admitted)
  | kept clockRun decodedRun segRun _ found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans clock))
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (decodedRun.symm.trans decode))
    obtain rfl := Library.ok_inj (segRun.symm.trans segment)
    obtain ⟨_, _, tickRun, rows⟩ := (ArriveSteps.holders (mem := mem)).toTransportSteps.since_tick laws nofun rfl (find ▸ found)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (tickRun.symm.trans tick))
    exact rows

end TcpLayerTopJoin
