import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.PersistentListenerSlot
import TcpLayer.Effect.Cookie.CookieOf
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener

/-! Leaf row-agreement congruence lemmas for the general TCP receive path.

Each helper preserves every non-row field of `Tcp` (including `too_big` and
`flows`), uses `RowsAgree` directly, and requires at most `RowsLawful` on
mutating leaves (`tick_row_for_take` and `confirm_cookie`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

open Machines.Storage (RowsAgree)

set_option autoImplicit false

namespace TcpLayerSameRows

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem loopFirst_mono {β : Type _} {n start : Usize}
    {SkipA SkipB : Usize → Prop} {HitA HitB : Usize → β → Prop} {dflt out : β}
    (hSkip : ∀ i, SkipA i → SkipB i) (hHit : ∀ i r, HitA i r → HitB i r)
    (run : Loop.LoopFirst n SkipA HitA dflt start out) :
    Loop.LoopFirst n SkipB HitB dflt start out := by
  cases run with
  | hit fromStart below before atHit =>
    exact .hit fromStart below (fun j h1 h2 => hSkip j (before j h1 h2)) (hHit _ _ atHit)
  | none all =>
    exact .none (fun j h1 h2 => hSkip j (all j h1 h2))

/-! ## Clock -/

/-- Stepping the host clock only updates `clock`, leaving row tables untouched. -/
theorem tcp_step_clock_rows {host next : Host} {other : C} {now eff : U64}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.step_clock tcp host now = ok (eff, next)) :
    Tcp.step_clock tcp { host with rows := other } now =
      ok (eff, { next with rows := other }) ∧ RowsAgree rowOps next.rows other := by
  obtain ⟨hEff, hNext⟩ := TcpLayerStepClock.step_clock_ok tcp run
  have clockOther : TcpLayerStepClock.effNow ({ host with rows := other } : Host) now =
      TcpLayerStepClock.effNow host now := rfl
  subst hEff
  subst hNext
  refine ⟨?_, same⟩
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, clockOther]

/-! ## Row lookup -/

/-- The general row lookup reads only `count` and `row`, so row-agreeing tables
return the same slot. -/
theorem tcp_find_for_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {source destination : U16}
    {found : Option Usize}
    (run : Tcp.find_for tcp host network source destination = ok found) :
    Tcp.find_for tcp { host with rows := other } network source destination = ok found :=
  TcpLayerFindFor.find_for_congr_answers (mem := tcp) same.count.symm
    (TcpLayerFindFor.answers_of_rows (mem := tcp) fun j => (same.row j).symm) run

/-- The listener-only row lookup reads only `count` and `row`, so row-agreeing
tables return the same listener slot. -/
theorem tcp_find_for_listener_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {source destination : U16}
    {found : Option Usize}
    (run : Tcp.find_for_with true tcp host network source destination = ok found) :
    Tcp.find_for_with true tcp { host with rows := other } network source destination = ok found := by
  obtain ⟨count, hCount, search⟩ :=
    (TcpLayerFindFor.find_for_listener_effect (mem := tcp) host network source destination found).mp
      run
  have hAns : ∀ j m, TcpLayerFindFor.Answers tcp host.rows network source destination j m →
      TcpLayerFindFor.Answers tcp other network source destination j m :=
    TcpLayerFindFor.answers_of_rows (mem := tcp) (fun j => (same.row j).symm)
  refine (TcpLayerFindFor.find_for_listener_effect (mem := tcp) { host with rows := other }
    network source destination found).mpr ⟨count, same.count.symm.trans hCount, ?_⟩
  exact loopFirst_mono
    (fun i h => h.elim (fun hc => Or.inl (hAns i .Connection hc)) (fun hn => Or.inr (hAns i .No hn)))
    (fun i r ⟨hl, hr⟩ => ⟨hAns i .Listener hl, hr⟩)
    search

/-- Both modes of `find_for_with` return the same slot on row-agreeing tables. -/
theorem tcp_find_for_with_rows (listenerOnly : Bool) {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {source destination : U16}
    {found : Option Usize}
    (run : Tcp.find_for_with listenerOnly tcp host network source destination = ok found) :
    Tcp.find_for_with listenerOnly tcp { host with rows := other } network source destination =
      ok found := by
  cases listenerOnly with
  | false => exact tcp_find_for_rows same run
  | true => exact tcp_find_for_listener_rows same run

/-! ## Row tick -/

/-- Ticking the matched row before arrival produces the same closed flag,
preserves every non-row field, and keeps the returned row tables in agreement. -/
theorem tcp_tick_row_for_take_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} {at_ : Usize} {now : U64} {closed : Bool}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.tick_row_for_take tcp host at_ now = ok (closed, next)) :
    ∃ written, Tcp.tick_row_for_take tcp { host with rows := other } at_ now =
      ok (closed, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  obtain ⟨value, putLeft, putRight, leftBorrow, rightBorrow, agreeBack⟩ := same.borrow law at_
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect tcp host at_ now closed next).mp run with
  | vacant slot =>
    obtain ⟨hVal, hBack⟩ := Prod.mk.inj (Library.ok_inj (slot.symm.trans leftBorrow))
    subst hVal
    subst hBack
    refine ⟨putRight none, ?_, agreeBack⟩
    exact (TcpLayerTickRowForTake.tick_row_for_take_effect tcp { host with rows := other }
      at_ now false { host with rows := putRight none }).mpr (.vacant rightBorrow)
  | @live row row1 back slot tickRun =>
    obtain ⟨hVal, hBack⟩ := Prod.mk.inj (Library.ok_inj (slot.symm.trans leftBorrow))
    subst hVal
    subst hBack
    refine ⟨putRight (some row1), ?_, agreeBack row1⟩
    exact (TcpLayerTickRowForTake.tick_row_for_take_effect tcp { host with rows := other }
      at_ now (TcpLayerTickRowForTake.stateClosed row1.incarnation.state)
      (TcpLayerTickRowForTake.raiseFlags row1 { host with rows := putRight (some row1) })).mpr
      (.live rightBorrow tickRun)

/-! ## Reset checks and TIME-WAIT handoff -/

/-- `row_would_owe_reset` reads only the target slot. -/
theorem tcp_row_would_owe_reset_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) (at_ : Usize) (seg : arrive.Seg) :
    Tcp.row_would_owe_reset tcp { host with rows := other } at_ seg =
      Tcp.row_would_owe_reset tcp host at_ seg :=
  TcpLayerRowWouldOweReset.eq_of_row tcp seg (same.row at_).symm

/-- `syn_would_owe_reset` reads only the target slot. -/
theorem tcp_syn_would_owe_reset_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) (at_ : Usize) (seg : arrive.Seg)
    (mss : Option U16) (network : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    Tcp.syn_would_owe_reset tcp { host with rows := other } at_ seg mss network mtu =
      Tcp.syn_would_owe_reset tcp host at_ seg mss network mtu := by
  unfold Tcp.syn_would_owe_reset
  simp only [← same.row at_]

/-- `time_wait_handoff` reads only rows, the listener scan, and the SYN reset
check, so row-agreeing tables return the same offer and handoff slot. -/
theorem tcp_time_wait_handoff_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {source destination : U16}
    {seg : arrive.Seg} {mss : Option U16} {mtu : U32}
    {offers : Bool} {handed : Option Usize}
    (run : Tcp.time_wait_handoff tcp host at_ network source destination seg mss mtu =
      ok (offers, handed)) :
    Tcp.time_wait_handoff tcp { host with rows := other } at_ network source destination seg mss mtu =
      ok (offers, handed) := by
  rw [TcpEffect.time_wait_handoff_eq] at run ⊢
  by_cases syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true
  · rw [ite_eq_left syn] at run ⊢
    dsimp only at run ⊢
    obtain ⟨old, hOld, run⟩ := Library.bind_ok_inv run
    rw [← same.row at_, hOld, Std.bind_ok]
    cases old with
    | none => exact run
    | some previous =>
      dsimp only at run ⊢
      cases hState : previous.incarnation.state
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run; exact run
      · simp only [hState] at run
        obtain ⟨selected, hFind, run⟩ := Library.bind_ok_inv run
        rw [tcp_find_for_listener_rows same hFind, Std.bind_ok]
        cases selected with
        | none => exact run
        | some listener =>
          dsimp only at run ⊢
          obtain ⟨row, hRow, run⟩ := Library.bind_ok_inv run
          rw [← same.row listener, hRow, Std.bind_ok]
          cases row with
          | none => exact run
          | some next =>
            dsimp only at run ⊢
            obtain ⟨fresh, hFresh, run⟩ := Library.bind_ok_inv run
            rw [hFresh, Std.bind_ok]
            by_cases hF : fresh = true
            · rw [ite_eq_left hF] at run ⊢
              rw [tcp_syn_would_owe_reset_rows same]
              exact run
            · rw [ite_eq_right hF] at run ⊢
              exact run
  · rw [ite_eq_right syn] at run ⊢
    exact run

/-! ## Owed ring and reset queueing -/

/-- Queueing an owed control segment touches only the owed ring and leaves rows
unchanged. -/
theorem tcp_queue_owed_rows {host next : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) {entry : Owed} {queued : Bool}
    (run : Tcp.queue_owed tcp host entry = ok (queued, next)) :
    Tcp.queue_owed tcp { host with rows := other } entry =
      ok (queued, { next with rows := other }) ∧ RowsAgree rowOps next.rows other := by
  have hRows : next.rows = host.rows := by
    cases (TcpEffect.queue_owed_effect tcp host entry (queued, next)).mp run <;> rfl
  refine ⟨?_, hRows ▸ same⟩
  rw [TcpEffect.queue_owed_rows, run, Std.bind_ok]

/-- Queueing a reply with `owe_with_ts` touches only the owed ring and advice
flag, leaving rows unchanged. -/
theorem tcp_owe_with_ts_rows {host next : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsPresent : Bool} {tsVal tsEcr : U32}
    (run : Tcp.owe_with_ts tcp host ends reply tos hop tsPresent tsVal tsEcr = ok next) :
    Tcp.owe_with_ts tcp { host with rows := other } ends reply tos hop tsPresent tsVal tsEcr =
      ok { next with rows := other } ∧ RowsAgree rowOps next.rows other := by
  have hFrame := TcpEffect.owe_with_ts_frame tcp run
  obtain ⟨_, _, _, hEq⟩ := hFrame
  have hRows : next.rows = host.rows := by rw [hEq]
  refine ⟨?_, hRows ▸ same⟩
  rw [TcpEffect.Tcp.owe_with_ts_eq] at run ⊢
  by_cases adv : TcpEffect.Tcp.replyAdvises reply = true
  · rw [ite_eq_left adv] at run ⊢
    cases Library.ok_inj run
    rfl
  · rw [ite_eq_right adv] at run ⊢
    cases reply with
    | None =>
      cases Library.ok_inj run
      rfl
    | Advise =>
      cases Library.ok_inj run
      rfl
    | Reset seq =>
      dsimp only at run ⊢
      obtain ⟨⟨queued, queuedHost⟩, hQueue, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have hOther := (tcp_queue_owed_rows same hQueue).1
      rw [hOther, Std.bind_ok]
      rfl
    | ResetAck ack =>
      simp only [lift, Std.bind_ok] at run ⊢
      obtain ⟨⟨queued, queuedHost⟩, hQueue, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have hOther := (tcp_queue_owed_rows same hQueue).1
      rw [hOther, Std.bind_ok]
      rfl

/-! ## Cookies and cookie listener confirmation -/

private theorem slotSkip_of_rowsAgree {rows other : C}
    (same : RowsAgree rowOps rows other)
    {network : fictionet_proto_tcp.segment.Network} {port : U16} {i : Usize}
    (skip : TcpEffect.SlotSkip tcp rows network port i) :
    TcpEffect.SlotSkip tcp other network port i := by
  cases skip with
  | empty read => exact .empty ((same.row i).symm.trans read)
  | noPort read listener => exact .noPort ((same.row i).symm.trans read) listener
  | otherPort read listener otherPort =>
    exact .otherPort ((same.row i).symm.trans read) listener otherPort
  | released read listener orphaned =>
    exact .released ((same.row i).symm.trans read) listener orphaned
  | closed read listener kept state =>
    exact .closed ((same.row i).symm.trans read) listener kept state
  | unbound read listener kept state bound =>
    exact .unbound ((same.row i).symm.trans read) listener kept state bound

private theorem slotHit_of_rowsAgree {rows other : C}
    (same : RowsAgree rowOps rows other)
    {network : fictionet_proto_tcp.segment.Network} {port : U16} {i : Usize} {out : Option Usize}
    (hit : TcpEffect.SlotHit tcp rows network port i out) :
    TcpEffect.SlotHit tcp other network port i out := by
  cases hit with
  | holds read listener kept state bound =>
    exact .holds ((same.row i).symm.trans read) listener kept state bound

/-- Searching for a persistent listener port reads only `count` and `row`. -/
theorem tcp_persistent_listener_slot_rows {host : Host} {other : C}
    (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network} {port : U16} {found : Option Usize}
    (run : Tcp.persistent_listener_slot tcp host network port = ok found) :
    Tcp.persistent_listener_slot tcp { host with rows := other } network port = ok found := by
  cases (TcpEffect.persistent_listener_slot_effect tcp host network port found).mp run with
  | scan count search =>
    refine (TcpEffect.persistent_listener_slot_effect tcp { host with rows := other }
      network port found).mpr (.scan (same.count.symm.trans count) ?_)
    exact loopFirst_mono
      (fun _ h => slotSkip_of_rowsAgree same h)
      (fun _ _ h => slotHit_of_rowsAgree same h)
      search

/-- Validating a cookie confirmation reads only `cookie_sent_at` and `cookies`. -/
theorem tcp_cookie_of_rows {host : Host} {other : C}
    (ends : conn.Ends) (seg : arrive.Seg) (now : U64) {mss : Option (U16 × U32)}
    (run : cookie.Tcp.cookie_of tcp host ends seg now = ok mss) :
    cookie.Tcp.cookie_of tcp { host with rows := other } ends seg now = ok mss := by
  refine (TcpEffect.Cookie.cookie_of_effect tcp { host with rows := other } ends seg now mss).mpr ?_
  cases (TcpEffect.Cookie.cookie_of_effect tcp host ends seg now mss).mp run with
  | noCookieSent never => exact .noCookieSent never
  | wrongFlags sent flags => exact .wrongFlags sent flags
  | tooOld sent flags old => exact .tooOld sent flags old
  | noKey sent flags fresh noCodec => exact .noKey sent flags fresh noCodec
  | validated sent flags fresh keyed validate =>
    exact .validated sent flags fresh keyed validate
  | probed sent flags fresh keyed ackMiss probeHit =>
    exact .probed sent flags fresh keyed ackMiss probeHit
  | invalid sent flags fresh keyed ackMiss probeMiss =>
    exact .invalid sent flags fresh keyed ackMiss probeMiss

/-- `cookie_overflow` reads only rows via `persistent_listener_slot` and updates
at most the owed ring, leaving row tables unchanged. -/
theorem tcp_cookie_overflow_rows {host next : Host} {other : C}
    (same : RowsAgree rowOps host.rows other)
    {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now : U64} {mtu : U32} {answer : Option Arrived}
    (run : cookie.Tcp.cookie_overflow tcp host network decoded seg now mtu = ok (answer, next)) :
    cookie.Tcp.cookie_overflow tcp { host with rows := other } network decoded seg now mtu =
      ok (answer, { next with rows := other }) ∧ RowsAgree rowOps next.rows other := by
  cases (TcpEffect.Cookie.cookie_overflow_effect tcp host network decoded seg now mtu
      (answer, next)).mp run with
  | noKey noCodec =>
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr (.noKey noCodec), same⟩
  | unbound keyed slot =>
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr
      (.unbound keyed (tcp_persistent_listener_slot_rows same slot)), same⟩
  | held keyed slot endsOf notSyn cookie =>
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr
      (.held keyed (tcp_persistent_listener_slot_rows same slot) endsOf notSyn
        (tcp_cookie_of_rows _ _ _ cookie)), same⟩
  | stray keyed slot endsOf notSyn cookie =>
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr
      (.stray keyed (tcp_persistent_listener_slot_rows same slot) endsOf notSyn
        (tcp_cookie_of_rows _ _ _ cookie)), same⟩
  | mapped keyed slot endsOf syn mp =>
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr
      (.mapped keyed (tcp_persistent_listener_slot_rows same slot) endsOf syn mp), same⟩
  | noRoute keyed slot endsOf syn deviceMss small unmapped =>
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr
      (.noRoute keyed (tcp_persistent_listener_slot_rows same slot) endsOf syn deviceMss small
        unmapped), same⟩
  | noBucket keyed slot endsOf syn deviceMss room synAck unmapped =>
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr
      (.noBucket keyed (tcp_persistent_listener_slot_rows same slot) endsOf syn deviceMss room
        synAck unmapped), same⟩
  | queued keyed slot endsOf syn deviceMss room synAck queue unmapped =>
    obtain ⟨queueOther, sameNext⟩ := tcp_queue_owed_rows same queue
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr
      (.queued keyed (tcp_persistent_listener_slot_rows same slot) endsOf syn deviceMss room
        synAck queueOther unmapped), sameNext⟩
  | full keyed slot endsOf syn deviceMss room synAck queue unmapped =>
    obtain ⟨queueOther, sameNext⟩ := tcp_queue_owed_rows same queue
    exact ⟨(TcpEffect.Cookie.cookie_overflow_effect tcp { host with rows := other }
      network decoded seg now mtu _).mpr
      (.full keyed (tcp_persistent_listener_slot_rows same slot) endsOf syn deviceMss room
        synAck queueOther unmapped), sameNext⟩

/-- Confirming a SYN cookie on a listening slot preserves every non-row field
and returns row-agreeing tables. -/
theorem tcp_confirm_cookie_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32}
    (same : RowsAgree rowOps host.rows other)
    (run : cookie.Tcp.confirm_cookie tcp host at_ network decoded seg syns now mtu = ok next) :
    ∃ written, cookie.Tcp.confirm_cookie tcp { host with rows := other } at_ network decoded seg
      syns now mtu = ok { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  cases (TcpEffect.open_cookie_listener_effect tcp host at_ network decoded seg syns now mtu
      next).mp run with
  | noKey key =>
    exact ⟨other, (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu _).mpr (.noKey key), same⟩
  | flags key bits =>
    exact ⟨other, (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu _).mpr (.flags key bits), same⟩
  | noRow key bits slot =>
    exact ⟨other, (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu _).mpr
      (.noRow key bits ((same.row at_).symm.trans slot)), same⟩
  | notListen key bits slot state =>
    exact ⟨other, (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu _).mpr
      (.notListen key bits ((same.row at_).symm.trans slot) state), same⟩
  | noCookie key bits slot state readEnds cookie =>
    exact ⟨other, (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu _).mpr
      (.noCookie key bits ((same.row at_).symm.trans slot) state readEnds
        (tcp_cookie_of_rows _ _ _ cookie)), same⟩
  | noRoute key bits slot state readEnds cookie route =>
    exact ⟨other, (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu _).mpr
      (.noRoute key bits ((same.row at_).symm.trans slot) state readEnds
        (tcp_cookie_of_rows _ _ _ cookie) route), same⟩
  | synIgnored key bits slot state readEnds cookie route ignored =>
    exact ⟨other, (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu _).mpr
      (.synIgnored key bits ((same.row at_).symm.trans slot) state readEnds
        (tcp_cookie_of_rows _ _ _ cookie) route ignored), same⟩
  | vacant key bits slot state readEnds cookie route admitted slotMut =>
    obtain ⟨value, putLeft, putRight, leftBorrow, rightBorrow, agreeBack⟩ := same.borrow law at_
    obtain ⟨hVal, hBack⟩ := Prod.mk.inj (Library.ok_inj (slotMut.symm.trans leftBorrow))
    subst hVal
    subst hBack
    refine ⟨putRight none, ?_, agreeBack⟩
    exact (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu { host with rows := putRight none }).mpr
      (.vacant key bits ((same.row at_).symm.trans slot) state readEnds
        (tcp_cookie_of_rows _ _ _ cookie) route admitted rightBorrow)
  | @seated codec row listener accepted seatedRow ends peerMss peerIsn back free sent key bits slot state
      readEnds cookie route admitted slotMut acceptSyn room seatIss synAckEnd =>
    obtain ⟨value, putLeft, putRight, leftBorrow, rightBorrow, agreeBack⟩ := same.borrow law at_
    obtain ⟨hVal, hBack⟩ := Prod.mk.inj (Library.ok_inj (slotMut.symm.trans leftBorrow))
    subst hVal
    subst hBack
    refine ⟨putRight (some (TcpEffect.cookieSynAckSent seatedRow sent now)), ?_,
      agreeBack (TcpEffect.cookieSynAckSent seatedRow sent now)⟩
    exact (TcpEffect.open_cookie_listener_effect tcp { host with rows := other }
      at_ network decoded seg syns now mtu
      { host with rows := putRight (some (TcpEffect.cookieSynAckSent seatedRow sent now)) }).mpr
      (.seated key bits ((same.row at_).symm.trans slot) state readEnds
        (tcp_cookie_of_rows _ _ _ cookie) route admitted rightBorrow acceptSyn room seatIss
        synAckEnd)

#print axioms tcp_step_clock_rows
#print axioms tcp_find_for_rows
#print axioms tcp_find_for_listener_rows
#print axioms tcp_find_for_with_rows
#print axioms tcp_tick_row_for_take_rows
#print axioms tcp_row_would_owe_reset_rows
#print axioms tcp_syn_would_owe_reset_rows
#print axioms tcp_time_wait_handoff_rows
#print axioms tcp_queue_owed_rows
#print axioms tcp_owe_with_ts_rows
#print axioms tcp_persistent_listener_slot_rows
#print axioms tcp_cookie_of_rows
#print axioms tcp_cookie_overflow_rows
#print axioms tcp_confirm_cookie_rows

end TcpLayerSameRows
