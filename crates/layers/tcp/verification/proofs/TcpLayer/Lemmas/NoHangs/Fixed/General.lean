import TcpLayer.Effect.RowKept.Lib.SettleTakenSyn
import TcpLayer.Lemmas.Data.User.Helpers.RowInPlace
import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Lemmas.NoHangs.Fixed.Store
import TcpLayer.Effect.Conn.ResetTos
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.RowKept.Lib.ArriveRowWith
import TcpLayer.Effect.RowKept.Conn.EndTimeWait
import TcpLayer.Effect.RowKept.User.AcceptSynWithMtu
import TcpLayer.Effect.RowKept.User.SeatIss
import TcpLayer.Effect.Arrive.HandshakeWaiter

/-! # The general arrival path keeps the arena counts

`take_general` (and `take_general_looked`, with the caller's row lookup):
the row it ticks, the listener a cookie seats, the TIME-WAIT row it hands off
and the row the segment arrives on are written back where `row_mut` read
them; a reset it owes, or a cookie SYN,ACK it queues, goes through
`queue_owed`. Each keeps `HostKept`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpRowKept
open TcpLayerTopHandshakeSynRecvArmRstItem (tos_mask_mod4 tx_tos_rst_spec)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {s₁ : Tcp M Bf Rn Rw Ow}

theorem tick_row_for_take_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {b : Bool}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, s')) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b s').mp h with
  | vacant slot => exact hq.of_frame (.none laws slot)
  | live slot run =>
    exact hq.of_frame (.some laws slot (TcpRowKept.«TcpLayerTickRowForTake.TickRun» run))

/-- `cookie_overflow` writes the owed arena alone, through `queue_owed`. -/
theorem cookie_overflow_kept (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {d : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {now : U64} {mtu : U32} {r : Option Arrived × Tcp M Bf Rn Rw Ow}
    (h : cookie.Tcp.cookie_overflow mem s n d sg now mtu = ok r) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ r.2 := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s n d sg now mtu r).mp h with
  | queued _ _ _ _ _ _ _ queue =>
    exact queue_owed_kept laws queue (fun _ => by simp [TcpEffect.Cookie.cookieOwed, NO_RESET, PlainSend]) hq
  | full _ _ _ _ _ _ _ queue =>
    exact queue_owed_kept laws queue (fun _ => by simp [TcpEffect.Cookie.cookieOwed, NO_RESET, PlainSend]) hq
  | _ => exact hq

/-- `open_cookie_listener` writes the listening row back where it read it. -/
theorem open_cookie_listener_kept (laws : TcpStorageLaws mem) (takes : scope.takes) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {n : fictionet_proto_tcp.segment.Network}
    {d : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {now : U64}
    {mtu : U32} (h : cookie.Tcp.confirm_cookie mem s at_ n d sg syns now mtu = ok s')
    (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  cases (TcpEffect.open_cookie_listener_effect mem s at_ n d sg syns now mtu s').mp h with
  | vacant =>
    exact hq.of_frame (.none laws (by with_reducible assumption))
  | @seated _ _ _ _ seated _ _ _ _ _ sent key _ read listens _ _ _ _ slot accept _ seats end_ =>
    obtain rfl := Option.some.inj (Library.ok_inj ((TcpLayerTopDataUserHelpers.selected_row laws slot).1.symm.trans read))
    have grows : seated.incarnation.send.max.val ≤ sent.val := by
      have unsent : seated.incarnation.send.max = seated.incarnation.send.iss := by
        cases (TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp seats <;> rfl
      have sum := UScalar.add_equiv seated.incarnation.send.iss 1#u64
      rw [end_] at sum
      rw [unsent, sum.2.1]; exact Nat.le_add_right ..
    refine hq.of_frame (.some laws slot
      (.of_cookie (((seat_iss_gives seats (TcpEffect.accept_syn_with_mtu_same_waiter accept).2.2.2.2 fun _ sum =>
      ⟨_, _, trivial, sum, .inl rfl⟩).trans
      ((«fictionet_layer_tcp.user.Conn.accept_syn_with_mtu» accept listens takes).written rfl rfl rfl)).written rfl rfl rfl
        (sent := fun due => nomatch (TcpEffect.seat_iss_seated seats).symm.trans due) (lasts := fun _ => .same (sent := grows)))
          ?_ fun passive => ?_))
    · show s₁.cookies ≠ none
      rw [← hq.choice.cookies, key]
      nofun
    · obtain ⟨-, -, -, opened, due⟩ := TcpEffect.accept_syn_with_mtu_same_waiter accept
      exact (TcpEffect.seat_iss_waiter seats due).dial.opened.trans (opened.trans (passive listens))
  | _ => exact hq

/-- The row's arrival in a `take_general` run keeps the arena counts. -/
theorem at_row_kept (laws : TcpStorageLaws mem) (takes : scope.takes) {h h' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu : U32} {a : Arrived} (hq : HostKept mem scope s₁ h) (within : scope.start ≤ eff.val ∧ eff.val ≤ h.clock.val)
    (run : TcpLayerTakeGeneral.AtRow mem h at' n bytes decoded sg ce eff mtu a h') :
    HostKept mem scope s₁ h' := by
  cases run with
  | refused => exact hq
  | refusedSyn => exact hq
  | @taken _ _ _ h1 _ _ _ _ _ hand arrive =>
    have kept : HostKept mem scope s₁ h1 := by
      cases hand with
      | none => exact hq
      | vacant _ slot => exact hq.of_frame (.none laws slot)
      | live _ slot _ =>
        exact hq.of_frame (.some laws slot (by kept_auto))
    have clock : eff.val ≤ h1.clock.val := by cases hand <;> exact within.2
    cases arrive with
    | vacant slot => exact kept.of_frame (.none laws slot)
    | @live row _ row' back _ _ _ _ _ slot _ _ fields owe =>
      have row_ : RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst (Seat.clock h1.key h1.micros eff).taking row' row := by kept_auto
      have hp : HostKept mem scope s₁ (if row'.reports.pending
          then { h1 with rows := back (some row'), reports_owed := true }
          else { h1 with rows := back (some row') }) := by
        split <;> exact kept.of_frame (.some laws slot (row_.mono (callSeat_arrives kept.choice within.1 clock takes)))
      cases owe with
      | none => exact hp
      | reset _ _ owe =>
        refine owe_with_ts_kept laws owe (fun was => ?_) hp
        cases fields with
        | quiet _ => exact .default
        | live _ _ _ readTos _ =>
          obtain rfl := Library.ok_inj (readTos.symm.trans (tx_tos_rst_spec _ _ _ _ _))
          exact ⟨tos_mask_mod4 _, (row_.plain ((kept.plain was).slot laws slot)).lives⟩

/-- The segment on the host after its clock step: `Found` keeps the arena counts. -/
theorem found_kept (laws : TcpStorageLaws mem) (takes : scope.takes) {s1 s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {ce : Bool}
    {eff : U64} {mtu : U32} {look : Result (Option Usize)} {a : Arrived} (hq : HostKept mem scope s₁ s1)
    (within : scope.start ≤ eff.val ∧ eff.val ≤ s1.clock.val)
    (found : TcpLayerTakeGeneral.Found mem s1 n bytes decoded sg syns ce eff mtu look a s') :
    HostKept mem scope s₁ s' := by
  have later {at₁ at₂ : Usize} {gone : Bool} {t u : Tcp M Bf Rn Rw Ow} (tick : Tcp.tick_row_for_take mem s1 at₁ eff = ok (gone, t))
      (confirm : cookie.Tcp.confirm_cookie mem t at₂ n decoded sg syns eff mtu = ok u) :
      scope.start ≤ eff.val ∧ eff.val ≤ u.clock.val :=
    ⟨within.1, within.2.trans
      (open_cookie_listener_kept (scope := .any) laws trivial confirm (tick_row_for_take_kept laws tick (.refl _))).choice.clock⟩
  cases found with
  | untaken _ overflow => exact cookie_overflow_kept laws overflow hq
  | closed _ overflow _ _ _ _ owe =>
    exact owe_with_ts_kept laws owe (fun _ => .default) (cookie_overflow_kept laws overflow hq)
  | cookie _ overflow => exact cookie_overflow_kept laws overflow hq
  | row _ tick confirm atRow =>
    exact at_row_kept laws takes
      (open_cookie_listener_kept laws takes confirm (tick_row_for_take_kept laws tick hq)) (later tick confirm) atRow
  | gone _ tick _ overflow =>
    exact cookie_overflow_kept laws overflow (tick_row_for_take_kept laws tick hq)
  | goneClosed _ tick _ overflow _ _ _ _ _ owe =>
    exact owe_with_ts_kept laws owe (fun _ => .default)
      (cookie_overflow_kept laws overflow (tick_row_for_take_kept laws tick hq))
  | goneCookie _ tick _ overflow =>
    exact cookie_overflow_kept laws overflow (tick_row_for_take_kept laws tick hq)
  | moved _ tick _ confirm atRow =>
    exact at_row_kept laws takes
      (open_cookie_listener_kept laws takes confirm (tick_row_for_take_kept laws tick hq)) (later tick confirm) atRow

theorem take_general_with_mtu_kept (laws : TcpStorageLaws mem) (takes : scope.takes) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {a : Arrived}
    (h : Tcp.take_general_with_mtu mem s n bytes syns ce now mtu = ok (a, s'))
    (from_ : scope.start ≤ (TcpLayerStepClock.effNow s now).val) (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  cases TcpLayerTakeGeneral.to_run_with_mtu mem h with
  | dropped clock _ => exact step_clock_kept clock hq
  | ignored clock _ _ _ => exact step_clock_kept clock hq
  | kept clock _ _ _ found => exact found_kept laws takes (step_clock_kept clock hq) (step_clock_within clock from_) found

theorem take_general_kept (laws : TcpStorageLaws mem) (takes : scope.takes) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {a : Arrived}
    (h : Tcp.take_general mem s n bytes syns ce now = ok (a, s')) (from_ : scope.start ≤ (TcpLayerStepClock.effNow s now).val)
    (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' :=
  take_general_with_mtu_kept laws takes h from_ hq

/-- The general path given the caller's row lookup keeps the arena counts,
whatever the lookup named. -/
theorem take_general_looked_kept (laws : TcpStorageLaws mem) (takes : scope.takes) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {looked : Lookup} {a : Arrived}
    (h : Tcp.take_general_looked mem s n bytes syns ce now mtu looked = ok (a, s'))
    (hq : HostKept mem scope s₁ s) (within : scope.start ≤ now.val ∧ now.val ≤ s.clock.val) : HostKept mem scope s₁ s' := by
  cases TcpLayerTakeGeneral.looked_to_run mem h with
  | dropped _ => exact hq
  | ignored _ _ _ => exact hq
  | kept _ _ _ found => exact found_kept laws takes hq within found

end TcpLayerNoHangs
