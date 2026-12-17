import StackProofs.Top.Glue.PollTcpTakeGeneralLeafRows
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame

/-! # Row-agreement congruence for `Tcp::take_general_with_mtu` and `Tcp::take_general_looked` (Lane 13b)

Builds on `PollTcpTakeGeneralLeafRows` (Lane 13a) and `TcpLayerTakeGeneral` to
prove full native row-agreement congruence (`RowsAgree` under `RowsLawful rowOps`
alone, with zero row extensionality) for every stage of general TCP unicast
segment arrival:
- `HandOff`, `Owe`, `Arrive`, `AtRow`, `Found`, `LookedRun`, and `Run`;
- `Tcp.take_general_looked` across all three `Lookup` constructors (`.Found`,
  `.Missing`, `.Unlooked`) with zero clock premise;
- `Tcp.take_general_with_mtu` (and `Tcp.take_general` at MTU `0#u32`),
  preserving the exact returned `Arrived` answer, every non-row field of `Tcp`
  (including `owed` FIFO, `flows`, `too_big`, `reports_owed`, `advice_owed`,
  cookie timeout/MTU fields, tick/deferred fields, and `device_mtu`), and
  `RowsAgree rowOps next.rows written` for the returned table. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open Machines.Storage TcpLayerTakeGeneral

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-! ## Section 1: Congruence for `HandOff`, `Owe`, `Arrive`, and `AtRow` -/

/-- `TcpLayerTakeGeneral.HandOff` preserves every non-row field and `RowsAgree`
under `RowsLawful rowOps`. -/
theorem tcp_handoff_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {at_ : Usize} {handed : Option Usize} {prevMax : Option U64}
    (same : RowsAgree rowOps host.rows other)
    (run : HandOff tcp host at_ handed next prevMax) :
    ∃ written, HandOff tcp { host with rows := other } at_ handed
      { next with rows := written } prevMax ∧ RowsAgree rowOps next.rows written := by
  cases run with
  | none noHand =>
    exact ⟨other, .none noHand, same⟩
  | @vacant listener back hand slot =>
    obtain ⟨value, putLeft, putRight, leftBorrow, rightBorrow, agreeBack⟩ := same.borrow law at_
    obtain ⟨hVal, hPut⟩ := Library.ok_pair_inj (slot.symm.trans leftBorrow)
    cases hVal; subst hPut
    exact ⟨putRight none, .vacant hand rightBorrow, agreeBack⟩
  | @live listener twRow twRow1 back hand slot ended =>
    obtain ⟨value, putLeft, putRight, leftBorrow, rightBorrow, agreeBack⟩ := same.borrow law at_
    obtain ⟨hVal, hPut⟩ := Library.ok_pair_inj (slot.symm.trans leftBorrow)
    cases hVal; subst hPut
    exact ⟨putRight (some twRow1), .live hand rightBorrow ended, agreeBack twRow1⟩

/-- `TcpLayerTakeGeneral.Owe` commutes with replacing `rows` without touching
`rows` (zero storage laws needed). -/
theorem tcp_owe_rows {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {reply : arrive.Reply} {tos : U8} {hop : Option U8} {tsVal : U32}
    (same : RowsAgree rowOps host.rows other)
    (run : Owe tcp host network decoded sg reply tos hop tsVal next) :
    Owe tcp { host with rows := other } network decoded sg reply tos hop tsVal
      { next with rows := other } ∧ RowsAgree rowOps next.rows other := by
  cases run with
  | none noReply =>
    exact ⟨.none noReply, same⟩
  | reset replied readEnds owe =>
    obtain ⟨oweOther, agree⟩ := tcp_owe_with_ts_rows same owe
    exact ⟨.reset replied readEnds oweOther, agree⟩

/-- `TcpLayerTakeGeneral.Arrive` preserves every non-row field (including
`reports_owed`, `advice_owed`, `owed` FIFO, `flows`, `too_big`) and `RowsAgree`
under `RowsLawful rowOps`. -/
theorem tcp_arrive_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {at1 : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {ce : Bool} {eff : U64} {mtu : U32} {twOffers : Bool} {prevMax : Option U64}
    (same : RowsAgree rowOps host.rows other)
    (run : Arrive tcp host at1 network bytes decoded sg ce eff mtu twOffers prevMax next) :
    ∃ written, Arrive tcp { host with rows := other } at1 network bytes decoded sg ce eff mtu
      twOffers prevMax { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  cases run with
  | @vacant back slot =>
    obtain ⟨value, putLeft, putRight, leftBorrow, rightBorrow, agreeBack⟩ := same.borrow law at1
    obtain ⟨hVal, hPut⟩ := Library.ok_pair_inj (slot.symm.trans leftBorrow)
    cases hVal; subst hPut
    exact ⟨putRight none, .vacant rightBorrow, agreeBack⟩
  | @live row row1 row2 back reply tos hop tsVal owed slot arrived finish fields owe =>
    obtain ⟨value, putLeft, putRight, leftBorrow, rightBorrow, agreeBack⟩ := same.borrow law at1
    obtain ⟨hVal, hPut⟩ := Library.ok_pair_inj (slot.symm.trans leftBorrow)
    cases hVal; subst hPut
    have hPostAgree : RowsAgree rowOps (back (some row2)) (putRight (some row2)) := agreeBack row2
    cases hPend : row2.reports.pending with
    | false =>
      simp only [hPend, Bool.false_eq_true, ↓reduceIte] at owe
      obtain ⟨oweOther, hFinalAgree⟩ := tcp_owe_rows hPostAgree owe
      refine ⟨putRight (some row2), .live rightBorrow arrived finish fields ?_, hFinalAgree⟩
      simpa only [hPend, Bool.false_eq_true, ↓reduceIte] using oweOther
    | true =>
      simp only [hPend, ↓reduceIte] at owe
      obtain ⟨oweOther, hFinalAgree⟩ := tcp_owe_rows
        (host := { host with rows := back (some row2), reports_owed := true })
        (other := putRight (some row2)) hPostAgree owe
      refine ⟨putRight (some row2), .live rightBorrow arrived finish fields ?_, hFinalAgree⟩
      simpa only [hPend, ↓reduceIte] using oweOther

/-- `TcpLayerTakeGeneral.AtRow` preserves the exact `Arrived` answer, every
non-row field, and `RowsAgree` under `RowsLawful rowOps`. -/
theorem tcp_atRow_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {ce : Bool} {eff : U64} {mtu : U32} {answer : Arrived}
    (same : RowsAgree rowOps host.rows other)
    (run : AtRow tcp host at_ network bytes decoded sg ce eff mtu answer next) :
    ∃ written, AtRow tcp { host with rows := other } at_ network bytes decoded sg ce eff mtu
      answer { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  cases run with
  | refused handoff view full wouldReset =>
    refine ⟨other, .refused (tcp_time_wait_handoff_rows same handoff) view full ?_, same⟩
    rw [tcp_row_would_owe_reset_rows same]
    exact wouldReset
  | refusedSyn handoff view full noRowReset wouldReset =>
    refine ⟨other, .refusedSyn (tcp_time_wait_handoff_rows same handoff) view full ?_ ?_, same⟩
    · rw [tcp_row_would_owe_reset_rows same]; exact noRowReset
    · rw [tcp_syn_would_owe_reset_rows same]; exact wouldReset
  | @taken twOffers handed owed h1 h' prevMax handoff view room hand arrive =>
    obtain ⟨w1, handOther, same1⟩ := tcp_handoff_rows law same hand
    obtain ⟨w2, arriveOther, same2⟩ := tcp_arrive_rows law same1 arrive
    refine ⟨w2, .taken (tcp_time_wait_handoff_rows same handoff) view (fun full => ?_)
      handOther arriveOther, same2⟩
    obtain ⟨noRow, noSyn⟩ := room full
    exact ⟨by rw [tcp_row_would_owe_reset_rows same]; exact noRow,
      by rw [tcp_syn_would_owe_reset_rows same]; exact noSyn⟩

/-! ## Section 2: Congruence for `Found`, `LookedRun`, and `Run` -/

/-- `TcpLayerTakeGeneral.Found` preserves the exact `Arrived` answer, every
non-row field, and `RowsAgree` under `RowsLawful rowOps`, parameterized by any
matching initial lookup results `lookA`, `lookB`. -/
theorem tcp_found_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {syns : Syns} {ce : Bool} {eff : U64} {mtu : U32}
    {lookA lookB : Result (Option Usize)} {answer : Arrived}
    (same : RowsAgree rowOps host.rows other)
    (hLook : ∀ opt, lookA = ok opt → lookB = ok opt)
    (run : Found tcp host network bytes decoded sg syns ce eff mtu lookA answer next) :
    ∃ written, Found tcp { host with rows := other } network bytes decoded sg syns ce eff mtu
      lookB answer { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  cases run with
  | untaken find overflow view full =>
    obtain ⟨ovOther, agree1⟩ := tcp_cookie_overflow_rows same overflow
    exact ⟨other, .untaken (hLook none find) ovOther view full, agree1⟩
  | closed find overflow view room readEnds resetFor owe =>
    obtain ⟨ovOther, agree1⟩ := tcp_cookie_overflow_rows same overflow
    obtain ⟨oweOther, agree2⟩ := tcp_owe_with_ts_rows agree1 owe
    exact ⟨other, .closed (hLook none find) ovOther view room readEnds resetFor oweOther, agree2⟩
  | cookie find overflow =>
    obtain ⟨ovOther, agree1⟩ := tcp_cookie_overflow_rows same overflow
    exact ⟨other, .cookie (hLook none find) ovOther, agree1⟩
  | row find tick confirm atRow =>
    obtain ⟨w1, tickOther, same1⟩ := tcp_tick_row_for_take_rows law same tick
    obtain ⟨w2, confOther, same2⟩ := tcp_confirm_cookie_rows law same1 confirm
    obtain ⟨w3, atRowOther, same3⟩ := tcp_atRow_rows law same2 atRow
    exact ⟨w3, .row (hLook _ find) tickOther confOther atRowOther, same3⟩
  | gone find tick findAgain overflow view readRst full noRst =>
    obtain ⟨w1, tickOther, same1⟩ := tcp_tick_row_for_take_rows law same tick
    have findAgainOther := tcp_find_for_rows same1 findAgain
    obtain ⟨ovOther, same2⟩ := tcp_cookie_overflow_rows same1 overflow
    exact ⟨w1, .gone (hLook _ find) tickOther findAgainOther ovOther view readRst full noRst, same2⟩
  | goneClosed find tick findAgain overflow view readRst room readEnds resetFor owe =>
    obtain ⟨w1, tickOther, same1⟩ := tcp_tick_row_for_take_rows law same tick
    have findAgainOther := tcp_find_for_rows same1 findAgain
    obtain ⟨ovOther, same2⟩ := tcp_cookie_overflow_rows same1 overflow
    obtain ⟨oweOther, same3⟩ := tcp_owe_with_ts_rows same2 owe
    exact ⟨w1, .goneClosed (hLook _ find) tickOther findAgainOther ovOther view readRst room
      readEnds resetFor oweOther, same3⟩
  | goneCookie find tick findAgain overflow =>
    obtain ⟨w1, tickOther, same1⟩ := tcp_tick_row_for_take_rows law same tick
    have findAgainOther := tcp_find_for_rows same1 findAgain
    obtain ⟨ovOther, same2⟩ := tcp_cookie_overflow_rows same1 overflow
    exact ⟨w1, .goneCookie (hLook _ find) tickOther findAgainOther ovOther, same2⟩
  | moved find tick findAgain confirm atRow =>
    obtain ⟨w1, tickOther, same1⟩ := tcp_tick_row_for_take_rows law same tick
    have findAgainOther := tcp_find_for_rows same1 findAgain
    obtain ⟨w2, confOther, same2⟩ := tcp_confirm_cookie_rows law same1 confirm
    obtain ⟨w3, atRowOther, same3⟩ := tcp_atRow_rows law same2 atRow
    exact ⟨w3, .moved (hLook _ find) tickOther findAgainOther confOther atRowOther, same3⟩

/-- `TcpLayerTakeGeneral.LookedRun` preserves the exact `Arrived` answer, every
non-row field, and `RowsAgree` for every `Lookup` constructor (`.Found`,
`.Missing`, `.Unlooked`) under `RowsLawful rowOps`. -/
theorem tcp_lookedRun_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {eff : U64} {mtu : U32} {looked : Lookup} {answer : Arrived}
    (same : RowsAgree rowOps host.rows other)
    (run : LookedRun tcp host network bytes syns ce eff mtu looked answer next) :
    ∃ written, LookedRun tcp { host with rows := other } network bytes syns ce eff mtu looked
      answer { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  cases run with
  | dropped decode =>
    exact ⟨other, .dropped decode, same⟩
  | ignored decode seg ignore =>
    exact ⟨other, .ignored decode seg ignore, same⟩
  | @kept decoded _ _ _ decode seg keep found =>
    have hLook : ∀ opt,
        lookOf tcp host network decoded.fields.source_port decoded.fields.destination_port looked = ok opt →
        lookOf tcp { host with rows := other } network decoded.fields.source_port
          decoded.fields.destination_port looked = ok opt := by
      intro opt hopt
      cases looked with
      | Found _ => exact hopt
      | Missing => exact hopt
      | Unlooked => exact tcp_find_for_rows same hopt
    obtain ⟨written, foundOther, sameOut⟩ := tcp_found_rows law same hLook found
    exact ⟨written, .kept decode seg keep foundOther, sameOut⟩

/-- `TcpLayerTakeGeneral.Run` preserves the exact `Arrived` answer, every
non-row field, and `RowsAgree` under `RowsLawful rowOps`. -/
theorem tcp_take_general_run_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {answer : Arrived}
    (same : RowsAgree rowOps host.rows other)
    (run : Run tcp host network bytes syns ce now mtu answer next) :
    ∃ written, Run tcp { host with rows := other } network bytes syns ce now mtu answer
      { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  cases run with
  | dropped clock decode =>
    obtain ⟨clockOther, same1⟩ := tcp_step_clock_rows same clock
    exact ⟨other, .dropped clockOther decode, same1⟩
  | ignored clock decode seg ignore =>
    obtain ⟨clockOther, same1⟩ := tcp_step_clock_rows same clock
    exact ⟨other, .ignored clockOther decode seg ignore, same1⟩
  | kept clock decode seg keep found =>
    obtain ⟨clockOther, same1⟩ := tcp_step_clock_rows same clock
    obtain ⟨written, foundOther, sameOut⟩ :=
      tcp_found_rows law same1 (fun _ h => tcp_find_for_rows same1 h) found
    exact ⟨written, .kept clockOther decode seg keep foundOther, sameOut⟩

/-! ## Section 3: Evaluating `LookedRun` and top-level native congruence theorems -/

private theorem bind_eq_of_ok {α β : Type} {m : Result α} {f : α → Result β} {a : α}
    {res : Result β} (hm : m = ok a) (hf : f a = res) : Std.bind m f = res := by
  rw [hm, bind_ok, hf]

local macro "close_owe" curRow:ident reply:ident owe:ident : tactic => `(tactic| (
  cases pending : (conn.Conn.reports $curRow).pending <;>
    (try simp only [pending, Bool.false_eq_true, ↓reduceIte, bind_ok] at $owe ⊢) <;>
    cases $owe:term with
    | none noReply =>
      subst noReply
      try simp only [bind_ok, ↓reduceIte, TakeGeneralInternal.tcp_reports_owed_eta]
    | reset replied readEnds oweRun =>
      cases $reply:term with
      | None => exact absurd rfl replied
      | _ =>
        try dsimp only at oweRun
        try simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [readEnds, bind_ok]
        try rw [TakeGeneralInternal.tcp_reports_owed_eta]
        rw [oweRun, bind_ok]))

local macro "close_fields_tail" curRow:ident reply:ident fields:ident owe:ident : tactic => `(tactic| (
  rw [Std.bind_assoc]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (replyNone $reply))).trans ?_
  · cases $reply:term <;> rfl
  rw [bind_ok, Std.bind_assoc]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (stateQuiet $curRow))).trans ?_
  · unfold stateQuiet; cases (conn.Conn.incarnation $curRow).state <;> rfl
  rw [bind_ok]
  cases $fields:term with
  | quiet state =>
    rw [(resetFields_quiet_iff $curRow $reply).mpr state]
    simp only [↓reduceIte, uncurry_apply_pair, bind_ok]
    close_owe $curRow $reply $owe
  | live replied closed listen readTos readTsVal =>
    have loud : (replyNone $reply || stateQuiet $curRow) = false := by
      cases quiet : (replyNone $reply || stateQuiet $curRow)
      · rfl
      · rcases (resetFields_quiet_iff $curRow $reply).mp quiet with q | q | q
        · exact absurd q replied
        · exact absurd q closed
        · exact absurd q listen
    rw [loud]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [readTos, bind_ok, readTsVal, bind_ok]
    try simp only [uncurry_apply_pair, bind_ok]
    close_owe $curRow $reply $owe))

local macro "close_arrive" tcp:ident arrive:ident : tactic => `(tactic| (
  cases $arrive:term with
  | vacant slot =>
    rw [slot, bind_ok]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | @live row row1 row2 back reply tos hop tsVal owed slot arrived finish fields owe =>
    rw [slot, bind_ok]
    simp only [uncurry_apply_pair]
    rw [arrive_row_pick, arrived, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
    cases finish with
    | none isNone =>
      cases isNone <;>
        (try simp only [bind_ok]
         close_fields_tail row1 reply fields owe)
    | other pm isSome notSynRecv =>
      first
        | (have hn : (none : Option U64) = some pm := isSome; cases hn)
        | (rw [Option.some.inj isSome]
           refine Library.bind_bind_eq_of_ok (a := row1) (handoff_step_other $tcp row1 notSynRecv pm) ?_
           close_fields_tail row1 reply fields owe)
    | synRecv pm isSome synRecv refresh =>
      first
        | (have hn : (none : Option U64) = some pm := isSome; cases hn)
        | (rw [Option.some.inj isSome]
           refine Library.bind_bind_eq_of_ok (a := row2)
             ((handoff_step_synRecv $tcp row1 synRecv pm).trans refresh) ?_
           close_fields_tail row2 reply fields owe)))

local macro "close_at_row" tcp:ident host:ident atRow:ident : tactic => `(tactic| (
  cases $atRow:term with
  | @refused twOffers handed owed handoff view full wouldReset =>
    rw [handoff, bind_ok]; simp only [uncurry_apply_pair]
    cases handed <;> simp only [handoffSlot, bind_ok] at wouldReset ⊢ <;>
      (rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]; rw [wouldReset, bind_ok]; simp only [↓reduceIte])
  | @refusedSyn twOffers handed owed handoff view full noRowReset wouldReset =>
    rw [handoff, bind_ok]; simp only [uncurry_apply_pair]
    cases handed <;> simp only [handoffSlot, bind_ok] at noRowReset wouldReset ⊢ <;>
      (rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]; rw [noRowReset, bind_ok]
       simp only [Bool.false_eq_true, ↓reduceIte]; rw [wouldReset, bind_ok]; simp only [↓reduceIte])
  | @taken twOffers handed owed h1 h' prevMax handoff view room hand arrive =>
    rw [handoff, bind_ok]; simp only [uncurry_apply_pair]
    cases handed <;> simp only [handoffSlot, bind_ok] at room hand arrive ⊢
    · rw [view, bind_ok]
      by_cases full : Tcp.owed_len $host = Slice.len owed
      · obtain ⟨noRow, noSyn⟩ := room full
        simp only [eq_true full, ↓reduceIte]; rw [noRow, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [noSyn, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hand with
        | none _ => simp only [bind_ok, uncurry_apply_pair]; close_arrive $tcp arrive
        | vacant handH _ => cases handH
        | live handH _ _ => cases handH
      · simp only [eq_false full, ↓reduceIte]
        cases hand with
        | none _ => simp only [bind_ok, uncurry_apply_pair]; close_arrive $tcp arrive
        | vacant handH _ => cases handH
        | live handH _ _ => cases handH
    · rw [view, bind_ok]
      by_cases full : Tcp.owed_len $host = Slice.len owed
      · obtain ⟨noRow, noSyn⟩ := room full
        simp only [eq_true full, ↓reduceIte]; rw [noRow, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [noSyn, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hand with
        | none noHand => cases noHand
        | vacant _ slotH => rw [slotH, bind_ok]; simp only [uncurry_apply_pair, bind_ok]; close_arrive $tcp arrive
        | live _ slotH ended => rw [slotH, bind_ok]; simp only [uncurry_apply_pair, ended, bind_ok]; close_arrive $tcp arrive
      · simp only [eq_false full, ↓reduceIte]
        cases hand with
        | none noHand => cases noHand
        | vacant _ slotH => rw [slotH, bind_ok]; simp only [uncurry_apply_pair, bind_ok]; close_arrive $tcp arrive
        | live _ slotH ended => rw [slotH, bind_ok]; simp only [uncurry_apply_pair, ended, bind_ok]; close_arrive $tcp arrive))

private theorem of_lookedRun {s1 : Host} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {eff : U64} {mtu : U32} {looked : Lookup}
    {r : Arrived} {s' : Host}
    (run : LookedRun tcp s1 network bytes syns ce eff mtu looked r s') :
    Tcp.take_general_looked tcp s1 network bytes syns ce eff mtu looked = ok (r, s') := by
  unfold Tcp.take_general_looked
  cases run with
  | dropped decode =>
    simp only [decode, bind_ok]
  | ignored decode seg ignore =>
    simp only [decode, seg, ignore, bind_ok, ↓reduceIte]
  | @kept decoded sg r s' decode seg keep found =>
    simp only [decode, seg, keep, bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine bind_eq_of_ok (a := (sg.stamps, sg.stamps.isSome, stampEcr sg))
      (by cases hs : sg.stamps with
          | none => simp [stampEcr, hs]
          | some p => obtain ⟨v, e⟩ := p; simp [stampEcr, hs]) ?_
    simp only [uncurry_apply_pair]
    cases found with
    | untaken find overflow view full =>
      refine bind_eq_of_ok (a := none) (by cases looked <;> exact find) ?_
      rw [overflow, bind_ok]; simp only [uncurry_apply_pair]
      rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]
    | closed find overflow view room readEnds resetFor owe =>
      refine bind_eq_of_ok (a := none) (by cases looked <;> exact find) ?_
      rw [overflow, bind_ok]; simp only [uncurry_apply_pair]
      rw [view, bind_ok]; simp only [eq_false room, ↓reduceIte]
      rw [readEnds, bind_ok, resetFor, bind_ok, owe, bind_ok]
    | cookie find overflow =>
      refine bind_eq_of_ok (a := none) (by cases looked <;> exact find) ?_
      rw [overflow, bind_ok]; rfl
    | @row at_ s2 s3 r s' find tick confirm atRow =>
      refine bind_eq_of_ok (a := some at_) (by cases looked <;> exact find) ?_
      simp only []; rw [tick, bind_ok]; simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [confirm, bind_ok]
      close_at_row tcp s3 atRow
    | gone find tick findAgain overflow view readRst full noRst =>
      subst noRst
      refine bind_eq_of_ok (a := some _) (by cases looked <;> exact find) ?_
      simp only []; rw [tick, bind_ok]; simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [overflow, bind_ok]; simp only [uncurry_apply_pair]
      rw [view, bind_ok, readRst, bind_ok]
      simp only [full, decide_true, Bool.true_and, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    | @goneClosed at_ s2 s3 owed rst ends reply s4 find tick findAgain overflow view readRst room readEnds resetFor owe =>
      refine bind_eq_of_ok (a := some at_) (by cases looked <;> exact find) ?_
      simp only []; rw [tick, bind_ok]; simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [overflow, bind_ok]; simp only [uncurry_apply_pair]
      rw [view, bind_ok, readRst, bind_ok]
      have refuse : (decide (s3.owed_len = Slice.len owed) && decide (¬ rst = true)) = false := by
        revert room; cases rst <;> by_cases h : s3.owed_len = Slice.len owed <;> simp [h]
      simp only [refuse, Bool.false_eq_true, ↓reduceIte]
      rw [readEnds, bind_ok, resetFor, bind_ok, owe, bind_ok]
    | @goneCookie at_ s2 s3 answer find tick findAgain overflow =>
      refine bind_eq_of_ok (a := some at_) (by cases looked <;> exact find) ?_
      simp only []; rw [tick, bind_ok]; simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [overflow, bind_ok]; rfl
    | @moved at_ at2 s2 s3 r s' find tick findAgain confirm atRow =>
      refine bind_eq_of_ok (a := some at_) (by cases looked <;> exact find) ?_
      simp only []; rw [tick, bind_ok]; simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [confirm, bind_ok]
      close_at_row tcp s3 atRow

/-- Full row-agreement congruence for `Tcp.take_general_looked` across every
`Lookup` constructor (`.Found`, `.Missing`, `.Unlooked`), requiring only
`RowsLawful rowOps` and zero clock assumption. Preserves every non-row field
(including `flows`, `too_big`, `owed` FIFO, cookie state, and `device_mtu`). -/
theorem tcp_take_general_looked_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {eff : U64} {mtu : U32} {looked : Lookup} {answer : Arrived}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.take_general_looked tcp host network bytes syns ce eff mtu looked = ok (answer, next)) :
    ∃ written, Tcp.take_general_looked tcp { host with rows := other } network bytes syns ce eff
      mtu looked = ok (answer, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  obtain ⟨written, runOther, agreeOut⟩ :=
    tcp_lookedRun_rows law same (looked_to_run tcp run)
  exact ⟨written, of_lookedRun runOther, agreeOut⟩

/-- Primary Lane 13b deliverable: full row-agreement congruence for
`Tcp.take_general_with_mtu` requiring only `RowsLawful rowOps` (zero row
extensionality). Preserves the exact returned `Arrived` answer, every non-row
field of `Tcp`, and `RowsAgree rowOps next.rows written`. -/
theorem tcp_take_general_with_mtu_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {answer : Arrived}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.take_general_with_mtu tcp host network bytes syns ce now mtu = ok (answer, next)) :
    ∃ written, Tcp.take_general_with_mtu tcp { host with rows := other } network bytes syns ce now
      mtu = ok (answer, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  obtain ⟨written, runOther, agreeOut⟩ :=
    tcp_take_general_run_rows law same ((take_general_with_mtu_effect tcp ..).mp run)
  exact ⟨written, (take_general_with_mtu_effect tcp ..).mpr runOther, agreeOut⟩

/-- Symmetric `RowsAgree rowOps other host.rows` phrasing of
`tcp_take_general_with_mtu_rows`. -/
theorem tcp_take_general_with_mtu_rows_symm (law : RowsLawful rowOps)
    {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {answer : Arrived}
    (same : RowsAgree rowOps other host.rows)
    (run : Tcp.take_general_with_mtu tcp host network bytes syns ce now mtu = ok (answer, next)) :
    ∃ written, Tcp.take_general_with_mtu tcp { host with rows := other } network bytes syns ce now
      mtu = ok (answer, { next with rows := written }) ∧ RowsAgree rowOps next.rows written :=
  tcp_take_general_with_mtu_rows law same.symm run

/-- Convenience wrapper for callers carrying `TcpLayerTopInv.TcpStorageLaws tcp`. -/
theorem tcp_take_general_with_mtu_rows_of_laws (laws : TcpLayerTopInv.TcpStorageLaws tcp)
    {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {answer : Arrived}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.take_general_with_mtu tcp host network bytes syns ce now mtu = ok (answer, next)) :
    ∃ written, Tcp.take_general_with_mtu tcp { host with rows := other } network bytes syns ce now
      mtu = ok (answer, { next with rows := written }) ∧ RowsAgree rowOps next.rows written :=
  tcp_take_general_with_mtu_rows laws.rows same run

/-- Specialization of `tcp_take_general_with_mtu_rows` to `Tcp.take_general`
(MTU `0#u32`). -/
theorem tcp_take_general_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {answer : Arrived}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.take_general tcp host network bytes syns ce now = ok (answer, next)) :
    ∃ written, Tcp.take_general tcp { host with rows := other } network bytes syns ce now =
      ok (answer, { next with rows := written }) ∧ RowsAgree rowOps next.rows written :=
  tcp_take_general_with_mtu_rows law same run

#print axioms tcp_handoff_rows
#print axioms tcp_owe_rows
#print axioms tcp_arrive_rows
#print axioms tcp_atRow_rows
#print axioms tcp_found_rows
#print axioms tcp_lookedRun_rows
#print axioms tcp_take_general_run_rows
#print axioms tcp_take_general_looked_rows
#print axioms tcp_take_general_with_mtu_rows
#print axioms tcp_take_general_with_mtu_rows_symm
#print axioms tcp_take_general_with_mtu_rows_of_laws
#print axioms tcp_take_general_rows

end StackGlue.Poll
