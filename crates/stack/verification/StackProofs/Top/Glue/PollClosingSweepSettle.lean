import StackProofs.Top.Glue.PollTcpReportRows
import TcpLayer.Effect.Tcp.FlushRowReset
import FictionetLayerTcp.Groups.Tcp_settle

/-! Row-agreement congruence for `Tcp.flush_row_reset` and `Tcp.settle`, plus
step-trace predicates for TCP report pulls and active settles. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

section TcpRows

variable {M B G C O : Type} {tcpMem : memory.Memory M B G C O}

local notation "rowOps" => tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "PulledReport" =>
  layer.Pulled (fictionet_interface_streams.Notice
    fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError)

/-- Shortcut for TCP's `Takes` instance on `tcpMem`. -/
abbrev tcpTakesOf (tcpMem : memory.Memory M B G C O) :=
  Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    tcpMem

/-- `Tcp.queue_owed` ignores `self.rows` and preserves it verbatim. -/
private theorem queue_owed_rows {host next : Tcp M B G C O} {other : C}
    {owed : Owed} {queued : Bool}
    (run : Tcp.queue_owed tcpMem host owed = ok (queued, next)) :
    Tcp.queue_owed tcpMem { host with rows := other } owed = ok (queued, { next with rows := other }) ∧
    next.rows = host.rows ∧ next.reports_owed = host.reports_owed := by
  unfold Tcp.queue_owed at run ⊢
  obtain ⟨⟨places, back⟩, hasMut, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  rw [hasMut, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  by_cases hfull : host.owed_len >= Slice.len places
  · rw [ite_eq_left hfull] at run ⊢
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hfull] at run ⊢
    obtain ⟨at_, hat, run⟩ := Library.bind_ok_inv run
    obtain ⟨at1, hat1, run⟩ := Library.bind_ok_inv run
    obtain ⟨places1, hupd, run⟩ := Library.bind_ok_inv run
    obtain ⟨len1, hlen, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨by simp only [hat, hat1, hupd, hlen, Std.bind_ok], rfl, rfl⟩

/-- `Tcp.owe_with_ts` ignores `self.rows` and preserves it verbatim. -/
private theorem owe_with_ts_rows {host next : Tcp M B G C O} {other : C}
    {ends : conn.Ends} {reply : arrive.Reply} {tos : U8} {hop : Option U8}
    {tsP : Bool} {tsV tsE : U32}
    (run : Tcp.owe_with_ts tcpMem host ends reply tos hop tsP tsV tsE = ok next) :
    Tcp.owe_with_ts tcpMem { host with rows := other } ends reply tos hop tsP tsV tsE =
      ok { next with rows := other } ∧
    next.rows = host.rows ∧ next.reports_owed = host.reports_owed := by
  unfold Tcp.owe_with_ts at run ⊢
  cases reply with
  | None =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run ⊢
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl⟩
  | Advise =>
    simp only [Std.bind_ok, ↓reduceIte] at run ⊢
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl⟩
  | Reset seq =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run ⊢
    obtain ⟨⟨q, s1⟩, hq, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases Library.ok_inj run
    obtain ⟨hq', hr, ho⟩ := queue_owed_rows (other := other) hq
    exact ⟨by simp only [hq', Std.bind_ok, Std.uncurry_apply_pair], hr, ho⟩
  | ResetAck ack =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run ⊢
    obtain ⟨flags, hfl, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨q, s1⟩, hq, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases Library.ok_inj run
    obtain ⟨hq', hr, ho⟩ := queue_owed_rows (other := other) hq
    exact ⟨by simp only [hfl, Std.bind_ok, hq', Std.uncurry_apply_pair], hr, ho⟩

/-- `Tcp.flush_row_reset` preserves `RowsAgree` and `reports_owed`, returning
identical non-row fields while keeping each table's own writeback. -/
theorem tcp_flush_row_reset_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {host next : Tcp M B G C O} {other : C} {at_ : Usize}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.flush_row_reset tcpMem host at_ = ok next) :
    ∃ out,
      Tcp.flush_row_reset tcpMem { host with rows := other } at_ =
        ok { next with rows := out } ∧
      RowsAgree rowOps next.rows out ∧
      next.reports_owed = host.reports_owed := by
  obtain ⟨value, putLeft, putRight, borrowLeft, borrowRight, back⟩ := same.borrow law at_
  rw [TcpEffect.Tcp.flush_row_reset_eq] at run ⊢
  simp only [borrowLeft, Std.bind_ok, Std.uncurry_apply_pair] at run
  simp only [borrowRight, Std.bind_ok, Std.uncurry_apply_pair]
  cases value with
  | none =>
    cases Library.ok_inj run
    exact ⟨putRight none, rfl, back, rfl⟩
  | some row =>
    cases hr : row.reset with
    | None =>
      simp only [hr] at run ⊢
      cases Library.ok_inj run
      exact ⟨putRight (some row), rfl, back row, rfl⟩
    | Owed ends seq tos hop tsP tsV tsE =>
      simp only [hr] at run ⊢
      obtain ⟨⟨st, b⟩, hst, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
      rw [hst, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]
      rw [hb1, Std.bind_ok]
      let row' : conn.Conn B G :=
        { row with incarnation := { row.incarnation with state := st }, owes := b1, reset := .None }
      obtain ⟨howe, hrows, hrep⟩ := owe_with_ts_rows (other := putRight (some row')) run
      refine ⟨putRight (some row'), howe, ?_, hrep⟩
      rw [hrows]
      exact back row'

/-- `Tcp.settle` returns the same `settled` flag and non-row fields across
row-agreeing tables, preserves `RowsAgree` and `reports_owed`, and leaves
both tables unchanged when `settled = false`. -/
theorem tcp_settle_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {host next : Tcp M B G C O} {other : C} {at_ : Usize} {settled : Bool}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.settle tcpMem host at_ = ok (settled, next)) :
    ∃ out,
      Tcp.settle tcpMem { host with rows := other } at_ =
        ok (settled, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out ∧
      next.reports_owed = host.reports_owed ∧
      (settled = false → next = host ∧ out = other) := by
  unfold Tcp.settle at run ⊢
  obtain ⟨o, hread, run⟩ := Library.bind_ok_inv run
  have hread' : (rowOps).row other at_ = ok o := (same.row at_).symm.trans hread
  rw [hread', Std.bind_ok]
  cases o with
  | none =>
    dsimp only at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | some row =>
    dsimp only at run ⊢
    obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
    rw [hb, Std.bind_ok]
    by_cases hskip : (decide (¬b = true) || row.reports.pending) = true
    · rw [ite_eq_left hskip] at run ⊢
      cases Library.ok_inj run
      exact ⟨other, rfl, same, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right hskip] at run ⊢
      obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
      rw [hb1, Std.bind_ok]
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at run ⊢
        obtain ⟨⟨p, b2⟩, hp, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨p1, hp1, run⟩ := Library.bind_ok_inv run
        rw [hp, Std.bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [hp1, Std.bind_ok]
        obtain ⟨v, putL, putR, borL, borR, back⟩ := same.borrow law at_
        simp only [borL, Std.bind_ok, Std.uncurry_apply_pair] at run
        simp only [borR, Std.bind_ok, Std.uncurry_apply_pair]
        cases v with
        | none =>
          dsimp only at run ⊢
          cases Library.ok_inj run
          exact ⟨putR none, rfl, back, rfl, fun hc => by cases hc⟩
        | some row1 =>
          dsimp only at run ⊢
          obtain ⟨row2, hres, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run
          exact ⟨putR (some row2), by simp only [hres, Std.bind_ok], back row2, rfl, fun hc => by cases hc⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at run ⊢
        obtain ⟨s, hs, run⟩ := Library.bind_ok_inv run
        rw [hs, Std.bind_ok]
        by_cases hfull : host.owed_len >= Slice.len s
        · rw [ite_eq_left hfull] at run ⊢
          cases Library.ok_inj run
          exact ⟨other, rfl, same, rfl, fun _ => ⟨rfl, rfl⟩⟩
        · rw [ite_eq_right hfull] at run ⊢
          obtain ⟨s1, hfl, run⟩ := Library.bind_ok_inv run
          obtain ⟨midRows, hfl', midSame, midRep⟩ := tcp_flush_row_reset_rows law same hfl
          rw [hfl', Std.bind_ok]
          obtain ⟨⟨p, b2⟩, hp, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          obtain ⟨p1, hp1, run⟩ := Library.bind_ok_inv run
          rw [hp, Std.bind_ok]
          simp only [Std.uncurry_apply_pair]
          rw [hp1, Std.bind_ok]
          obtain ⟨v, putL, putR, borL, borR, back⟩ := midSame.borrow law at_
          simp only [borL, Std.bind_ok, Std.uncurry_apply_pair] at run
          simp only [borR, Std.bind_ok, Std.uncurry_apply_pair]
          cases v with
          | none =>
            dsimp only at run ⊢
            cases Library.ok_inj run
            exact ⟨putR none, rfl, back, midRep, fun hc => by cases hc⟩
          | some row1 =>
            dsimp only at run ⊢
            obtain ⟨row2, hres, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            exact ⟨putR (some row2), by simp only [hres, Std.bind_ok], back row2, midRep, fun hc => by cases hc⟩

/-- Finite sequence of `(tcpTakesOf tcpMem).pull` steps on a TCP host state. -/
inductive TcpPullSteps (tcpMem : memory.Memory M B G C O) (now : U64) :
    Tcp M B G C O → List PulledReport → Tcp M B G C O → Prop where
  | nil (s : Tcp M B G C O) : TcpPullSteps tcpMem now s [] s
  | cons {s mid out : Tcp M B G C O} {report : PulledReport} {rest : List PulledReport}
      (step : (tcpTakesOf tcpMem).pull s now = ok (report, mid))
      (tail : TcpPullSteps tcpMem now mid rest out) :
      TcpPullSteps tcpMem now s (report :: rest) out

/-- Finite sequence of active (`settled = true`) `Tcp.settle` steps on a TCP host state. -/
inductive TcpSettleSteps (tcpMem : memory.Memory M B G C O) :
    Tcp M B G C O → List Usize → Tcp M B G C O → Prop where
  | nil (s : Tcp M B G C O) : TcpSettleSteps tcpMem s [] s
  | cons {s mid out : Tcp M B G C O} {at_ : Usize} {rest : List Usize}
      (step : Tcp.settle tcpMem s at_ = ok (true, mid))
      (tail : TcpSettleSteps tcpMem mid rest out) :
      TcpSettleSteps tcpMem s (at_ :: rest) out

#print axioms tcp_flush_row_reset_rows
#print axioms tcp_settle_rows

end TcpRows

end StackGlue.Poll
