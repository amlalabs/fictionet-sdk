import FictionetLayerTcp
import RfcRefines
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Effect.Tcp.TcpReportOf
import TcpLayer.Effect.Tcp.PullReportAt
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportLoop

/-! # `Tcp::pull_report` and `Takes::pull` (Phase 3)

`*_spec` lemmas for the walk that hands the rows' pending reports up
(MUST-12 close cause, MUST-32 urgent, MUST-47 ICMP and R1):

* `pull_report_loop_spec`: from slot `at`, the walk answers the first row
  with a report (`firstReport`), taking it from that row (`take_report_spec`);
  a row marked pending that holds no report is unmarked on the way
  (`skim`); with no report left it answers `Nothing` and clears the host's
  `reports_owed`.
* `pull_report_spec`: the same from slot 0, on the host.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopClosePull

open TcpLayerArrive (ok_inj bind_ok_inv add_ok)
open TcpLayerTopCloseSpec

section loop
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A row the walk passes over: one marked pending that holds no report is
unmarked; any other is kept. -/
def skim : Option (conn.Conn Bf Rn) → Option (conn.Conn Bf Rn)
  | some r =>
    if r.reports.pending = true ∧ firstReport r.reports = none then
      some { r with reports := { r.reports with pending := false } }
    else some r
  | none => none

/-- The slot holds no report to hand up. -/
def NoReport (o : Option (conn.Conn Bf Rn)) : Prop :=
  ∀ r, o = some r → r.reports.pending = true → firstReport r.reports = none

/-- The rows `t'` read as `t` skimmed on the slots `[lo, hi)` and unchanged
elsewhere. -/
def Skimmed (t t' : Rw) (lo hi : Nat) : Prop :=
  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t ∧
  ∀ j : Usize,
    (lo ≤ j.val → j.val < hi → ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok o ∧
      NoReport o ∧ mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j = ok (skim o)) ∧
    (¬ (lo ≤ j.val ∧ j.val < hi) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j)

theorem skimmed_refl (t : Rw) (lo : Nat) : Skimmed mem t t lo lo :=
  ⟨rfl, fun _ => ⟨fun h1 h2 => by omega, fun _ => rfl⟩⟩

/-- The outcome of the walk from slot `at` over `count` slots of `t`. -/
def LoopOut (t : Rw) (b : Bool) (count at_ : Usize)
    (p : fictionet_core.layer.Pulled (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError))
    (t' : Rw) (b' : Bool) : Prop :=
  (p = .Nothing ∧ b' = false ∧ Skimmed mem t t' at_.val count.val) ∨
  (∃ (i : Usize) (r : conn.Conn Bf Rn) (rep : conn.Report) (rs : conn.Reports) (tr : Rw),
    at_.val ≤ i.val ∧ i.val < count.val ∧
    Skimmed mem t tr at_.val i.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some r) ∧
    r.reports.pending = true ∧ firstReport r.reports = some rep ∧
    conn.Conn.take_report mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok (some rep, { r with reports := rs }) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tr ∧
    (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
      if j = i then ok (some { r with reports := rs })
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tr j) ∧
    b' = b ∧
    ∃ tr', tcp_report_of rep = ok tr' ∧
      p = .Up (.Report { «name» := { row := i, generation := r.generation }, report := tr' }))

/-- One slot `at` passed over (its row read as `o`, with no report, written
back skimmed) before the rest of the walk from `at + 1` skimmed `[at + 1, hi)`:
the whole walk skimmed `[at, hi)`. -/
theorem skimmed_cons (t t1 t' : Rw) (at_ : Usize) (hi : Nat) (o : Option (conn.Conn Bf Rn))
    (hlt : at_.val < hi)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t at_ = ok o) (hno : NoReport o)
    (hc1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t1 =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t)
    (hrow1 : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j =
      if j = at_ then ok (skim o) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j)
    (hs : Skimmed mem t1 t' (at_.val + 1) hi) :
    Skimmed mem t t' at_.val hi := by
  refine ⟨hs.1.trans hc1, fun j => ⟨fun h1 h2 => ?_, fun hout => ?_⟩⟩
  · by_cases hj : j = at_
    · subst hj
      refine ⟨o, hrow, hno, ?_⟩
      rw [(hs.2 j).2 (by omega), hrow1 j]
      simp
    · have hjv : j.val ≠ at_.val := fun h => hj (UScalar.eq_of_val_eq h)
      obtain ⟨o', ho', hno', h'⟩ := (hs.2 j).1 (by omega) h2
      rw [hrow1 j] at ho'
      simp only [hj, ↓reduceIte] at ho'
      exact ⟨o', ho', hno', h'⟩
  · have hj : j ≠ at_ := fun h => by subst h; exact hout ⟨le_refl _, hlt⟩
    rw [(hs.2 j).2 (by omega), hrow1 j]
    simp [hj]

/-- The outcome of the walk from `at + 1`, after slot `at` was passed over,
is the outcome from `at`. -/
theorem loopOut_cons (t t1 t' : Rw) (b b' : Bool) (count at_ at1 : Usize)
    (p : fictionet_core.layer.Pulled (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError))
    (o : Option (conn.Conn Bf Rn)) (hlt : at_.val < count.val) (hat1 : at1.val = at_.val + 1)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t at_ = ok o) (hno : NoReport o)
    (hc1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t1 =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t)
    (hrow1 : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j =
      if j = at_ then ok (skim o) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j)
    (h : LoopOut mem t1 b count at1 p t' b') :
    LoopOut mem t b count at_ p t' b' := by
  rcases h with ⟨hp, hb, hs⟩ | ⟨i, r, rep, rs, tr, hi1, hi2, hs, hr, hpend, hfirst, htake, hct, hrows, hb, hp⟩
  · rw [hat1] at hs
    exact Or.inl ⟨hp, hb, skimmed_cons mem t t1 t' at_ count.val o hlt hrow hno hc1 hrow1 hs⟩
  · rw [hat1] at hs hi1
    have hne : i ≠ at_ := fun h => by subst h; omega
    have hr' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some r) := by
      rw [hrow1 i] at hr; simpa [hne] using hr
    exact Or.inr ⟨i, r, rep, rs, tr, by omega, hi2,
      skimmed_cons mem t t1 tr at_ i.val o (by omega) hrow hno hc1 hrow1 hs,
      hr', hpend, hfirst, htake, hct, hrows, hb, hp⟩

theorem tcp_report_of_ok (rep : conn.Report) : ∃ tr', tcp_report_of rep = ok tr' := by
  cases rep <;> simp [TcpEffect.tcp_report_of_eq]

/-- `Tcp::pull_report`'s walk, from slot `at` (at most `count`, the rows'
count): it ends, and its outcome is `LoopOut`. -/
theorem pull_report_loop_spec
    (hR : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (fuel : Nat) (t : Rw) (b : Bool) (count at_ : Usize)
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok count)
    (hle : at_.val ≤ count.val) (hfuel : count.val - at_.val ≤ fuel) :
    ∃ p t' b', Tcp.pull_report_loop mem t b count at_ = ok (p, t', b') ∧
      LoopOut mem t b count at_ p t' b' := by
  induction fuel generalizing t at_ with
  | zero =>
    have hge : ¬ (at_ < count) := fun hlt => by
      have : at_.val < count.val := hlt; omega
    refine ⟨.Nothing, t, false, ?_, Or.inl ⟨rfl, rfl, ?_⟩⟩
    · rw [TcpEffect.Tcp.pull_report_loop_eq]; simp only [hge, ↓reduceIte]
    · have hat : at_.val = count.val := by omega
      rw [hat]; exact skimmed_refl mem t _
  | succ fuel ih =>
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      obtain ⟨at1, hat1, hat1v⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hat1v : at1.val = at_.val + 1 := by simpa using hat1v
      obtain ⟨o, back, hrow, hmut⟩ := hR.1 t at_
      have hle1 : at1.val ≤ count.val := by omega
      have hfuel1 : count.val - at1.val ≤ fuel := by omega
      cases o with
      | none =>
        have hb : back none = t := hR.2.2.2 t at_ back hmut
        obtain ⟨p, t', b', hrec, hout⟩ := ih t at1 hcount hle1 hfuel1
        refine ⟨p, t', b', ?_, ?_⟩
        · rw [TcpEffect.Tcp.pull_report_loop_eq]
          simp [hlt, hmut, hat1, hb, hrec]
        · exact loopOut_cons mem t t t' b b' count at_ at1 p none hlt hat1v hrow
            (fun _ h => by cases h) rfl
            (fun j => by by_cases hj : j = at_ <;> simp [hj, skim, hrow]) hout
      | some row =>
        by_cases hp : row.reports.pending = true
        · obtain ⟨o1, rs, htr, -, hpt⟩ := take_report_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row
          obtain ⟨hfirst, hnone, -⟩ := hpt hp
          have hset := hR.2.1 t at_ row back hmut { row with reports := rs }
          have hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
              (back (some { row with reports := rs })) = ok count := hset.1.trans hcount
          cases o1 with
          | none =>
            obtain ⟨-, hrs⟩ := hnone rfl
            obtain ⟨p, t', b', hrec, hout⟩ := ih _ at1 hcnt1 hle1 hfuel1
            refine ⟨p, t', b', ?_, ?_⟩
            · rw [TcpEffect.Tcp.pull_report_loop_eq]
              simp [hlt, hmut, hat1, hp, htr, hrec]
            · refine loopOut_cons mem t _ t' b b' count at_ at1 p (some row) hlt hat1v hrow ?_
                hset.1 ?_ hout
              · intro r h _
                cases h
                exact hfirst.symm
              · intro j
                rw [hset.2 j]
                by_cases hj : j = at_
                · subst hj
                  simp [skim, hp, ← hfirst, hrs]
                · simp [hj]
          | some rep =>
            obtain ⟨tr', htr'⟩ := tcp_report_of_ok rep
            refine ⟨_, _, _, ?_, Or.inr ⟨at_, row, rep, rs, t, le_refl _, hlt,
              skimmed_refl mem t _, hrow, hp, hfirst.symm, htr, hset.1, hset.2, rfl, tr', htr', rfl⟩⟩
            rw [TcpEffect.Tcp.pull_report_loop_eq]
            simp [hlt, hmut, hp, htr, htr']
        · have hpf : row.reports.pending = false := by simpa using hp
          have hset := hR.2.1 t at_ row back hmut row
          have hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some row)) =
              ok count := hset.1.trans hcount
          obtain ⟨p, t', b', hrec, hout⟩ := ih _ at1 hcnt1 hle1 hfuel1
          refine ⟨p, t', b', ?_, ?_⟩
          · rw [TcpEffect.Tcp.pull_report_loop_eq]
            simp [hlt, hmut, hat1, hpf, hrec]
          · refine loopOut_cons mem t _ t' b b' count at_ at1 p (some row) hlt hat1v hrow ?_
              hset.1 ?_ hout
            · intro r h hpr
              cases h
              rw [hpf] at hpr
              cases hpr
            · intro j
              rw [hset.2 j]
              by_cases hj : j = at_
              · subst hj
                simp [skim, hpf]
              · simp [hj]
    · refine ⟨.Nothing, t, false, ?_, Or.inl ⟨rfl, rfl, ?_⟩⟩
      · have hge : ¬ (at_ < count) := hlt
        rw [TcpEffect.Tcp.pull_report_loop_eq]; simp only [hge, ↓reduceIte]
      · have hat : at_.val = count.val := by omega
        rw [hat]; exact skimmed_refl mem t _

/-- `Tcp::pull_report`: the walk from slot 0 over the rows' count; only
`rows` and `reports_owed` change (`LoopOut`: `reports_owed` is cleared when
no row holds a report, kept when one is handed up). -/
theorem pull_report_spec
    (hR : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ p t b', Tcp.pull_report mem s = ok (p, { s with rows := t, reports_owed := b' }) ∧
      LoopOut mem s.rows s.reports_owed count 0#usize p t b' := by
  obtain ⟨p, t, b', hloop, hout⟩ := pull_report_loop_spec mem hR count.val s.rows s.reports_owed
    count 0#usize hcount (by simp) (by simp)
  refine ⟨p, t, b', ?_, hout⟩
  simp only [TcpEffect.Tcp.pull_report_eq]
  simp [hcount, hloop]

/-- The clock after a pull at `now` that finds no report owed: it moves on while a segment is put off. -/
def quietClock (s : Tcp M Bf Rn Rw Ow) (now : U64) : U64 :=
  if s.deferred_mask = 0#u8 then s.clock else TcpLayerStepClock.effNow s now

theorem quietClock_free {s : Tcp M Bf Rn Rw Ow} (free : s.deferred_mask = 0#u8) (now : U64) :
    quietClock s now = s.clock := ite_eq_left free

theorem quietClock_between (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    s.clock.val ≤ (quietClock s now).val ∧ (quietClock s now).val ≤ max s.clock.val (Machines.callTime now) := by
  unfold quietClock
  split
  · omega
  · rw [TcpLayerStepClock.effNow_val]; omega

/-- `Takes::pull` for TCP: with no report owed (`reports_owed` false) it
answers `Nothing` and changes the clock at most (`quietClock`); else the host clock steps to `now` read by
`seq::clock_at` (`TcpLayerStepClock.step_clock_ite`) and it is `Tcp::pull_report`. -/
theorem takes_pull_spec (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
        mem s now =
      if s.reports_owed then
        Tcp.pull_report mem (if s.clock.val < (TcpLayerStepClock.clockAt now).val then
          { s with clock := TcpLayerStepClock.clockAt now } else s)
      else ok (.Nothing, { s with clock := quietClock s now }) := by
  rw [TcpEffect.Tcp.takes_pull_eq]
  simp only [TcpEffect.Tcp.pull_report_at_eq, TcpLayerStepClock.step_clock_eq, bind_ok, uncurry_apply_pair]
  unfold quietClock
  by_cases free : s.deferred_mask = 0#u8
  · have still : (s.deferred_mask != 0#u8) = false := by rw [free]; rfl
    simp only [still, Bool.false_eq_true, ↓reduceIte, bind_ok, ite_eq_left free]
    rfl
  · have again : TcpLayerStepClock.stepped (TcpLayerStepClock.stepped s now) now = TcpLayerStepClock.stepped s now :=
      TcpLayerStepClock.stepped_of_le _ _ (by
        rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val]; exact Nat.le_max_left _ _)
    simp only [bne_iff_ne, ne_eq, free, not_false_eq_true, ↓reduceIte, bind_ok, again]
    rw [show (TcpLayerStepClock.stepped s now).reports_owed = s.reports_owed by rw [TcpLayerStepClock.stepped_eq],
      ← TcpLayerStepClock.stepped_eq]
    rfl

end loop

end TcpLayerTopClosePull
