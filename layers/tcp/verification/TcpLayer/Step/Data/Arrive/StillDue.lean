import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Take

/-! # The open-row take whose tick is a fixed point (`dataStillDue`'s body)

`TcpLayerTopDataArriveDueKeep.data_kept_arm` hands the arrival on the ticked
host to `dataStillDue` when the ticked open row is a fixed point of the tick
at the arrival clock (`TickRun row effective row`) and its persist timer is
still reached: data unsent at SND.NXT = SND.UNA, the zero-window probe left
for the flush after the arrival (RFC 9293 §3.8.6.1).

The quiet producers of the open-row take (`TcpLayerTopDataGeneralGoHost`:
`tick_row_for_take_quiet`, `take_general_write_open_row`,
`take_general_go_row`) read their not-due premise (`hquiet`, `hfar`) only in
the take's two ticks: `Tcp.tick_row_for_take` and `arrive_row_with`'s
`rowTick`. Both ticks change nothing on a row the tick fixes, so the same
host step holds with `TickRun c c.now c` in place of the not-due premise, on
every open data state:

* `quiet_fixed`: a not-due row at its clock is a fixed point of the tick, so
  the quiet callers get the `TickRun` premise from what they have.
* `rowTick_fixed`, `tick_row_for_take_fixed`: the two ticks on a fixed row.
* `take_general_write_open_row_fixed`, `take_general_go_row_fixed`:
  `take_general_write_open_row` and `take_general_go_row` with `TickRun c c.now c`
  in place of `hquiet` and `hfar`, for ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and
  CLOSE-WAIT.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines (callTime)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopTimersTickTake

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveStillDue

open TcpLayerArrive (ok_inj)
open TcpLayerTopDataArriveDueKeep (open_cases)

section row

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A row at `now` with no timer due (and not the TIME-WAIT at `FAR` case) is
a fixed point of the take's tick. -/
theorem quiet_fixed (row : conn.Conn B E) (now : U64) (hnow : row.now = now)
    (hquiet : ((row.timers.wake <= now) && (row.timers.wake < seq.FAR)) = false)
    (hfar : ((now = seq.FAR) && row.incarnation.tw_at_far) = false) :
    TickRun bR bM eR eM row now row := by
  have hng : ¬ (now > row.now) := by rw [hnow]; exact Nat.lt_irrefl _
  unfold TickRun
  dsimp only
  have hnc : ¬ ((row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hb : ((row.timers.wake <= now) && (row.timers.wake < seq.FAR)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, h2⟩
      rw [hb] at hquiet
      exact Bool.noConfusion hquiet
    · subst h1
      simp [h2] at hfar
  simp only [hng, ↓reduceIte]
  split
  · rename_i h; exact absurd h hnc
  · trivial

#print axioms quiet_fixed

/-- `arrive_row_with`'s tick on a row at `now` that the tick fixes returns the
row. -/
theorem rowTick_fixed (row : conn.Conn B E) (now : U64) (hnow : row.now = now)
    (hfix : TickRun bR bM eR eM row now row) :
    TcpLayerTopDataGeneralRowWith.rowTick bR bM eR eM row now = ok row := by
  have hng : ¬ (now > row.now) := by rw [hnow]; exact Nat.lt_irrefl _
  unfold TickRun at hfix
  dsimp only at hfix
  unfold TcpLayerTopDataGeneralRowWith.rowTick
  simp only [hng, ↓reduceIte]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := Or.inl ⟨h.1, h.2⟩
    simp only [hng, ↓reduceIte] at hfix
    split at hfix
    · exact hfix
    · rename_i hn; exact absurd hc hn
  · rfl

#print axioms rowTick_fixed

end row

theorem openWith_of_open {st : conn.State} (h : IsOpenDataState st) :
    TcpLayerTopDataGeneralRowWith.OpenWithState st := by
  unfold TcpLayerTopDataGeneralRowWith.OpenWithState
  rcases open_cases h with rfl | rfl | rfl | rfl <;> simp

variable {M Bf Rn Rw Ow : Type}

/-- `tick_row_for_take` on an open data row that the tick fixes at `now1`: the
row is written back as it was, and the host owes reports and negative advice
when the row does (`TcpLayerTopDataGeneralGoHost.tick_row_for_take_quiet`'s
conclusion). -/
theorem tick_row_for_take_fixed
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hopen : IsOpenDataState row.state)
    (hfix : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row) :
    ∃ rows2, Tcp.tick_row_for_take mem s at_ now1 =
        ok (false, { s with
          rows := rows2
          reports_owed := s.reports_owed || row.reports.pending
          advice_owed := s.advice_owed || row.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s.rows at_
  rw [hrow] at hrow_r; obtain rfl := ok_inj hrow_r
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows at_ row back hmut_r row
  refine ⟨back (some row), ?_, hcnt, fun j => by
    rw [hread j]; by_cases hj : j = at_ <;> simp [hj, hrow]⟩
  have hspec := tick_row_for_take_spec mem s at_ now1 row row back hmut_r hfix
  have hbl : backToListen row.state row.state = false := by
    rcases open_cases hopen with hs | hs | hs | hs <;> simp [backToListen, hs]
  have hcl : stateClosed row.state = false := by
    rcases open_cases hopen with hs | hs | hs | hs <;> simp [stateClosed, hs]
  rw [hspec, hbl, hcl]
  simp only [Bool.false_eq_true, ↓reduceIte, raiseFlags]
  rw [Bool.or_comm row.reports.pending, Bool.or_comm row.retrans.negative_advice_owed]

#print axioms tick_row_for_take_fixed

/-! ## The written-back open row

`take_general_write_open_row_fixed` reads the take state by state, one
declaration per open data state (`write_open_body`). -/

section write

variable {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (netR : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c' : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hopen : IsOpenDataState c.state)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hfix : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c c.now c)
    (hrw : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key decoded sg bytes netR
      decoded.fields.source_port decoded.fields.destination_port ce c.now = ok (.None, c'))

/-- What `take_general_write_open_row` concludes. -/
def OpenWritten (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (netR : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (now : U64) (at_ : Usize) (c c' : conn.Conn Bf Rn) : Prop :=
    ∃ rows', Tcp.take_general mem s netR bytes sy ce now =
        ok (.Row at_, { s with
          clock := c.now
          rows := rows'
          reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
          advice_owed := s.advice_owed || c.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ = ok (some c') ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j

include laws hdec hsg hign hfind hslot hopen hnow hfix hrw

set_option hygiene false in
/-- The proof of one state's case of `take_general_write_open_row_fixed`,
from `hest : c.state = <the state>`. -/
local macro "write_open_body" : tactic => `(tactic| (
    unfold OpenWritten
    have hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c) := by
      obtain ⟨-, -, -, h⟩ := hslot; exact h
    -- the host clock is stepped to the row's
    have hsc : Tcp.step_clock mem s now = ok (c.now, { s with clock := c.now }) := by
      have he : TcpLayerStepClock.effNow s now = c.now :=
        UScalar.eq_of_val_eq (by rw [TcpLayerStepClock.effNow_val, hnow])
      rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, he]
    have hfind1 : Tcp.find_for mem { s with clock := c.now } netR decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) :=
      TcpLayerTopDataTake.find_for_congr mem s { s with clock := c.now } netR _ _ rfl (fun _ => rfl)
        (some at_) hfind
    obtain ⟨rows2, htick, hcnt2, hread2⟩ :=
      tick_row_for_take_fixed mem laws { s with clock := c.now } at_ c c.now hrow hopen hfix
    have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows2 at_ = ok (some c) := by
      rw [hread2]; exact hrow
    have hslot2 : SlotSome mem { s with
        clock := c.now
        rows := rows2
        reports_owed := s.reports_owed || c.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed } at_ c := by
      obtain ⟨n, hn, hlt, -⟩ := hslot
      exact ⟨n, by show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows2 = ok n; rw [hcnt2]; exact hn,
        hlt, hrow2⟩
    have hwo := TcpLayerTopDataTick.row_would_owe_reset_open_data_spec mem _ at_ c sg hslot2 hopen
    obtain ⟨o3, back2, hrow_r, hmut_r⟩ := laws.rows.1 rows2 at_
    rw [hrow2] at hrow_r; obtain rfl := ok_inj hrow_r
    obtain ⟨hcnt3, hread3⟩ := laws.rows.2.1 rows2 at_ c back2 hmut_r c'
    have hcst0 : ∀ x, c.incarnation.state = x →
        ({ c with incarnation.state := x } : conn.Conn Bf Rn) = c := by
      intro x hx; rw [← hx]
    obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c' 0#u64 0#u64 arrive.RST
    refine ⟨back2 (some c'), ?_, hcnt3.trans hcnt2, by rw [hread3]; simp, fun j hj => by
      rw [hread3 j]; simp only [hj, ↓reduceIte]; exact hread2 j⟩
    have hbind_cont {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {b : β}
        (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → f a = ok b) : Std.bind m f = ok b := by
      obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
    have nativeState : c.incarnation.state = _ := hest
    have hcst := hcst0 _ nativeState
    have notSynSent : c.incarnation.state ≠ .SynSent := by
      rw [nativeState]; intro h; cases h
    -- the take's translation with the SYN-SENT unsent guard, then without it
    first
    | (
      have listenerGate : Tcp.listen_syn_would_owe_reset mem { s with
                clock := c.now
                rows := rows2
                reports_owed := s.reports_owed || c.reports.pending
                advice_owed := s.advice_owed || c.retrans.negative_advice_owed } at_ sg
          decoded.options.mss = ok false := by
        rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem _ at_ c sg _ hrow2 notSynSent]
        simp only [nativeState, Bool.and_false]
      unfold Tcp.take_general
      rw [hsc, bind_ok]
      simp only [uncurry_apply_pair, hdec, hsg, hign, bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine hbind_cont (P := fun x : Option (U32 × U32) × Bool × U32 => x.1 = sg.stamps) ?_ ?_
      · cases hst : sg.stamps with
        | none => exact ⟨_, rfl, rfl⟩
        | some p =>
          rcases p with ⟨v, e⟩
          exact ⟨_, rfl, rfl⟩
      rintro ⟨ost, ts_pres, ts_ecr⟩ host; dsimp only at host; subst host
      have hseg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
      simp only [uncurry_apply_pair, hfind1, bind_ok, htick, Bool.false_eq_true, ↓reduceIte,
        (owedLaw laws).as_ref, hseg_eta]
      split
      all_goals
        simp only [hwo, listenerGate, Bool.false_eq_true, ↓reduceIte, hmut_r,
          bind_ok, uncurry_apply_pair, nativeState, hcst, hrw]
        cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
          simp [htos, TcpLayerTopCloseSpec.reset_tsval_spec, hcs, hp, bind_ok, uncurry_apply_pair])
    | (
      have listenerGate : Tcp.listen_syn_would_owe_reset mem { s with
                clock := c.now
                rows := rows2
                reports_owed := s.reports_owed || c.reports.pending
                advice_owed := s.advice_owed || c.retrans.negative_advice_owed } at_ sg
          decoded.options.mss = ok false := by
        rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem _ at_ c sg _ hrow2]
        simp only [nativeState, Bool.and_false]
      unfold Tcp.take_general
      rw [hsc, bind_ok]
      simp only [uncurry_apply_pair, hdec, hsg, hign, bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine hbind_cont (P := fun x : Option (U32 × U32) × Bool × U32 => x.1 = sg.stamps) ?_ ?_
      · cases hst : sg.stamps with
        | none => exact ⟨_, rfl, rfl⟩
        | some p =>
          rcases p with ⟨v, e⟩
          exact ⟨_, rfl, rfl⟩
      rintro ⟨ost, ts_pres, ts_ecr⟩ host; dsimp only at host; subst host
      have hseg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
      simp only [uncurry_apply_pair, hfind1, bind_ok, htick, Bool.false_eq_true, ↓reduceIte,
        (owedLaw laws).as_ref, hseg_eta]
      split
      all_goals
        simp only [hwo, listenerGate, Bool.false_eq_true, ↓reduceIte, hmut_r,
          bind_ok, uncurry_apply_pair, nativeState, hcst, hrw]
        cases hcs : c'.incarnation.state <;> cases hp : c'.reports.pending <;>
          simp [htos, TcpLayerTopCloseSpec.reset_tsval_spec, hcs, hp, bind_ok, uncurry_apply_pair])
))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem write_open_est (hest : c.state = .Established) :
    OpenWritten mem s netR bytes sy ce now at_ c c' := by write_open_body

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem write_open_fw1 (hest : c.state = .FinWait1) :
    OpenWritten mem s netR bytes sy ce now at_ c c' := by write_open_body

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem write_open_fw2 (hest : c.state = .FinWait2) :
    OpenWritten mem s netR bytes sy ce now at_ c c' := by write_open_body

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem write_open_cw (hest : c.state = .CloseWait) :
    OpenWritten mem s netR bytes sy ce now at_ c c' := by write_open_body

/-- `TcpLayerTopDataGeneralGoHost.take_general_write_open_row` with the
row a fixed point of the take's tick (`TickRun c c.now c`) in place of its
not-due premise, on any open data row: the host's clock is the row's, `c'` is
written back to slot `at_`, every other slot is kept, and the host owes
reports when `c` or `c'` does and negative advice when `c` does. -/
theorem take_general_write_open_row_fixed :
    ∃ rows', Tcp.take_general mem s netR bytes sy ce now =
        ok (.Row at_, { s with
          clock := c.now
          rows := rows'
          reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
          advice_owed := s.advice_owed || c.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ = ok (some c') ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  rcases open_cases hopen with hs | hs | hs | hs
  · exact write_open_est mem laws s netR bytes sy ce now hdec hsg hign hfind hslot hopen hnow hfix hrw hs
  · exact write_open_fw1 mem laws s netR bytes sy ce now hdec hsg hign hfind hslot hopen hnow hfix hrw hs
  · exact write_open_fw2 mem laws s netR bytes sy ce now hdec hsg hign hfind hslot hopen hnow hfix hrw hs
  · exact write_open_cw mem laws s netR bytes sy ce now hdec hsg hign hfind hslot hopen hnow hfix hrw hs

#print axioms take_general_write_open_row_fixed

end write

/-- `TcpLayerTopDataGeneralGoHost.take_general_go_row` with the row a fixed
point of the take's tick (`TickRun c c.now c`) in place of its not-due
premise, on any open data row: where `arrive_open_with` takes its general
branch (`hroute`) and `arrive_open_general_with` answers no reply with the row
`c'`, the host's clock is the row's, `c'` is written back to slot `at_`,
every other slot is kept, and the host owes reports when `c` or `c'` does and
negative advice when `c` does. -/
theorem take_general_go_row_fixed
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (netR : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c' : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hopen : IsOpenDataState c.state)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hfix : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c c.now c)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c')) :
    ∃ rows', Tcp.take_general mem s netR bytes sy ce now =
        ok (.Row at_, { s with
          clock := c.now
          rows := rows'
          reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
          advice_owed := s.advice_owed || c.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ = ok (some c') ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨ends, hends, -, -⟩ := TcpLayerTopDataTake.ends_of_spec netR decoded.fields.source_port
    decoded.fields.destination_port
  have hrt := rowTick_fixed mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c c.now rfl hfix
  have hrw : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key decoded sg bytes netR
      decoded.fields.source_port decoded.fields.destination_port ce c.now =
        ok (arrive.Reply.None, c') := by
    rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ c c s.key decoded sg bytes
      netR _ _ ce c.now ends hrt (openWith_of_open hopen) hends,
      hroute ends, hrun]
  exact take_general_write_open_row_fixed mem laws s netR bytes sy ce now hdec hsg hign hfind hslot
    hopen hnow hfix hrw

#print axioms take_general_go_row_fixed

end TcpLayerTopDataArriveStillDue
