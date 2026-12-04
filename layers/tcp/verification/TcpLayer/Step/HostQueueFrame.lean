import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Host.Due.Clauses.Same
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Scoreboard

/-! # Per-slot clause frame for `HostQueueInv`

Four `HostQueueInv` fields say something about each occupied slot: the
deferred row is in the call log (`deferred_row_logged`), the host's report and
advice flags cover the row's (`reports_owed_sound`, `advice_owed_sound`), and
the row's pending flag matches its pending reports (the row part of
`pending_reports_match`). Each mixes row fields with host fields. This module
states each as one clause at a slot (`QClause`), splits what it reads into row
parts (`QPart`) and host parts (`QHost`, over the host view `QView`), and
proves the frame: a step that keeps a clause's row parts and keeps (or, for the
monotone ones, only grows) its host parts keeps the clause.

* `QView`: the host fields the clauses read (`deferred_at`, `reports_owed`,
  `advice_owed`) and the call log; `QView.ofTcp`.
* `QClause.holds`, `QClause.rowReads`, `QClause.hostReads`.
* `QClause.frame`: one clause kept when its reads are kept.
* `QClause.keep`: the frame with the step's changed row and host parts.
* `QClause.ofHostQueueInv`: the clauses of an occupied slot before the step.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Part)
open TcpLayerTopFrameHostDue (TPart)

namespace TcpLayerTopHostQueueFrame

/-- The host fields the per-slot clauses read, and the call log. -/
structure QView where
  deferredAt : U64
  reportsOwed : Bool
  adviceOwed : Bool
  log : List (CallsEv Msg)

/-- The view of a host state and its call log. -/
def QView.ofTcp {M Bf Rn Rw Ow : Type} (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : QView :=
  ⟨s.deferred_at, s.reports_owed, s.advice_owed, l⟩

/-- A row field a clause reads. -/
inductive QPart where
  | p (q : Part) | t (q : TPart) | generation | reports | advice
  deriving DecidableEq, Repr

/-- `row'` keeps part `q` of `row`. -/
def QPart.Same {Bf Rn : Type} : QPart → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  | .p q, r, r' => q.Same r r'
  | .t q, r, r' => q.Same r r'
  | .generation, r, r' => r'.generation = r.generation
  | .reports, r, r' => r'.reports = r.reports
  | .advice, r, r' => r'.retrans.negative_advice_owed = r.retrans.negative_advice_owed

/-- A host part a clause reads. -/
inductive QHost where
  | deferredAt | reportsOwed | adviceOwed | log
  deriving DecidableEq, Repr

/-- The step from `H` to `H'` keeps host part `h`: the deferral time is the
same, a raised flag stays raised, and the call log only grows. -/
def QHost.Kept (H H' : QView) : QHost → Prop
  | .deferredAt => H'.deferredAt = H.deferredAt
  | .reportsOwed => H.reportsOwed = true → H'.reportsOwed = true
  | .adviceOwed => H.adviceOwed = true → H'.adviceOwed = true
  | .log => ∀ e ∈ H.log, e ∈ H'.log

/-- The per-slot clauses of `HostQueueInv`. -/
inductive QClause where
  | deferredLogged | reportsSound | adviceSound | pendingMatch
  deriving DecidableEq, Repr

/-- Each clause at slot `i` holding `row`, word for word as in `HostQueueInv`. -/
def QClause.holds {Bf Rn : Type} (H : QView) (i : Usize) (row : conn.Conn Bf Rn) :
    QClause → Prop
  | .deferredLogged =>
    row.state ≠ .Closed → (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      CallsEv.deferred H.deferredAt.val (slotRecordId i row) ∈ H.log
  | .reportsSound => H.reportsOwed = false → row.reports.pending = false
  | .adviceSound => H.adviceOwed = false → row.retrans.negative_advice_owed = false
  | .pendingMatch => (row.reports.pending = true ↔ rowPendingReports row ≠ [])

/-- The row parts clause `c` reads. -/
def QClause.rowReads : QClause → List QPart
  | .deferredLogged => [.p .state, .t .coldDeferred, .generation]
  | .reportsSound => [.reports]
  | .adviceSound => [.advice]
  | .pendingMatch => [.reports]

/-- The host parts clause `c` reads. -/
def QClause.hostReads : QClause → List QHost
  | .deferredLogged => [.deferredAt, .log]
  | .reportsSound => [.reportsOwed]
  | .adviceSound => [.adviceOwed]
  | .pendingMatch => []

/-- One clause is kept by a step that keeps its row parts and its host parts. -/
theorem QClause.frame {Bf Rn : Type} {H H' : QView} {i : Usize} {row row' : conn.Conn Bf Rn}
    (c : QClause) (hr : ∀ q ∈ c.rowReads, q.Same row row')
    (hh : ∀ h ∈ c.hostReads, h.Kept H H') (h : c.holds H i row) : c.holds H' i row' := by
  cases c
  case deferredLogged =>
    have e1 : row'.state = row.state := hr (.p .state) (by decide)
    have e2 : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hr (.t .coldDeferred) (by decide)
    have e3 : row'.generation = row.generation := hr .generation (by decide)
    have k1 : H'.deferredAt = H.deferredAt := hh .deferredAt (by decide)
    have k2 : ∀ e ∈ H.log, e ∈ H'.log := hh .log (by decide)
    show row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      CallsEv.deferred H'.deferredAt.val (slotRecordId i row') ∈ H'.log
    have er : slotRecordId i row' = slotRecordId i row := by unfold slotRecordId; rw [e3]
    rw [e1, e2, k1, er]
    exact fun a b => k2 _ (h a b)
  case reportsSound =>
    have e1 : row'.reports = row.reports := hr .reports (by decide)
    have k1 : H.reportsOwed = true → H'.reportsOwed = true := hh .reportsOwed (by decide)
    show H'.reportsOwed = false → row'.reports.pending = false
    intro hf
    rw [e1]
    exact h (Bool.eq_false_iff.mpr fun ht => absurd (k1 ht) (by rw [hf]; exact Bool.false_ne_true))
  case adviceSound =>
    have e1 : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed :=
      hr .advice (by decide)
    have k1 : H.adviceOwed = true → H'.adviceOwed = true := hh .adviceOwed (by decide)
    show H'.adviceOwed = false → row'.retrans.negative_advice_owed = false
    intro hf
    rw [e1]
    exact h (Bool.eq_false_iff.mpr fun ht => absurd (k1 ht) (by rw [hf]; exact Bool.false_ne_true))
  case pendingMatch =>
    have e1 : row'.reports = row.reports := hr .reports (by decide)
    have ep : rowPendingReports row' = rowPendingReports row := by
      unfold rowPendingReports; rw [e1]
    show (row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    rw [ep, e1]
    exact h

/-- The frame with the step's changed row parts and host parts. -/
theorem QClause.keep {Bf Rn : Type} {H H' : QView} {i : Usize} {row row' : conn.Conn Bf Rn}
    {c : QClause} (h : c.holds H i row) (changed : List QPart)
    (hrow : ∀ q, q ∉ changed → q.Same row row') (changedH : List QHost)
    (hhost : ∀ k, k ∉ changedH → k.Kept H H')
    (hu : (c.rowReads.any (fun q => decide (q ∈ changed)) ||
      c.hostReads.any (fun k => decide (k ∈ changedH))) = false) :
    c.holds H' i row' := by
  simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at hu
  exact c.frame (fun q hq => hrow q (hu.1 q hq)) (fun k hk => hhost k (hu.2 k hk)) h

/-- The clauses of an occupied slot under `HostQueueInv`. -/
theorem QClause.ofHostQueueInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (h : HostQueueInv mem laws s l) (slot : SlotSome mem s i row) (c : QClause) :
    c.holds (QView.ofTcp s l) i row := by
  cases c
  case deferredLogged => exact h.deferred_row_logged i row slot
  case reportsSound => exact fun hf => h.reports_owed_sound hf i row slot
  case adviceSound => exact fun hf => h.advice_owed_sound hf i row slot
  case pendingMatch =>
    obtain ⟨_, _, _, hrow, _⟩ := h.pending_reports_match
    exact hrow i row slot

end TcpLayerTopHostQueueFrame

#print axioms TcpLayerTopHostQueueFrame.QClause.frame
#print axioms TcpLayerTopHostQueueFrame.QClause.keep
#print axioms TcpLayerTopHostQueueFrame.QClause.ofHostQueueInv
