import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- Keeping a list of groups composes over consecutive events. -/
theorem Obs.kept_trans_all {kept : List Obs} {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)}
    {inc : Inc Msg} {s1 s2 : List (Ev Msg)}
    (h1 : ∀ o ∈ kept, o.Kept nm l1 inc l2 s1)
    (h2 : ∀ o ∈ kept, o.Kept nm l2 (Inc.appendOwn inc s1) l3 s2) :
    ∀ o ∈ kept, o.Kept nm l1 inc l3 (s1 ++ s2) :=
  fun o ho => Obs.Kept.trans o (h1 o ho) (h2 o ho)

end TcpLayerTopFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The state moves on the peer's FIN (RFC 9293 section 3.10.7.4, eighth check): ESTABLISHED ->
CLOSE-WAIT, FIN-WAIT-1 -> CLOSING (our FIN not yet acknowledged), FIN-WAIT-1 -> TIME-WAIT (our FIN
acknowledged) and FIN-WAIT-2 -> TIME-WAIT. FIN-WAIT-1 -> FIN-WAIT-2 is `FinAckMove`. -/
def FinMove : conn.State → conn.State → Bool
  | .Established, .CloseWait | .FinWait1, .Closing | .FinWait1, .TimeWait
  | .FinWait2, .TimeWait => true
  | _, _ => false

theorem states_of_finMove {s s' : conn.State} (h : FinMove s s' = true) :
    (s = .Established ∧ s' = .CloseWait) ∨ (s = .FinWait1 ∧ s' = .Closing) ∨
      (s = .FinWait1 ∧ s' = .TimeWait) ∨ (s = .FinWait2 ∧ s' = .TimeWait) := by
  cases s <;> cases s' <;> simp_all [FinMove]

/-- Field `f` holds across the `FinMove` from `s` to `s'` when every other part it reads is kept:
a `stateBlind` field, and not `state_sync` (which reads CLOSING, TIME-WAIT and FIN-WAIT-2) unless
the move is ESTABLISHED -> CLOSE-WAIT. -/
def Fld.finMoveBlind (s s' : conn.State) (f : Fld) : Bool :=
  f.stateBlind && (decide (f ≠ .state_sync) || (StateNeutral s && StateNeutral s'))

/-- A `stateBlind` field other than `state_sync` holds after FIN-WAIT-1 -> CLOSING that keeps every
other part it reads. -/
theorem Fld.state_frame_closing (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.stateBlind = true) (hfs : f ≠ .state_sync)
    (e1 : row.state = .FinWait1) (e2 : row'.state = .Closing)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  have hft : HasFourTuple row'.state = HasFourTuple row.state := by rw [e1, e2]; rfl
  have htw : (row'.state = .TimeWait) = (row.state = .TimeWait) := by
    rw [e1, e2]; simp
  cases f
  all_goals try exact absurd hb (by decide)
  all_goals try exact absurd rfl hfs
  case orphan_release =>
    exact orphanRelease_of_row_frame h (fun four => hft ▸ four) (fun wait => htw ▸ wait) hs
  case probe_at_sync =>
    exact probeAt_stateMove hft htw (by rw [e2]; intro h0; cases h0)
      (fun e => by rw [e2] at e; rcases e with e | e <;> cases e) hs h
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h, e1, e2]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs, hft, htw, ne_eq] at h ⊢
    intro hf
    obtain ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h hf
    exact ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, fun g => e11 (g.imp id (fun h0 => by
      rw [e2] at h0; cases h0))⟩
  case cubic_sync =>
    exact cubicSync_of_same hft htw (hs .cubic (by decide) (by decide))
      (hs .ccAlgorithm (by decide) (by decide)) (hs .congestion (by decide) (by decide))
      (hs .sendIss (by decide) (by decide)) (hs .sendUna (by decide) (by decide)) h
  case ka_owed_rxs_due =>
    exact kaOwedRxsDue_of_row_frame h (fun _ => by rw [e1]; trivial) hs
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simpa only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, hft, htw, ne_eq] using h

/-- A `stateBlind` field other than `state_sync` holds after FIN-WAIT-1 or FIN-WAIT-2 -> TIME-WAIT
that keeps every other part it reads: in TIME-WAIT its clauses guarded by `≠ TIME-WAIT` say
nothing. -/
theorem Fld.state_frame_intoTw (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.stateBlind = true) (hfs : f ≠ .state_sync)
    (e1 : row.state = .FinWait1 ∨ row.state = .FinWait2) (e2 : row'.state = .TimeWait)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  have h4 : HasFourTuple row.state := by rcases e1 with e | e <;> rw [e] <;> trivial
  have h4' : HasFourTuple conn.State.TimeWait := trivial
  have hntw : row.state ≠ .TimeWait := by rcases e1 with e | e <;> rw [e] <;> exact fun h0 => by cases h0
  cases f
  all_goals try exact absurd hb (by decide)
  all_goals try exact absurd rfl hfs
  case orphan_release =>
    exact Fld.off_holds .orphan_release (by rw [e2]; rfl)
  case listening_eq =>
    dsimp only [Fld.holds] at h ⊢
    rw [h, e2]
    rcases e1 with e | e <;> rw [e]
  case ecn_sync =>
    have efin : row'.send.fin = row.send.fin := hs .sendFin (by decide) (by decide)
    have emax : row'.send.max = row.send.max := hs .sendMax (by decide) (by decide)
    have eiss : row'.send.iss = row.send.iss := hs .sendIss (by decide) (by decide)
    have ede : TcpLayerTier1.eceDataEnd row'.send = TcpLayerTier1.eceDataEnd row.send :=
      TcpLayerTier1.eceDataEnd_congr efin emax
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, ede, TcpLayerTier1.ecnReductionCeiling_congr eiss emax, hs] at h ⊢
    intro _
    obtain ⟨e1', e2', e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h h4
    exact ⟨e1', e2', e3, e4, e5, e6, e7, fun hne => absurd e2 hne, e9, e10,
      fun g => e11 (g.imp id (fun h0 => by rw [e2] at h0; cases h0))⟩
  case cubic_sync =>
    intro _ hne
    exact absurd e2 hne
  case probe_at_sync =>
    dsimp only [Fld.holds, ProbeAtSync]
    intro _ hne
    exact absurd e2 hne
  case snd_sync =>
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, hs] at h ⊢
    intro _ hlt
    obtain ⟨a1, a2, a3, a4, a5, _, _⟩ := h h4 hlt
    exact ⟨a1, a2, a3, a4, a5, fun hne => absurd e2 hne, fun hne => absurd e2 hne⟩
  case alive_sync =>
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, hs] at h ⊢
    intro _
    obtain ⟨a1, a2, _, _⟩ := h h4
    exact ⟨a1, a2, fun hne => absurd e2 hne, fun hne => absurd e2 hne⟩
  case cong_sync =>
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, hs, h4, h4', e2, hntw, ne_eq, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_implies, false_implies, implies_true,
      true_and, and_true] at h ⊢
    intro hest
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, p, v, r⟩ := h hest
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, p, v,
      fun i x0 m0 b1 b2 b3 b4 => (r i x0 m0 b1 b2 b3 b4).2⟩
  case ka_owed_rxs_due =>
    exact kaOwedRxsDue_of_row_frame h (fun _ => h4) hs
  all_goals
    simp only [Fld.rowReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Part.Same, ne_eq, not_true_eq_false, false_implies, reduceCtorEq,
      not_false_eq_true, true_implies, true_and, and_true] at hs
    simp only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, keptPeerFin, EarlyLastNewest, hs, textStart, h4, h4', e2, hntw, ne_eq, reduceCtorEq,
      not_false_eq_true, not_true_eq_false, true_implies, false_implies, implies_true,
      true_and, and_true] at h ⊢
    with_reducible exact h

/-- A `finMoveBlind` field holds after a `FinMove` that keeps every other part it reads. -/
theorem Fld.state_frame_finMove (f : Fld) {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hb : f.finMoveBlind row.state row'.state = true) (hc : FinMove row.state row'.state = true)
    (hs : ∀ p ∈ f.rowReads, p ≠ .state → p.Same row row')
    (h : f.holds lwB lwE l nm row inc) : f.holds lwB lwE l nm row' inc := by
  simp only [Fld.finMoveBlind, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hb, hb'⟩ := hb
  rcases states_of_finMove hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact f.state_frame hb (by rw [e1]; rfl) (by rw [e2]; rfl) (by rw [e1, e2]; rfl) hs h
  all_goals
    have hfs : f ≠ .state_sync := by
      rcases hb' with hb' | hb'
      · exact hb'
      · rw [e1, e2] at hb'; simp [StateNeutral] at hb'
  · exact f.state_frame_closing hb hfs e1 e2 hs h
  · exact f.state_frame_intoTw hb hfs (Or.inl e1) e2 hs h
  · exact f.state_frame_intoTw hb hfs (Or.inr e1) e2 hs h

/-- Field `f` needs its own proof across a `FinMove` from `s` to `s'` that changes the parts
`changed` and keeps the log observers `kept`: it is touched (`Fld.Touched`), or it reads the state
and is not `finMoveBlind`. -/
def Fld.TouchedFinMove (s s' : conn.State) (f : Fld) (changed : List Part) (kept : List Obs) :
    Bool :=
  f.Touched changed kept || (f.rowReads.contains .state && !f.finMoveBlind s s')

/-- `rowMatchesInc_frame` across a `FinMove`: the step keeps every part outside `changed` but the
state, and proves the fields `Fld.TouchedFinMove` leaves. -/
theorem rowMatchesInc_frame_finMove {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p ≠ .state → p.Same row row')
    (hmove : FinMove row.state row'.state = true)
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept nm l inc l' sfx)
    (hrest : ∀ f : Fld, f.TouchedFinMove row.state row'.state changed kept = true →
      f.holds lwB lwE l' nm row' (Inc.appendOwn inc sfx)) :
    RowMatchesInc lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.TouchedFinMove row.state row'.state changed kept with
  | true => exact hrest f ht
  | false =>
    simp only [Fld.TouchedFinMove, Bool.or_eq_false_iff] at ht
    obtain ⟨hu, hs⟩ := ht
    have hlog' : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx :=
      fun o ho => hlog o (Fld.untouched_log hu o ho)
    have h1 := f.log_frame hm hb hlog' (rowMatchesInc_field hm f)
    cases hst : f.rowReads.contains .state
    · refine f.row_frame (fun p hp => hrow p (Fld.untouched_row hu p hp) ?_) h1
      intro e
      subst e
      have : f.rowReads.contains .state = true := List.contains_iff_mem.mpr hp
      rw [hst] at this
      cases this
    · rw [hst, Bool.true_and, Bool.not_eq_false'] at hs
      exact f.state_frame_finMove hs hmove
        (fun p hp hne => hrow p (Fld.untouched_row hu p hp) hne) h1

end

/-- After `refine rowMatchesInc_step ... ?_`: one goal per field the step
must prove, the others closed by evaluation. -/
macro "step_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;> first | exact absurd hf (by decide) | clear hf))

end TcpLayerTopFrame
