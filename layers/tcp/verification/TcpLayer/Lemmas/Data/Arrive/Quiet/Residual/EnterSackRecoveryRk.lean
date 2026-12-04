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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut SameAckFirst)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords SavedEst LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuietResidual

section DischargedSubObligations

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ### The flight coverage count (RFC 5681 section 4.3)

`FlightCover` places every outstanding data octet within `largest_flight_segment` of the
start of a counted send; at most that many octets of a window narrower than `2^32` share
one wire start, so the data flight is at most the log's outstanding segments times
`largest_flight_segment`. -/

/-- `(tr.take i, e)` is a prefix pair of the log when `e` is its `i`-th entry. -/
theorem mem_prefixes_of_getElem {α : Type} {tr : List α} {i : Nat} {e : α}
    (hk : tr[i]? = some e) : (tr.take i, e) ∈ prefixes tr := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ prefixesAux acc xs from
    this [] tr i hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons u v ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [prefixesAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [prefixesAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [u]) j' hj

/-- At most `L` positions of a window narrower than `2^32` lie within `L` of one wire
start `u`. -/
theorem fiber_length_le (u : UInt32) (L lo : Nat) (F : List Nat) (nd : F.Nodup)
    (win : ∀ k ∈ F, lo ≤ k ∧ k < lo + 4294967296)
    (near : ∀ k ∈ F, (UInt32.ofNat k - u).toNat < L) : F.length ≤ L := by
  have hinj : ∀ a ∈ F, ∀ b ∈ F,
      (UInt32.ofNat a - u).toNat = (UInt32.ofNat b - u).toNat → a = b := by
    intro a ha b hb hab
    rw [UInt32.toNat_sub, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hab
    have hu : u.toNat < 4294967296 := u.toNat_lt
    have wa := win a ha
    have wb := win b hb
    simp only [Nat.reducePow] at hab
    omega
  have hnd : (F.map fun k => (UInt32.ofNat k - u).toNat).Nodup :=
    List.pairwise_map.2 (List.Pairwise.imp_of_mem
      (fun ha hb hne heq => hne (hinj _ ha _ hb heq)) nd)
  have hsub : (F.map fun k => (UInt32.ofNat k - u).toNat) ⊆ List.range L := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (near k hk)
  have hlen := hnd.length_le_of_subset hsub
  simpa using hlen

/-- A window of positions narrower than `2^32`, each within `L` of some wire start in `U`,
has at most `U.length * L` positions. -/
theorem cover_length_le (L lo : Nat) : ∀ (U : List UInt32) (D : List Nat), D.Nodup →
    (∀ k ∈ D, lo ≤ k ∧ k < lo + 4294967296) →
    (∀ k ∈ D, ∃ u ∈ U, (UInt32.ofNat k - u).toNat < L) → D.length ≤ U.length * L
  | [], D, _, _, cov => by
    cases D with
    | nil => simp
    | cons k D =>
      obtain ⟨u, hu, _⟩ := cov k List.mem_cons_self
      cases hu
  | u :: U, D, nd, win, cov => by
    have h1 : D.countP (fun k => decide ((UInt32.ofNat k - u).toNat < L)) ≤ L := by
      rw [List.countP_eq_length_filter]
      exact fiber_length_le u L lo _ (List.Nodup.sublist List.filter_sublist nd)
        (fun k hk => win k ((List.mem_filter.mp hk).1))
        (fun k hk => of_decide_eq_true (List.mem_filter.mp hk).2)
    have h2 : D.countP (fun k => ¬ decide ((UInt32.ofNat k - u).toNat < L)) ≤ U.length * L := by
      rw [List.countP_eq_length_filter]
      exact cover_length_le L lo U _ (List.Nodup.sublist List.filter_sublist nd)
        (fun k hk => win k ((List.mem_filter.mp hk).1))
        (fun k hk => by
          obtain ⟨hkD, hnp⟩ := List.mem_filter.mp hk
          obtain ⟨v, hv, hlt⟩ := cov k hkD
          rcases List.mem_cons.mp hv with rfl | hv
          · exfalso; simp [hlt] at hnp
          · exact ⟨v, hv, hlt⟩)
    rw [List.length_eq_countP_add_countP (fun k => decide ((UInt32.ofNat k - u).toNat < L)),
      List.length_cons, Nat.succ_mul]
    omega

/-- No FIN to leave out: every position of the range. -/
theorem filter_range_none_length (lo n : Nat) :
    n ≤ ((List.range' lo n).filter (fun k => decide ((none : Option Nat) ≠ some k))).length := by
  have hall : (List.range' lo n).filter (fun k => decide ((none : Option Nat) ≠ some k)) =
      List.range' lo n :=
    List.filter_eq_self.mpr (fun k _ => by simp)
  exact Nat.le_of_eq (by rw [hall, List.length_range'])

/-- A FIN at `p` leaves out at most `p` itself, and nothing when `p` is outside the range. -/
theorem filter_range_some_length (lo n p : Nat) :
    n ≤ ((List.range' lo n).filter (fun k => decide (some p ≠ some k))).length +
      (if lo ≤ p ∧ p < lo + n then 1 else 0) := by
  have hsplit := List.length_eq_countP_add_countP (fun k => decide (some p ≠ some k))
    (l := List.range' lo n)
  rw [List.length_range'] at hsplit
  have hc : (List.range' lo n).countP (fun k => ¬ decide (some p ≠ some k)) ≤
      (if lo ≤ p ∧ p < lo + n then 1 else 0) := by
    split
    · rw [List.countP_eq_length_filter]
      have hsub : ((List.range' lo n).filter (fun k => ¬ decide (some p ≠ some k))) ⊆ [p] := by
        intro k hk
        have hk2 := (List.mem_filter.mp hk).2
        simp at hk2
        simp [hk2]
      have hlen := (List.Nodup.sublist List.filter_sublist
        (List.nodup_range' (s := lo) (n := n))).length_le_of_subset hsub
      simpa using hlen
    · rename_i hp
      refine Nat.le_of_eq (List.countP_eq_zero.mpr fun k hk hk2 => ?_)
      simp at hk2
      rw [List.mem_range'_1] at hk
      exact hp (by rw [hk2]; exact hk)
  rw [← List.countP_eq_length_filter]
  omega

/-- **The counting core.** Positions from SND.UNA to SND.MAX less the SYN (when SND.UNA is
ISS) and the FIN, each within `L` of a wire start of `U`. -/
theorem data_cover_count (una mx iss L S F : Nat) (fp : Option Nat) (U : List UInt32)
    (hS : (S = 1 ∧ una = iss ∧ una < mx) ∨ (S = 0 ∧ ¬ (una = iss ∧ una < mx)))
    (hF : ∀ p, fp = some p → una ≤ p → p < mx → 1 ≤ F)
    (hissle : iss ≤ una) (hspan : mx - una < 4294967296)
    (cov : ∀ k, una ≤ k → k < mx → k ≠ iss → fp ≠ some k →
      ∃ u ∈ U, (UInt32.ofNat k - u).toNat < L) :
    (mx - una) - (S + F) ≤ U.length * L := by
  have hD := cover_length_le L una U
    ((List.range' (una + S) (mx - (una + S))).filter (fun k => decide (fp ≠ some k)))
    (List.Nodup.sublist List.filter_sublist List.nodup_range')
    (fun k hk => by
      have hk' := List.mem_range'_1.mp ((List.mem_filter.mp hk).1)
      omega)
    (fun k hk => by
      have hk' := List.mem_range'_1.mp ((List.mem_filter.mp hk).1)
      have hfk : fp ≠ some k := of_decide_eq_true (List.mem_filter.mp hk).2
      refine cov k (by omega) (by omega) ?_ hfk
      rcases hS with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> omega)
  cases fp with
  | none =>
    have hA := filter_range_none_length (una + S) (mx - (una + S))
    have hS1 : S ≤ 1 := by rcases hS with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    omega
  | some p =>
    have hA := filter_range_some_length (una + S) (mx - (una + S)) p
    have hS1 : S ≤ 1 := by rcases hS with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    split at hA
    · have := hF p rfl (by omega) (by omega)
      omega
    · omega

/-- A processed ACK of SND.UNA keeps the log's outstanding segments. -/
theorem outstandingSegments_snoc_received_at_una (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (hak : x.seg.header.ack = (sndState a (proj tr)).una) :
    outstandingSegments a (tr ++ [.received x m]) = outstandingSegments a tr := by
  have hp : proj (tr ++ [.received x m]) = proj tr ++ [.received x] :=
    TcpLayerTopRowRecovery.proj_snoc_received tr x m
  obtain ⟨hi, hn⟩ := TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt a (proj tr) x
  have hu := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una a (proj tr) x (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  have hout : ∀ y, outstanding (sndState a (proj (tr ++ [.received x m]))) y =
      outstanding (sndState a (proj tr)) y := by
    intro y; unfold outstanding; rw [hp, hi, hn, hu]
  unfold outstandingSegments
  simp only [hout, TcpLayerUser.prefixes_snoc, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, List.append_nil]

/-- **Third-duplicate-ACK `hbudget` discharge** when `c'.send_cold.ep_seg_budget.val ≤ 1`
(since `1 ≤ max _ 1`) or from conditional budget hypothesis when `1 < c'.send_cold.ep_seg_budget.val`. -/
theorem third_budget_of_gt_one {B E : Type} {c' : conn.Conn B E} {n : Nat}
    (hgt : 1 < c'.send_cold.ep_seg_budget.val → c'.send_cold.ep_seg_budget.val ≤ max (n / 2) 1) :
    c'.send_cold.ep_seg_budget.val ≤ max (n / 2) 1 := by
  by_cases h : 1 < c'.send_cold.ep_seg_budget.val
  · exact hgt h
  · have hle : c'.send_cold.ep_seg_budget.val ≤ 1 := Nat.le_of_not_lt h
    exact le_trans hle (Nat.le_max_right _ _)

/-- Outside fast recovery (`c.congestion.recovery ≠ .Fast`), `¬ advEntered c c2 ack`
immediately implies `c2.congestion.recovery ≠ .Fast`. -/
theorem not_fast2_of_not_fast_and_not_advEntered {B E : Type}
    {c c2 : conn.Conn B E} {ack : U64}
    (hnf : c.congestion.recovery ≠ .Fast) (hno_ent : ¬ advEntered c c2 ack) :
    c2.congestion.recovery ≠ .Fast :=
  fun h2 => hno_ent ⟨h2, fun ⟨h1, _⟩ => hnf h1⟩

theorem react_nonTxRx {e : Entry Msg} (he : ReactEntry e) :
    TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := by
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ h => nomatch h), fun _ h => nomatch h⟩

def RetKeep {B E : Type} (x d : conn.Conn B E) : Prop :=
  d.retrans = x.retrans ∧ d.outstanding_since = x.outstanding_since ∧
  d.now = x.now ∧ d.state = x.state ∧ d.send.una = x.send.una ∧
  d.send.max = x.send.max ∧ d.send.window = x.send.window ∧ d.recv.next = x.recv.next ∧
  d.send.iss = x.send.iss

theorem RetKeep.refl {B E : Type} (x : conn.Conn B E) : RetKeep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RetKeep.trans {B E : Type} {x y z : conn.Conn B E}
    (h1 : RetKeep x y) (h2 : RetKeep y z) : RetKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem refresh_cold_mask_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : RetKeep x d := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem handle_ece_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) : RetKeep x d := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact RetKeep.refl _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have h1 : RetKeep x x1 := by
        split at hx1
        · unfold conn.Conn.set_retransmit at hx1
          obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
          rw [← ok_inj hx1]; exact RetKeep.refl _
        · rw [← ok_inj hx1]; exact RetKeep.refl _
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      have hkeep := refresh_cold_mask_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
      exact h1.trans (show RetKeep x1 d from hkeep)
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      have hkeep := refresh_cold_mask_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
      exact hkeep

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem clear_limited_transmit_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) : RetKeep x d := by
  unfold conn.Conn.clear_limited_transmit at h
  simp only [lift, bind_ok] at h
  split at h <;> (rw [← ok_inj h]; exact RetKeep.refl _)

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem init_recovery_budget_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) : RetKeep x d := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]
  exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem cap_successive_loss_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {una cwnd thresh : U64}
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una cwnd thresh = ok d) : RetKeep x d := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]; exact RetKeep.refl _
  · iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]; exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem enter_sack_recovery_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {ece : Bool}
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) : RetKeep x d := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact RetKeep.refl _
    split at h
    · rw [← ok_inj h]; exact RetKeep.refl _
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact RetKeep.refl _
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    have k1 := cap_successive_loss_rk hs1
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have k2 : RetKeep s1 s2 := by
      split at hs2
      · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
        rw [← ok_inj hs2]; exact RetKeep.refl _
      · rw [← ok_inj hs2]; exact RetKeep.refl _
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
    have k3 := clear_limited_transmit_rk hs3
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
    have k4 := init_recovery_budget_rk hs4
    replace h := (TcpLayerArrive.sack_entry_refresh iR iM eR eM s4 x.incarnation.send.max x.incarnation.send.una).symm.trans h
    have k5 := refresh_cold_mask_rk h
    exact k1.trans (k2.trans (k3.trans (k4.trans k5)))
  · rw [← ok_inj h]; exact RetKeep.refl _

/-- The quiet ACK classes without the third duplicate ACK give them without its FIN-free form (a
FIN|ACK is never a duplicate ACK). -/
theorem whichAck_weak {c : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64}
    (h : ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))) :
    ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false)) :=
  h.imp id fun h' => ⟨h'.1, fun ⟨a, b, g, _⟩ => h'.2 ⟨a, b, g⟩⟩

end DischargedSubObligations

/-! ## Section 2: the arms of `dataQuietGoPlusStep_of_arms` and End-to-End Producers -/

/-- The ESTABLISHED advancing ACK (with or without the SACK entry, URG clear, with or without an
ECN-Echo cut) on a row
with a retained FIN (`KeptFin`) whose in-order text reaches the FIN's backing
run: the text stage takes the FIN (RFC 9293 section 3.10.7.4, eighth check)
and the row moves to CLOSE-WAIT (`TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`). -/
abbrev KeptJoinSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
    arv.segment.header.flags.urg = false ∧
    c.send.una.val < ack.val ∧
    ∃ position textPosition : U64,
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      textPosition.val ≤ c.recv.next.val ∧
      c.recv.next.val - textPosition.val < sg.text.val ∧
      ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
            (c.recv.edge.val - c.recv.next.val))
            (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val)

/-- The ESTABLISHED quiet ACK (SEG.ACK at or below SND.UNA: the same ACK or an
old one; RFC 9293 section 3.10.7.4, fifth check) on a row with a retained FIN
(`KeptFin`) whose in-order text reaches the FIN's backing run, with or without the
SACK entry (RFC 6675 section 5) and an ECN-Echo cut, URG clear. The text carries octets, so it is never the third duplicate ACK (arms
B2b and B2c of `dataQuietGoPlusStep_of_arms`). -/
abbrev KeptJoinQuietSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
    arv.segment.header.flags.urg = false ∧
    ack.val ≤ c.send.una.val ∧
    ∃ position textPosition : U64,
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      textPosition.val ≤ c.recv.next.val ∧
      c.recv.next.val - textPosition.val < sg.text.val ∧
      ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
            (c.recv.edge.val - c.recv.next.val))
            (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val)

/-- `KeptJoinSlice` and `KeptJoinQuietSlice` with URG set (RFC 9293 section
3.10.7.4, sixth check, then the eighth): the in-order text that reaches the
retained FIN carries an urgent pointer; on an advancing ACK, or on a quiet ACK with or without
the SACK entry; with or without an ECN-Echo cut. -/
abbrev KeptJoinUrgSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
    arv.segment.header.flags.urg = true ∧
    (c.send.una.val < ack.val ∨
      ack.val ≤ c.send.una.val) ∧
    ∃ position textPosition : U64,
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      textPosition.val ≤ c.recv.next.val ∧
      c.recv.next.val - textPosition.val < sg.text.val ∧
      ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
            (c.recv.edge.val - c.recv.next.val))
            (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val)

/-- The arms of `dataQuietGoPlusStep_of_arms` where the in-order text
reaches a retained FIN (`KeptJoinSlice`, `KeptJoinQuietSlice`,
`KeptJoinUrgSlice`). -/
abbrev KeptJoinCase {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  KeptJoinSlice laws c c2 c' arv sg ack ∨ KeptJoinQuietSlice laws c c2 c' arv sg ack ∨
    KeptJoinUrgSlice laws c c2 c' arv sg ack

/-- The FIN the slices of `other_go` take: none, or a peer `<FIN>` the run leaves untaken
(`TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenCase`). -/
def FinOk {B E : Type} (c c' : conn.Conn B E) (sg : arrive.Seg) (arv : Arrival) : Prop :=
  arv.segment.header.flags.fin = false ∨
    TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenCase c c' sg arv

theorem FinOk.of_false {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg} {arv : Arrival}
    (h : arv.segment.header.flags.fin = false) : FinOk c c' sg arv := Or.inl h

theorem FinOk.untaken {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg} {arv : Arrival}
    (h : FinOk c c' sg arv) :
    TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
  h.imp id (fun u => ⟨u.1, u.2⟩)

/-- The FIN a kept-join step takes: none, one the run leaves untaken, or one past the FIN the
row keeps (`TcpLayerTopDataGeneralGoTakesText.KeptFinOk`). -/
def KeptFinStepOk {B E : Type} (c c' : conn.Conn B E) (sg : arrive.Seg) (arv : Arrival) : Prop :=
  TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment

theorem FinOk.keptStep {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg} {arv : Arrival}
    (h : FinOk c c' sg arv) : KeptFinStepOk c c' sg arv :=
  TcpLayerTopDataGeneralGoTakesText.KeptFinOk.of_untaken h.untaken

/-- The CLOSE-WAIT arm of `dataQuietGoPlusStep_of_arms`: every ACK class, proved on
CLOSE-WAIT, CLOSING and LAST-ACK (`TcpLayerTopCloseArriveClosingGoInputs.closeWait_procOut_all`). -/
abbrev CloseWaitClassSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (_laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (_arv : Arrival) (_sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .CloseWait

/-- The ESTABLISHED arms of `dataQuietGoPlusStep_of_arms` at a SACK entry on an ACK of
nothing new (RFC 6675 section 5): SEG.ACK = SND.UNA, not the third duplicate ACK, and the ACK
check changed the recovery state; any text stops before a retained FIN's run, lies off RCV.NXT or is absent
(`TailGeometry`). -/
abbrev EstSackEntrySlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .Established ∧ rxVerd c arv.segment = .accept ∧
    TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
    arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
    ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) ∧
    c2.congestion.recovery ≠ c.congestion.recovery

/-- ESTABLISHED arrivals outside the receive window that RFC 9293 section 3.10.7.4's zero-window
allowance lets through (`.outsideWindow`; `ActionOk` forces RCV.WND = 0), with the run taken with
`ce = false` (`TcpLayerTopDataGeneralGo.aogw_ce_untaken`), on every ACK except an advancing ACK
that enters fast recovery (RFC 6675 section 5 SACK entry). -/
abbrev EstZeroWindowSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (_laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (_sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ rxVerd c arv.segment = .outsideWindow ∧
    ¬ (c.send.una.val < ack.val ∧ advEntered c c2 ack)

/-- The FIN-WAIT-1 and FIN-WAIT-2 arms of `dataQuietGoPlusStep_of_arms` at an accepted ACK
of nothing new (ISS < SND.UNA, SEG.ACK not past SND.UNA; RFC 9293 section 3.10.7.4, FIN-WAIT-1
and FIN-WAIT-2 STATE: the ACK leaves our FIN as it is, so the state is kept), any text stops
before a retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`): a duplicate ACK at SND.UNA (RFC 5681
section 3.2, `DuplicateFirstGuard`), or an old ACK or a non-duplicate ACK at SND.UNA whose ACK
check keeps the recovery state, without an ECN-Echo cut, or a SACK entry at SND.UNA (RFC 6675
section 5: the ACK check changed the recovery state). -/
abbrev FinWaitSameSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  (c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ rxVerd c arv.segment = .accept ∧
    TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
    c.send.iss.val < c.send.una.val ∧ ¬ c.send.una.val < ack.val ∧
    ((arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false)) ∨
      ((ack.val < c.send.una.val ∨
          (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
            ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
              TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false))) ∧
        c2.congestion.recovery = c.congestion.recovery ∧ ¬ eceCut c sg) ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false) ∧
        c2.congestion.recovery ≠ c.congestion.recovery))

/-- The arms of `dataQuietGoPlusStep_of_arms` at an advancing ACK with an ECN-Echo cut and
no SACK entry (RFC 3168 section 6.1.2) on a row the ACK keeps in its state (`AdvKept`:
ESTABLISHED, or FIN-WAIT-1 when the ACK leaves our FIN unacknowledged; RFC 9293 section
3.10.7.4, FIN-WAIT-1 STATE: "In addition to the processing for the ESTABLISHED state"); any text
stops before a retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`); accepted, or outside the window
under RFC 9293 section 3.10.7.4's zero-window allowance (the run with `ce = false`). -/
abbrev EstAdvCutSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  TcpLayerTopDataGeneralGoTakesText.AdvKept c sg ∧ TcpLayerTopDataGeneralGoTakesText.FinKept c sg ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow) ∧
    c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ eceCut c sg

/-- The ESTABLISHED arms of `dataQuietGoPlusStep_of_arms` at a quiet ACK with an ECN-Echo cut
(RFC 3168 section 6.1.2): SEG.ACK below SND.UNA, or at it, not the third duplicate ACK and the
ACK check keeping the recovery state (no SACK entry); any URG; any text stops before a retained FIN's run, lies off RCV.NXT or is
absent (`TailGeometry`). -/
abbrev EstQuietCutSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ rxVerd c arv.segment = .accept ∧
    TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
    (ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) ∧
        c2.congestion.recovery = c.congestion.recovery)) ∧ eceCut c sg

/-- The arms of `dataQuietGoPlusStep_of_arms` at an ACK of nothing new (SEG.ACK at most
SND.UNA; on FIN-WAIT-2 every ACK is one, SND.UNA = SND.MAX) on a row that takes text (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2) past our SYN (ISS <
SND.UNA): accepted with any text stopping before a retained FIN's run, lying off RCV.NXT or absent
(`TailGeometry`), or outside the window under RFC 9293 section 3.10.7.4's zero-window allowance;
any recovery state, URG and ECN-Echo. -/
abbrev TakesTextQuietSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  TcpLayerTopDataGeneralGoTakesText.TakesText c.state ∧ c.send.iss.val < c.send.una.val ∧
    (¬ c.send.una.val < ack.val ∨ c.state = .FinWait2) ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow)

/-- The arms of `dataQuietGoPlusStep_of_arms` at an advancing ACK that takes the SACK entry
(`advEntered`: from outside fast recovery, or after a full ACK in it; RFC 6675 section 5, RFC
6582 section 3.2) on a row the ACK keeps in its state (`AdvKept`: ESTABLISHED, or FIN-WAIT-1 when
the ACK leaves our FIN unacknowledged), with or without an ECN-Echo, any URG; any text stops before a
retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`); accepted, or outside the window under RFC 9293
section 3.10.7.4's zero-window allowance (the run with `ce = false`). -/
abbrev EstAdvEntrySlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  TcpLayerTopDataGeneralGoTakesText.AdvKept c sg ∧ TcpLayerTopDataGeneralGoTakesText.FinKept c sg ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow) ∧
    c.send.una.val < ack.val ∧ advEntered c c2 ack

/-- The FIN-WAIT-1 arms of `dataQuietGoPlusStep_of_arms` at an advancing ACK (RFC 9293
section 3.10.7.4, FIN-WAIT-1 STATE: "In addition to the processing for the ESTABLISHED state, if
the FIN segment is now acknowledged, then enter FIN-WAIT-2"): ISS < SND.UNA < SEG.ACK, our FIN
acknowledged or not, no SACK loss entry (`advEntered`) and no ECN-Echo cut; any text stops before
a retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`); accepted, or outside the window under RFC 9293
section 3.10.7.4's zero-window allowance (the run with `ce = false`). -/
abbrev FinWait1AdvSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .FinWait1 ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow) ∧
    c.send.iss.val < c.send.una.val ∧ c.send.una.val < ack.val ∧
    ¬ advEntered c c2 ack ∧ ¬ eceCut c sg

/-- The FIN-WAIT-1 arms of `dataQuietGoPlusStep_of_arms` on the row a CLOSE in SYN-RECEIVED
left (SND.UNA = ISS; RFC 9293 section 3.10.4: our SYN and FIN are in flight) at an ACK of nothing
new (SEG.ACK at most ISS: the row stays unsynchronized on our side, RFC 9293 section 3.10.7.4);
accepted with any text stopping before a retained FIN's run or absent (`TailGeometry`), or outside
the window under RFC 9293 section 3.10.7.4's zero-window allowance. -/
abbrev Fw1IssQuietSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow)

/-- The FIN-WAIT-1 arms of `dataQuietGoPlusStep_of_arms` on the row a CLOSE in SYN-RECEIVED
left (SND.UNA = ISS; RFC 9293 section 3.10.4) at an ACK of our SYN (SEG.ACK = ISS + 1, the row
stays in FIN-WAIT-1) or of our SYN and FIN (SEG.ACK = ISS + 2: RFC 9293 section 3.10.7.4,
FIN-WAIT-1 STATE, "if the FIN segment is now acknowledged, then enter FIN-WAIT-2"); accepted with
any text stopping before a retained FIN's run or absent (`TailGeometry`), or outside the window
under RFC 9293 section 3.10.7.4's zero-window allowance. -/
abbrev Fw1IssAdvSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧ c.send.una.val < ack.val ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow)

/-- The FIN-WAIT-1 arms of `dataQuietGoPlusStep_of_arms` at an advancing ACK past our SYN
(ISS < SND.UNA < SEG.ACK) that covers our FIN (`finAckedBy`: RFC 9293 section 3.10.7.4, FIN-WAIT-1
STATE, the row enters FIN-WAIT-2) and takes the SACK entry (`advEntered`, RFC 6675 section 5) or
an ECN-Echo cut (RFC 3168 section 6.1.2); accepted with any text stopping before a retained FIN's
run or absent (`TailGeometry`), or outside the window under RFC 9293 section 3.10.7.4's
zero-window allowance. -/
abbrev Fw1FinAckedMarkSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .FinWait1 ∧ c.send.iss.val < c.send.una.val ∧ c.send.una.val < ack.val ∧
    TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = true ∧
    (advEntered c c2 ack ∨ eceCut c sg) ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow)

/-- A FIN-WAIT-1 ACK past our SYN, quiet (SEG.ACK at or below SND.UNA) or advancing, on a row with
a retained FIN (`KeptFin`) whose in-order text reaches the FIN's backing run, with or without the
SACK entry (RFC 6675 section 5), fast recovery and an ECN-Echo cut, URG set or clear: the text
stage takes the FIN (RFC 9293 section 3.10.7.4, eighth check, FIN-WAIT-1 STATE) and the row moves
to CLOSING, or to TIME-WAIT when the ACK acknowledged our FIN (FIN-WAIT-2 after the ACK check). -/
abbrev KeptJoinFw1QuietSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .FinWait1 ∧
    c.send.iss.val < c.send.una.val ∧
    ((c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept ∧
      ∃ position textPosition : U64,
        seq.lift_seq c.recv.next sg.seq = ok position ∧
        position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
          ok textPosition ∧
        textPosition.val ≤ c.recv.next.val ∧
        c.recv.next.val - textPosition.val < sg.text.val ∧
        ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
          held.2 = c.recv_cold.early_fin.val ∧
          held.1 ≤ c.recv.next.val + min
            (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
              (c.recv.edge.val - c.recv.next.val))
              (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
            (c.recv_cold.early_fin.val - c.recv.next.val))

/-- The FIN-WAIT-2 step whose in-order text reaches a retained FIN (`KeptFin`): any ACK (on
FIN-WAIT-2 SND.UNA = SND.MAX, so none advances), any ECN-Echo, URG set or clear. The text stage
takes the FIN and the row moves to TIME-WAIT (RFC 9293 section 3.10.7.4, eighth check,
FIN-WAIT-2 STATE: "Enter the TIME-WAIT state. Start the time-wait timer, turn off the other
timers"). -/
abbrev KeptJoinFw2Slice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .FinWait2 ∧
    ((c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept ∧
      ∃ position textPosition : U64,
        seq.lift_seq c.recv.next sg.seq = ok position ∧
        position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
          ok textPosition ∧
        textPosition.val ≤ c.recv.next.val ∧
        c.recv.next.val - textPosition.val < sg.text.val ∧
        ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
          held.2 = c.recv_cold.early_fin.val ∧
          held.1 ≤ c.recv.next.val + min
            (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
              (c.recv.edge.val - c.recv.next.val))
              (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
            (c.recv_cold.early_fin.val - c.recv.next.val))

/-- The FIN-WAIT-1 step on the row a CLOSE in SYN-RECEIVED left (SND.UNA = ISS, RFC 9293 section
3.10.4) whose in-order text reaches a retained FIN (`KeptFin`), any ACK, any ECN-Echo, URG set or
clear: the text stage takes the FIN (RFC 9293 section 3.10.7.4, eighth check, FIN-WAIT-1 STATE)
and the row moves to CLOSING, or to TIME-WAIT when the ACK acknowledged our SYN and FIN
(FIN-WAIT-2 after the ACK check). -/
abbrev KeptJoinFw1IssSlice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧
    ((c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept ∧
      ∃ position textPosition : U64,
        seq.lift_seq c.recv.next sg.seq = ok position ∧
        position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
          ok textPosition ∧
        textPosition.val ≤ c.recv.next.val ∧
        c.recv.next.val - textPosition.val < sg.text.val ∧
        ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
          held.2 = c.recv_cold.early_fin.val ∧
          held.1 ≤ c.recv.next.val + min
            (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
              (c.recv.edge.val - c.recv.next.val))
              (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
            (c.recv_cold.early_fin.val - c.recv.next.val))

#print axioms third_budget_of_gt_one
#print axioms not_fast2_of_not_fast_and_not_advEntered
end TcpLayerTopDataArriveQuietResidual
