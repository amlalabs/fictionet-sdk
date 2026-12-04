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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcReact
open TcpLayerTopDataArriveRfcCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRst

open TcpLayerArrive (ok_inj le32_nat lt32_nat ofNat32)

/-! # Phase 2 arrival: accepted in-order RST closing an open data row (`TcpLayerTopDataArriveRst`)

Proves `arrive_reset_step_rel`: full `TcpTopRel`, `At`, and `OnTime` preservation
when an open data row (`IsOpenDataState row.state`) receives an accepted in-order
RST (`x.d.action = .reset`), transitions to `State.Closed` via `arrive.Conn.reset`,
and queues `CloseReport.Aborted` (`s'.reports_owed = true`), emitting the 2-event
host burst:
```
  [.host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩),
   .queueReport nm t .aborted]
```
-/

/-! ## Pure `TcpProtoSpec` & `HostCalls` lemmas for `.reset` + `.report t .aborted` -/

theorem crossingSynAck_false_of_reset (p : List Event) (x : Rx)
    (hrst : x.d.action = .reset) :
    crossingSynAck p x = false := by
  apply crossingSynAck_false_of_tests
  unfold crossingSynAckTests
  cases (txs p).find? (·.seg.isInitialSyn) with
  | none => rfl
  | some _ =>
    cases (rxs p).find? (fun r => r.seg.isInitialSyn && (r.d.action == .process)) with
    | none => rfl
    | some _ => simp [hrst]

theorem ended_snoc_reset (p : List Event) (x : Rx) (hrst : x.d.action = .reset) :
    ended (p ++ [.received x]) = true := by
  unfold ended
  rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
  simp [hrst]

theorem owedReplies_snoc_reset (a : Agreed) (p : List Event) (x : Rx)
    (hrst : x.d.action = .reset) :
    owedReplies a (p ++ [.received x]) = [] := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [TcpProtoSpec.owedStep, hrst]

theorem upsertReport_close (prs : List (Nat × Report)) (nm : Nat) (r : Report)
    (hr : r = .aborted ∨ r = .refused) :
    upsertReport prs nm r = prs ++ [(nm, r)] := by
  unfold upsertReport
  have hgo : ∀ l : List (Nat × Report), upsertReport.go nm r l = (false, l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨n, r'⟩
      unfold upsertReport.go
      have hsame : sameReportSlot r' r = false := by
        rcases hr with rfl | rfl <;> cases r' <;> rfl
      simp [hsame, ih]
  rw [hgo prs]
  rfl

theorem rowPendingReports_close_not_mem {Bf Rn : Type} {row : conn.Conn Bf Rn} {r : Report}
    (hcl : row.reports.close = .None) (hr : r = .aborted ∨ r = .refused) :
    r ∉ rowPendingReports row := by
  unfold rowPendingReports
  rw [hcl]
  intro hm
  simp only [List.nil_append, List.mem_append] at hm
  rcases hr with rfl | rfl <;> rcases hm with (h1 | h2) | h3
  all_goals first
    | (split at h1 <;> simp at h1)
    | (split at h2 <;> simp at h2)
    | (split at h3 <;> simp at h3)

theorem rowPendingReports_set_close {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {crep : conn.CloseReport} {r q : Report}
    (hcl : row.reports.close = .None)
    (hrep : row'.reports = { row.reports with close := crep, pending := true })
    (hcr : (crep = .Aborted ∧ r = .aborted) ∨ (crep = .Refused ∧ r = .refused)) :
    q ∈ rowPendingReports row' ↔ q = r ∨ q ∈ rowPendingReports row := by
  unfold rowPendingReports
  rcases hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rw [hrep, hcl]
    simp [List.mem_append, or_assoc, or_left_comm, or_comm]

theorem proj_snoc_report {Message : Type} (tr : List (Entry Message)) (t : Nat) (r : Report) :
    proj (tr ++ [.report t r]) = proj tr := by
  unfold proj; rw [List.filterMap_append]; simp [Entry.event?]

private theorem take_snoc_two_le {α : Type} {xs : List α} {a b : α} {k : Nat} (hk : k ≤ xs.length) :
    (xs ++ [a, b]).take k = xs.take k := by
  rw [List.take_append_of_le_length hk]

private theorem getElem?_snoc_two_lt {α : Type} {xs : List α} {a b : α} {k : Nat} (hk : k < xs.length) :
    (xs ++ [a, b])[k]? = xs[k]? := by
  rw [List.getElem?_append_left hk]

private theorem reactionEnd_snoc_two {Message : Type} (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (t : Nat) (r : Report) {i : Nat} (hi : i < tr.length) :
    reactionEnd (tr ++ [.received x m, .report t r]) i = reactionEnd tr i := by
  have h1 : tr ++ [Entry.received x m, Entry.report t r] = (tr ++ [Entry.received x m]) ++ [Entry.report t r] := by simp
  rw [h1]
  have hre1 : reactionEnd (tr ++ [Entry.received x m]) i = reactionEnd tr i :=
    reactionEnd_snoc_nonReaction tr (.received x m) i hi rfl
  have hlt1 : reactionEnd (tr ++ [Entry.received x m]) i < (tr ++ [Entry.received x m]).length := by
    rw [hre1]; have := reactionEnd_le_length tr i hi; simp; omega
  rw [reactionEnd_snoc_reaction_of_lt (by simp; omega) hlt1, hre1]

private theorem inResponse_snoc_two_of_le {Message : Type} (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (t : Nat) (r : Report) (i k : Nat) (hk : k < tr.length) :
    inResponse (tr ++ [.received x m, .report t r]) i k = inResponse tr i k := by
  have h1 : tr ++ [Entry.received x m, Entry.report t r] = (tr ++ [Entry.received x m]) ++ [Entry.report t r] := by simp
  rw [h1]
  rw [inResponse_snoc_of_le (tr ++ [Entry.received x m]) (Entry.report t r) i k (by simp; omega)]
  exact inResponse_snoc_of_le tr (Entry.received x m) i k (Nat.le_of_lt hk)

private theorem outstanding_lt32_una_false_rst (st : SndState) (y : UInt32)
    (hflt : st.iss.isSome = true → (st.nxt - st.una).toNat ≤ 2147483648)
    (hout : outstanding st y = true) (hlt : lt32 y st.una = true) : False := by
  unfold outstanding inRange32 at hout
  simp only [Bool.and_eq_true, Option.any_eq_true] at hout
  have hf := hflt hout.1
  obtain ⟨d, hd, hdlt⟩ := hout.2
  have hy : y.toNat < 4294967296 := y.toBitVec.isLt
  have hu : st.una.toNat < 4294967296 := st.una.toBitVec.isLt
  simp only [SerialArithmetic.distance, SerialArithmetic.Valid, SerialArithmetic.modulus,
    SerialArithmetic.tcpBits, Nat.reducePow, hu, hy, show (0 : Nat) < 32 from by decide,
    and_self, ↓reduceIte, Option.some.injEq] at hd
  rw [lt32_nat] at hlt
  simp only [decide_eq_true_eq] at hdlt hlt
  omega

theorem sndState_iss_none_of_ourSyns_nil_rst (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none := by
  have htxs_s : ∀ (ys : List Event) (t : Tx), txs (ys ++ [.sent t]) = txs ys ++ [t] := fun ys t => by
    simp [txs, Event.tx?]
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    have hxs : ourSyns xs = [] := by
      unfold ourSyns at h ⊢
      cases e with
      | sent t =>
        rw [htxs_s, List.map_append, List.filter_append] at h
        exact (List.append_eq_nil_iff.mp h).1
      | received _ => rwa [txs_snoc_received] at h
      | closed t0 c0 =>
        have : txs (xs ++ [.closed t0 c0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | cwndReduced t0 =>
        have : txs (xs ++ [.cwndReduced t0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathMtuReduced t0 m0 =>
        have : txs (xs ++ [.pathMtuReduced t0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathMtuConfirmed t0 m0 =>
        have : txs (xs ++ [.pathMtuConfirmed t0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathProbeRequested t0 s0 m0 =>
        have : txs (xs ++ [.pathProbeRequested t0 s0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | closeRequested t0 =>
        have : txs (xs ++ [.closeRequested t0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (sndStep a (sndState a xs) (xs, e)).iss = none
    have hi := ih hxs
    cases e with
    | sent t =>
      have hns : t.seg.isSyn = false := by
        unfold ourSyns at h
        rw [htxs_s, List.map_append, List.filter_append] at h
        have h2 := (List.append_eq_nil_iff.mp h).2
        cases hsyn : t.seg.isSyn
        · rfl
        · simp [hsyn] at h2
      unfold sndStep
      by_cases hr : t.seg.header.flags.rst = true
      · simp [hr, hi]
      · simp [hr, hi, hns]
    | received _ =>
      unfold sndStep
      simp only [hi, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ =>
      exact hi

theorem noPendingEndpointObligations_snoc_reset_report {Message : Type}
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (x : Rx) (m : RecvMore) (t_rep : Nat) (r_rep : Report) (hrst : x.d.action = .reset)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648)
    (hnp : NoPendingEndpointObligations cfg a tr reopened) :
    NoPendingEndpointObligations cfg a (tr ++ [.received x m, .report t_rep r_rep]) reopened := by
  have hne : x.d.action ≠ .process := by rw [hrst]; decide
  have hlt_of_ne : ∀ {k : Nat} {e0 : Entry Message},
      (tr ++ [Entry.received x m, Entry.report t_rep r_rep])[k]? = some e0 →
      e0 ≠ .received x m → e0 ≠ .report t_rep r_rep → k < tr.length := by
    intro k e0 hk hne1 hne2
    have hlen := (List.getElem?_eq_some_iff.mp hk).1
    simp at hlen
    by_contra hge
    have hk_ge : tr.length ≤ k := Nat.le_of_not_lt hge
    have hk_cases : k = tr.length ∨ k = tr.length + 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [List.getElem?_append_right (Nat.le_refl _)] at hk
      simp at hk; exact hne1 hk.symm
    · rw [List.getElem?_append_right (by omega)] at hk
      have : tr.length + 1 - tr.length = 1 := by omega
      rw [this] at hk; simp at hk; exact hne2 hk.symm
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. received .reset => i + 1 < length
    intro i x' m' hi hact
    have hlen := (List.getElem?_eq_some_iff.mp hi).1
    simp at hlen
    by_cases hlt : i < tr.length
    · rw [getElem?_snoc_two_lt hlt] at hi
      have := h1 i x' m' hi hact; simp; omega
    · have hi_cases : i = tr.length ∨ i = tr.length + 1 := by omega
      rcases hi_cases with rfl | rfl
      · simp
      · rw [List.getElem?_append_right (by omega)] at hi
        have : tr.length + 1 - tr.length = 1 := by omega
        rw [this] at hi; simp at hi
  · -- 2. closed finished/twDone
    intro i t c hi hc
    have hlt := hlt_of_ne hi (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_snoc_two_lt hlt] at hi
    have := h2 i t c hi hc; simp; omega
  · -- 3. received .process urgent report
    intro i x' m' hi hact
    have hlt : i < tr.length := by
      by_contra hge
      have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
      have hi_cases : i = tr.length ∨ i = tr.length + 1 := by omega
      rcases hi_cases with rfl | rfl
      · rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact absurd hact hne
      · rw [List.getElem?_append_right (by omega)] at hi
        have : tr.length + 1 - tr.length = 1 := by omega
        rw [this] at hi; simp at hi
    rw [getElem?_snoc_two_lt hlt] at hi
    dsimp only
    rw [take_snoc_two_le (Nat.le_of_lt hlt)]
    intro hest hfin uOff hu hlt_u hup
    obtain ⟨k, t, n, hik, hkr, hk, hn⟩ := h3 i x' m' hi hact hest hfin uOff hu hlt_u hup
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t, n, hik, by rw [reactionEnd_snoc_two tr x m t_rep r_rep hlt]; exact hkr,
      by rw [getElem?_snoc_two_lt hkl]; exact hk, hn⟩
  · -- 4. soft icmp
    intro i t e hi hs hinf hrep
    have hlt := hlt_of_ne hi (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_snoc_two_lt hlt] at hi
    rw [take_snoc_two_le (Nat.le_of_lt hlt)] at hinf hrep
    have := h4 i t e hi hs hinf hrep; simp; omega
  · -- 5. user close in start/synSent
    intro i t hi hlive hph
    have hlt := hlt_of_ne hi (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_snoc_two_lt hlt] at hi
    rw [take_snoc_two_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t hi hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · -- 6. R2 timerExpired
    intro i t hi y heo r2 hr2 hreach hpa
    have hlt := hlt_of_ne hi (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_snoc_two_lt hlt] at hi
    rw [take_snoc_two_le (Nat.le_of_lt hlt)] at heo hr2 hreach hpa
    have := h6 i t hi y heo r2 hr2 hreach hpa; simp; omega
  · -- 7. lossDetected
    intro i t y hi hnone
    have hlt := hlt_of_ne hi (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_snoc_two_lt hlt] at hi
    rw [take_snoc_two_le (Nat.le_of_lt hlt)] at hnone ⊢
    obtain ⟨k, t', c, hik, hkr, hk, hss⟩ := h7 i t y hi hnone
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_two tr x m t_rep r_rep hlt]; exact hkr,
      by rw [getElem?_snoc_two_lt hkl]; exact hk, hss⟩
  · -- 8. repairs
    intro i x' m' hi hrep
    have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
    by_cases hlt : i < tr.length
    · rw [getElem?_snoc_two_lt hlt] at hi
      rw [take_snoc_two_le (Nat.le_of_lt hlt)] at hrep
      obtain ⟨k, t, c, hik, hkr, hk, hcw⟩ := h8 i x' m' hi hrep
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
      exact ⟨k, t, c, hik, by rw [reactionEnd_snoc_two tr x m t_rep r_rep hlt]; exact hkr,
        by rw [getElem?_snoc_two_lt hkl]; exact hk, hcw⟩
    · have hi_cases : i = tr.length ∨ i = tr.length + 1 := by omega
      rcases hi_cases with rfl | rfl
      · rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; obtain ⟨rfl, rfl⟩ := hi
        rw [take_snoc_two_le (Nat.le_refl _), List.take_length] at hrep
        rw [(cong_observers_snoc_nonProcess a tr x m hne).2.2.2.2.1] at hrep; cases hrep
      · rw [List.getElem?_append_right (by omega)] at hi
        have : tr.length + 1 - tr.length = 1 := by omega
        rw [this] at hi; simp at hi
  · -- 9. lossDetected re-loss
    intro i t y hi
    have hlt := hlt_of_ne hi (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_snoc_two_lt hlt] at hi
    dsimp only; intro hcond
    rw [take_snoc_two_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkr, hk, hpc, h1', h2', h3', h4'⟩ := h9 i t y hi hcond
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_two tr x m t_rep r_rep hlt]; exact hkr,
      by rw [getElem?_snoc_two_lt hkl]; exact hk, hpc, h1', h2', h3', h4'⟩
  · -- 10. Karn RTT sample
    intro i j s n x' m' hij hi hj hss hso hout hsample
    have hlen := (List.getElem?_eq_some_iff.mp hj).1; simp at hlen
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_two_lt (by omega)] at hi
      rw [getElem?_snoc_two_lt hltj] at hj
      rw [take_snoc_two_le (by omega)] at hss
      rw [take_snoc_two_le (Nat.le_of_lt hltj)] at hso hout
      rw [take_snoc_two_le (by omega)] at hout
      have sampled := (rttSamplingPossible_append a tr [_, _] i j hltj).mp hsample
      obtain ⟨k, hik, hkr, t, r, hk⟩ := h10 i j s n x' m' hij hi hj hss hso hout sampled
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr j hltj)
      exact ⟨k, hik, by rw [reactionEnd_snoc_two tr x m t_rep r_rep hltj]; exact hkr,
        t, r, by rw [getElem?_snoc_two_lt hkl]; exact hk⟩
    · have hj_cases : j = tr.length ∨ j = tr.length + 1 := by omega
      rcases hj_cases with rfl | rfl
      · rw [List.getElem?_append_right (Nat.le_refl _)] at hj
        simp at hj; obtain ⟨rfl, rfl⟩ := hj
        rw [take_snoc_two_le (Nat.le_refl _), List.take_length] at hout
        have htake_1 : (tr ++ [Entry.received x m, Entry.report t_rep r_rep]).take (tr.length + 1) =
            tr ++ [Entry.received x m] := by
          have : tr ++ [Entry.received x m, Entry.report t_rep r_rep] =
              (tr ++ [Entry.received x m]) ++ [Entry.report t_rep r_rep] := by simp
          rw [this, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        rw [htake_1, proj_snoc_received, sndState_snoc_nonProcess a (proj tr) x hne] at hout
        obtain ⟨y, _, hout_y, hlt_y⟩ := hout
        exact False.elim (outstanding_lt32_una_false_rst _ y hflt hout_y hlt_y)
      · rw [List.getElem?_append_right (by omega)] at hj
        have : tr.length + 1 - tr.length = 1 := by omega
        rw [this] at hj; simp at hj
  · -- 11. userTimeout timerExpired
    intro i t hi hut
    have hlt := hlt_of_ne hi (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_snoc_two_lt hlt] at hi
    rw [take_snoc_two_le (Nat.le_of_lt hlt)] at hut
    have := h11 i t hi hut; simp; omega
  · -- 12. userTimeout closed
    intro i t hi hut
    have hlt := hlt_of_ne hi (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_snoc_two_lt hlt] at hi
    rw [take_snoc_two_le (Nat.le_of_lt hlt)] at hut
    obtain ⟨k, t', hk, hresp⟩ := h12 i t hi hut
    have hkl : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, t', by rw [getElem?_snoc_two_lt hkl]; exact hk, ?_⟩
    rcases hresp with h1' | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_two_of_le tr x m t_rep r_rep i k hkl]; exact h1')
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_two_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_two_of_le tr x m t_rep r_rep j i hlt]; exact hr1,
        by rw [inResponse_snoc_two_of_le tr x m t_rep r_rep j k hkl]; exact hr2⟩

theorem incReopens_snoc_last_reset {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Msg)} {last : Inc Msg} {x : Rx} {m : RecvMore}
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [last]))
    (hlk : Linked none ((init ++ [last]).map Inc.toConn))
    (hpl : PairsLinked (init ++ [last]))
    (hrst : x.d.action = .reset)
    (hvalid' : ∀ net, network last.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm last.agreed (last.proto ++ [.received x]))
    (htime_prev : ∀ prev ∈ init, ∀ e0, prev.proto.getLast? = some e0 → e0.time ≤ x.t) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]) := by
  have hne : x.d.action ≠ .process := by rw [hrst]; decide
  have hne_tl : x.d.action ≠ .toListen := by rw [hrst]; decide
  let last' : Inc Msg := { last with own := last.own ++ [.entry (.received x m)] }
  have hproto_eq : last'.proto = last.proto ++ [.received x] := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
      proj (entries (last.carried ++ last.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
  have hown_eq : proj (entries last'.own) = proj (entries last.own) ++ [.received x] := by
    show proj (entries (last.own ++ [.entry (.received x m)])) = _
    rw [entries_snoc_entry, proj_snoc_received]
  have hwalk : ∀ (before : Option (Conn Msg)) (xs : List (Inc Msg)),
      IncReopens cfgOf secret tolPpm (xs ++ [last]) →
      Linked before ((xs ++ [last]).map Inc.toConn) →
      PairsLinked (xs ++ [last]) →
      (∀ prev ∈ xs, ∀ e0, prev.proto.getLast? = some e0 → e0.time ≤ x.t) →
      IncReopens cfgOf secret tolPpm (xs ++ [last']) := by
    intro before xs
    induction xs generalizing before with
    | nil => intro _ _ _ _; trivial
    | cons a t ih =>
      intro hr hl hp ht
      cases t with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hr hl hp ⊢
        refine ⟨fun hs net hnet => ?_, trivial⟩
        have hpair_eq : last.pair = a.pair := by
          rcases hp.1 with h1 | ⟨h1 | h1, _⟩
          · exact h1
          · rw [hs] at h1; cases h1
          · rw [hs] at h1; cases h1
        obtain ⟨hv1, _, ⟨xr, yr, tail, hgl_a, hlast_p, ht_y, hbs_y, har_y⟩, hisn, _, hTie⟩ := hr.1 hs net hnet
        refine ⟨hv1, ?_, ⟨xr, yr, tail ++ [.received x], hgl_a, hlast_p, ?_, hbs_y, har_y⟩, ?_, ?_, hTie⟩
        · rw [hproto_eq]; exact hvalid' net (by rw [hpair_eq]; exact hnet)
        · rw [hproto_eq, ht_y]; simp
        · intro iss hiss
          rw [hproto_eq, sndState_snoc_nonProcess _ _ _ hne] at hiss
          exact hisn iss hiss
        · rintro (⟨z, hz, hztl⟩ | ⟨t0, hcl⟩)
          · rw [hproto_eq] at hz; simp at hz; subst hz
            exact absurd hztl hne_tl
          · rw [hproto_eq] at hcl; simp at hcl
      | cons b t' =>
        cases t' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hr hl hp ⊢
          refine ⟨fun hs net hnet => ?_, ?_⟩
          · obtain ⟨hv1, hv2, hhead, hisn, htl, hTie⟩ := hr.1 hs net hnet
            by_cases hres : last.start.isResumed = true
            · obtain ⟨r_flag, hr_eq⟩ : ∃ r, last.start = .resumed r := by
                cases hs0 : last.start <;> simp [Start.isResumed, hs0] at hres ⊢
              have hpair_ab : b.pair = a.pair := by
                rcases hp.1 with h1 | ⟨h1 | h1, _⟩
                · exact h1
                · rw [hs] at h1; cases h1
                · rw [hs] at h1; cases h1
              have hpair_bl : last.pair = b.pair := by
                rcases hp.2.1 with h1 | ⟨h1 | h1, _⟩
                · exact h1
                · rw [hr_eq] at h1; cases h1
                · rw [hr_eq] at h1; cases h1
              have hfol_l : Follows (some a.toConn) b.toConn last.toConn := hl.2.1
              have hcar_l : last.carried = resumeCarried a.log b.own ∧ last.agreed = a.agreed := by
                obtain ⟨_, _, hmatch⟩ := hfol_l
                rw [show last.toConn.start = .resumed r_flag from hr_eq] at hmatch
                obtain ⟨b0, hb0, hcar, hag, -⟩ := hmatch
                obtain rfl := Option.some.inj hb0
                exact ⟨hcar, hag⟩
              have hfol_b : Follows before a.toConn b.toConn := hl.1
              have ha_drop : proj (entries a.log.dropLast) = a.proto.dropLast := by
                obtain ⟨_, _, hmb⟩ := hfol_b
                rw [show b.toConn.start = .reopened from hs] at hmb
                obtain ⟨xr, _, mr, hgl_a, _⟩ := hmb
                have hne_a : a.log ≠ [] := by intro h0; rw [h0] at hgl_a; simp at hgl_a
                have hsp : a.log = a.log.dropLast ++ [.entry (.received xr mr)] := by
                  have h1 := List.dropLast_append_getLast hne_a
                  have h2 := List.getLast?_eq_some_getLast hne_a
                  rw [hgl_a] at h2
                  have hlast_eq := Option.some.inj h2
                  rw [hlast_eq]; exact h1.symm
                have hp_sp : a.proto = proj (entries a.log.dropLast) ++ [.received xr] := by
                  show proj (entries a.log) = _
                  conv_lhs => rw [hsp, entries_snoc_entry, proj_snoc_received]
                rw [hp_sp, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
              have hres_eq : proj (entries (resumedOwn [last'.toConn])) = proj (entries last.own) ++ [.received x] := by
                simp only [resumedOwn, show last'.toConn.start.isResumed = true from hres, ↓reduceIte]
                exact hown_eq
              simp only [List.map_cons, List.map_nil]
              rw [hres_eq]
              refine ⟨hv1, hv2, hhead, hisn, fun hzb => ⟨?_, ?_⟩, hTie⟩
              · have htot : a.proto.dropLast ++ (proj (entries last.own) ++ [.received x]) = last.proto ++ [.received x] := by
                  have carriedProjection : proj (entries last.carried) = a.proto.dropLast := by
                    rw [hcar_l.1, resumeCarried_proj, ha_drop]
                  rw [← List.append_assoc, ← carriedProjection]
                  show proj (entries last.carried) ++ proj (entries last.own) ++ [.received x] =
                    proj (entries (last.carried ++ last.own)) ++ [.received x]
                  rw [entries_append, proj_append]
                rw [htot, ← hcar_l.2]
                exact hvalid' net (by rw [hpair_bl, hpair_ab]; exact hnet)
              · intro last_b hglb e he
                rcases List.mem_append.mp he with he | he
                · have hres0 : proj (entries (resumedOwn [last.toConn])) = proj (entries last.own) := by
                    simp only [resumedOwn, show last.toConn.start.isResumed = true from hres, ↓reduceIte]
                  exact (htl hzb).2 last_b hglb e (by simp only [List.map_cons, List.map_nil, hres0]; exact he)
                · simp only [List.mem_singleton] at he; subst he
                  exact ht b (by simp) last_b hglb
            · have hres_eq : resumedOwn [last'.toConn] = resumedOwn [last.toConn] := by
                simp [resumedOwn, show last'.toConn.start.isResumed = false from Bool.eq_false_iff.mpr hres,
                  show last.toConn.start.isResumed = false from Bool.eq_false_iff.mpr hres]
              simp only [List.map_cons, List.map_nil]
              rw [hres_eq]; exact hr.1 hs net hnet
          · exact ih (some a.toConn) hr.2 hl.2 hp.2 (fun prev hprev => ht prev (List.mem_cons_of_mem _ hprev))
        | cons c t'' =>
          simp only [List.cons_append] at hr hl hp ⊢
          refine ⟨hr.1, ih (some a.toConn) hr.2 hl.2 hp.2 (fun prev hprev => ht prev (List.mem_cons_of_mem _ hprev))⟩
  exact hwalk none init hreop hlk hpl htime_prev

end TcpLayerTopDataArriveRst
