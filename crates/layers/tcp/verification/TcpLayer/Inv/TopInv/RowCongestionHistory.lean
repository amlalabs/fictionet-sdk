import RfcFormTcpReading
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-- The episode `ep`'s rounds against the native count `sent` and budget
`budget`: from every send of the episode that still occupies a position in
`[una, max)` and whose round is open, the counted sends are at most both.
The episode is identified by its trace position, not by its record: the
send is in the episode running at the log's end exactly when an episode
runs at every prefix from the send on (a timeout can end an episode and a
later loss reopen one with an identical record). -/
def RoundSync (a : Agreed) (tr : List (Entry Msg)) (ep : LossEpisode)
    (una max sent budget : Nat) : Prop :=
  ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (lossEpisode a (tr.take i)).1 = some ep →
    (∀ k, i ≤ k → k ≤ tr.length → (lossEpisode a (tr.take k)).1.isSome = true) →
    (∃ y : Nat, una ≤ y ∧ y < max ∧ occupies s.seg (UInt32.ofNat y) = true) →
    RoundOpen a tr i → roundCount a tr i ≤ sent ∧ roundCount a tr i ≤ budget

section RoundAppend

variable {a : Agreed} {tr es : List (Entry Msg)}

theorem RoundOpen.of_append {i : Nat} (h : RoundOpen a (tr ++ es) i) : RoundOpen a tr i := by
  intro j hij hj
  rw [← roundEnds_append_lt (es := es) hj]
  exact h j hij (by rw [List.length_append]; omega)

/-- The rounds across entries that send nothing, with SND.UNA not lowered, SND.MAX
not raised, and the count and budget not lowered. -/
theorem RoundSync.append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {ep : LossEpisode}
    {una una' max max' sent sent' budget budget' : Nat}
    (h : RoundSync a tr ep una max sent budget) (hu : una ≤ una') (hm : max' ≤ max)
    (hs : sent ≤ sent') (hb : budget ≤ budget') :
    RoundSync a (tr ++ es) ep una' max' sent' budget' := by
  intro i s n hi hget hss hep hcont hocc hopen
  have hit : i < tr.length := by
    by_contra hn
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
    exact hes _ (List.mem_of_getElem? hget) s n rfl
  rw [List.getElem?_append_left hit] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hit)] at hss hep
  obtain ⟨y, hy1, hy2, hy3⟩ := hocc
  obtain ⟨c1, c2⟩ := h i s n hit hget hss hep (RoundSync.cont_of_append hcont)
    ⟨y, by omega, by omega, hy3⟩ hopen.of_append
  rw [roundCount_append hes]
  exact ⟨by omega, by omega⟩

/-- The rounds when every round from a send of the old log has ended in the new
one: nothing is open, for any count and budget. -/
theorem RoundSync.ended {tr' : List (Entry Msg)} {ep : LossEpisode}
    {una max sent budget : Nat}
    (hold : ∀ i s n, i < tr'.length → tr'[i]? = some (.sent s n) → i < tr.length ∧
      ∃ j, i < j ∧ j < tr'.length ∧ roundEnds a tr' i j = true) :
    RoundSync a tr' ep una max sent budget := by
  intro i s n hi hget _ _ _ _ hopen
  obtain ⟨-, j, hij, hj, hend⟩ := hold i s n hi hget
  rw [hopen j hij hj] at hend
  cases hend

/-- The round conjuncts of `cong_sync`'s episode part across entries that send
nothing, with the count and the round's last send kept, SND.UNA not lowered,
SND.MAX kept and the budget not lowered. -/
theorem round_part_append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {ep : LossEpisode}
    {una una' max max' sent sent' budget budget' lastSeq : Nat}
    (h1 : sent > 0 → lastSeq < max ∧ RoundLast a tr lastSeq)
    (h2 : RoundSync a tr ep una max sent budget)
    (hu : una ≤ una') (hm : max' = max) (hs : sent' = sent) (hb : budget ≤ budget') :
    (sent' > 0 → lastSeq < max' ∧ RoundLast a (tr ++ es) lastSeq) ∧
      RoundSync a (tr ++ es) ep una' max' sent' budget' := by
  subst hm hs
  exact ⟨fun hpos => ⟨(h1 hpos).1, (h1 hpos).2.append hes⟩,
    h2.append hes hu (Nat.le_refl _) (Nat.le_refl _) hb⟩

/-- The round conjuncts after a processed ACK of new data, or any processed ACK
with SACK: every round from the old log ends at it, and the count either is
kept or ends the round (zero). -/
theorem round_part_at_arrival {x : Rx} {m : RecvMore} {rest : List (Entry Msg)}
    (hrest : ∀ e ∈ rest, ∀ s n, e ≠ .sent s n) {ep : LossEpisode}
    {una' max max' sent sent' budget' lastSeq : Nat}
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hend : sackAgreed (proj tr) = true ∨ acksNew a (proj tr) x = true)
    (h1 : sent > 0 → lastSeq < max ∧ RoundLast a tr lastSeq)
    (hm : max' = max) (hs : sent' = sent ∨ sent' = 0) :
    (sent' > 0 → lastSeq < max' ∧ RoundLast a (tr ++ Entry.received x m :: rest) lastSeq) ∧
      RoundSync a (tr ++ Entry.received x m :: rest) ep una' max' sent' budget' := by
  have hes : ∀ e ∈ Entry.received x m :: rest, ∀ s n, e ≠ .sent s n := by
    intro e he s n
    rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · exact hrest e he s n
  subst hm
  refine ⟨fun hpos => ?_, RoundSync.ended (tr := tr) fun i s n hi hget => ?_⟩
  · have hpos' : sent > 0 := by rcases hs with hs | hs <;> omega
    exact ⟨(h1 hpos').1, (h1 hpos').2.append hes⟩
  · have hit : i < tr.length := by
      by_contra hn
      rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
      exact hes _ (List.mem_of_getElem? hget) s n rfl
    exact ⟨hit, tr.length, hit, by simp, roundEnds_at_arrival i hact hack hend⟩

end RoundAppend

/-- The congestion avoidance budget over outstanding segments: a logged send
counts for position `y` only while `y` stayed outstanding from that send to
now (a 32-bit position sent 2^32 octets ago names a different octet). -/
def rowAvoidanceHistory {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
    let tr := entries inc.log
    ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend inc.agreed (proj (tr.take i)) s.seg = true →
      ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true →
        (∀ k, i < k → k ≤ tr.length →
          outstanding (sndState inc.agreed (proj (tr.take k))) (UInt32.ofNat y) = true) →
        let caSum := (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map
          fun k => match tr[k]?, congestionNow (tr.take k) with
            | some (.congestion _ c), some pc =>
              if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                 caGrowth inc.agreed (tr.take k) = true
              then c.cwnd - pc.cwnd else 0
            | _, _ => 0).sum
        (row.congestion.round_end.val ≤ y → caSum = 0) ∧
        (y < row.congestion.round_end.val → caSum ≤ maxSmssInRange tr i (tr.length - 1))

/-- The growth budget after a repair (RFC 5681 section 4.3: after the repair,
congestion avoidance), over outstanding segments sent after it: while no loss,
timeout or restart after idle follows the repair and no record after its
reaction burst lowers cwnd, ssthresh is at most cwnd outside TIME-WAIT, and the cwnd growth recorded since a later
send is zero at or past `round_end` and at most the largest SMSS since the
send before it. -/
def rowRepairHistory {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  let tr := entries inc.log
  ∀ i x0 m0, i < tr.length → tr[i]? = some (.received x0 m0) →
    repairs inc.agreed (tr.take i) x0 = true →
    (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (row.state ≠ .TimeWait → row.congestion.ssthresh.val ≤ row.congestion.cwnd.val) ∧
    ∀ i' s n, i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
      streamSend inc.agreed (proj (tr.take i')) s.seg = true →
      ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true →
        (∀ k, i' < k → k ≤ tr.length →
          outstanding (sndState inc.agreed (proj (tr.take k))) (UInt32.ofNat y) = true) →
        let gSum := (((List.range tr.length).filter (fun k => i' < k ∧ k ≤ tr.length - 1)).map
          fun k => match tr[k]?, congestionNow (tr.take k) with
            | some (.congestion _ c), some pc =>
              if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
            | _, _ => 0).sum
        (row.congestion.round_end.val ≤ y → gSum = 0) ∧
        (y < row.congestion.round_end.val → gSum ≤ maxSmssInRange tr i' (tr.length - 1))

/-- The row invariant and the frame read the same congestion history. -/
def rowCongestionHistory {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  rowPreviousLoss row inc ∧ rowAvoidanceHistory row inc ∧ rowRepairHistory row inc

/-- After a timer expiry with no receive after it, no repair before it has an
expiry-free tail, so `rowRepairHistory` holds of any row. -/
theorem rowRepairHistory_after_timer {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (tr es : List (Entry Msg)) (t : Nat)
    (hlog : entries inc.log = tr ++ Entry.timerExpired t :: es)
    (hes : ∀ e ∈ es, ∀ x m, e ≠ .received x m) :
    rowRepairHistory c inc := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog]
  intro i x0 m0 hi hget _ hprem
  have hiL : i < tr.length := by
    by_contra hge
    rcases Nat.lt_or_ge tr.length i with hlt | hle
    · obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + 1 + j := ⟨i - tr.length - 1, by omega⟩
      rw [List.getElem?_append_right (by omega),
        show tr.length + 1 + j - tr.length = j + 1 by omega, List.getElem?_cons_succ] at hget
      exact absurd rfl (hes _ (List.mem_of_getElem? hget) x0 m0)
    · rw [show i = tr.length by omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] at hget
      cases hget
  exact (hprem tr.length hiL (by simp) (.timerExpired t)
    (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)).elim

/-- A log entry that ends the premise of `rowRepairHistory` for every repair
before it: a loss detection or a timer expiry. -/
theorem rowRepairHistory_of_kill {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (k : Nat) (e : Entry Msg) (hk : (entries inc.log)[k]? = some e)
    (hkill : (∃ t y, e = .lossDetected t y) ∨ ∃ t, e = .timerExpired t)
    (hnorep : ∀ i x m, k < i → (entries inc.log)[i]? = some (.received x m) →
      repairs inc.agreed ((entries inc.log).take i) x = false) :
    rowRepairHistory c inc := by
  unfold rowRepairHistory
  dsimp only
  intro i x0 m0 hi hget hrep hprem
  rcases Nat.lt_trichotomy i k with hlt | heq | hgt
  · have hkL : k < (entries inc.log).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
    rcases hkill with ⟨t, y, rfl⟩ | ⟨t, rfl⟩
    · exact (hprem k hlt hkL _ hk).elim
    · exact (hprem k hlt hkL _ hk).elim
  · subst heq; rw [hget] at hk
    rcases hkill with ⟨t, y, rfl⟩ | ⟨t, rfl⟩ <;> cases hk
  · rw [hnorep i x0 m0 hgt hget] at hrep; cases hrep

/-- While a loss episode runs, every repair in the log is followed by a loss
detection, so `rowRepairHistory` holds of any row after entries that make no
repair. -/
theorem rowRepairHistory_in_episode {Bf Rn : Type} {c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (es : List (Entry Msg))
    (hlog : entries inc'.log = entries inc.log ++ es) (hag : inc'.agreed = inc.agreed)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hnoRepair : ∀ j x m, es[j]? = some (.received x m) →
      repairs inc.agreed ((entries inc.log ++ es).take ((entries inc.log).length + j)) x = false) :
    rowRepairHistory c' inc' := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog, hag]
  set tr := entries inc.log with htr
  intro i x0 m0 hi hget hrep hprem
  have hiL : i < tr.length := by
    by_contra hge
    obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + j := ⟨i - tr.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega] at hget
    rw [hnoRepair j x0 m0 hget] at hrep
    cases hrep
  rw [List.getElem?_append_left hiL] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep
  obtain ⟨k, t, y, hik, hk⟩ := lossDetected_after_repair inc.agreed tr i x0 m0 hget hrep hep
  have hkL : k < tr.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
  exact (hprem k hik (by rw [List.length_append]; omega) (.lossDetected t y)
    (by rw [List.getElem?_append_left hkL]; exact hk)).elim

/-- A record after the old log that lowers cwnd ends the premise of
`rowRepairHistory` for every repair in the old log (the receive or ICMP entry
before it is not a reaction), so `rowRepairHistory` holds of any row after
entries that make no repair. -/
theorem rowRepairHistory_of_cut {Bf Rn : Type} {c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (es : List (Entry Msg))
    (hlog : entries inc'.log = entries inc.log ++ es) (hag : inc'.agreed = inc.agreed)
    (e0 : Entry Msg) (he0 : es[0]? = some e0) (hr0 : e0.isReaction = false)
    (j : Nat) (t : Nat) (cv pc : CongestionVars) (hj : es[j]? = some (.congestion t cv))
    (hpc : congestionNow ((entries inc.log ++ es).take ((entries inc.log).length + j)) = some pc)
    (hlt : cv.cwnd < pc.cwnd)
    (hnoRepair : ∀ j x m, es[j]? = some (.received x m) →
      repairs inc.agreed ((entries inc.log ++ es).take ((entries inc.log).length + j)) x = false) :
    rowRepairHistory c' inc' := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog, hag]
  set tr := entries inc.log with htr
  intro i x0 m0 hi hget hrep hprem
  have hiL : i < tr.length := by
    by_contra hge
    obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + j := ⟨i - tr.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega] at hget
    rw [hnoRepair j x0 m0 hget] at hrep
    cases hrep
  have hjL : j < es.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  have hre : reactionEnd (tr ++ es) i ≤ tr.length := by
    unfold reactionEnd
    dsimp only
    have hget0 : ((tr ++ es).drop (i + 1))[tr.length - (i + 1)]? = some e0 := by
      rw [List.getElem?_drop, show i + 1 + (tr.length - (i + 1)) = tr.length by omega,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact he0
    have := repairHist_takeWhile_le Entry.isReaction _ _ _ hget0 hr0
    omega
  have h := hprem (tr.length + j) (by omega) (by rw [List.length_append]; omega)
    (.congestion t cv)
    (by rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega]
        exact hj)
  have := h (by omega) pc hpc
  omega

/-- `rowRepairHistory` across entries appended after the old log that make no
repair and record no cwnd growth, with ssthresh not raised, cwnd not lowered, `round_end` kept or moved to SND.MAX,
SND.UNA not lowered, SND.MAX not raised, and TIME-WAIT not left. -/
theorem rowRepairHistory_append {Bf Rn : Type} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (es : List (Entry Msg)) (hold : rowRepairHistory c inc)
    (hlog : entries inc'.log = entries inc.log ++ es) (hag : inc'.agreed = inc.agreed)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcw : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val)
    (hre : c'.congestion.round_end.val = c.congestion.round_end.val ∨
      c'.congestion.round_end.val = c.send.max.val)
    (huna : c.send.una.val ≤ c'.send.una.val) (hmax : c'.send.max.val ≤ c.send.max.val)
    (hst : c'.state ≠ .TimeWait → c.state ≠ .TimeWait)
    (hnoRepair : ∀ j x m, es[j]? = some (.received x m) →
      repairs inc.agreed ((entries inc.log ++ es).take ((entries inc.log).length + j)) x = false)
    (hnoGrow : ∀ j t cv pc, es[j]? = some (.congestion t cv) →
      congestionNow ((entries inc.log ++ es).take ((entries inc.log).length + j)) = some pc →
      cv.cwnd ≤ pc.cwnd) :
    rowRepairHistory c' inc' := by
  unfold rowRepairHistory at hold ⊢
  dsimp only at hold ⊢
  rw [hlog, hag]
  set tr := entries inc.log with htr
  intro i x0 m0 hi hget hrep hprem
  -- the repair is one of the old log's receives
  have hiL : i < tr.length := by
    by_contra hge
    obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + j := ⟨i - tr.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega] at hget
    rw [hnoRepair j x0 m0 hget] at hrep
    cases hrep
  have hget' : tr[i]? = some (.received x0 m0) := by
    rw [List.getElem?_append_left hiL] at hget; exact hget
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [List.length_append]; omega) e'
      (by rw [List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨hssOld, hsum⟩ := hold i x0 m0 hiL hget' hrep' hprem'
  refine ⟨fun h => by have := hssOld (hst h); omega, ?_⟩
  intro i' s n hii' hi' hget2 hstream y hy1 hy2 hocc hstay
  -- the appended terms are zero
  have hz : ∀ k, tr.length ≤ k → k < tr.length + es.length →
      (match (tr ++ es)[k]?, congestionNow ((tr ++ es).take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn ((tr ++ es).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0) = 0 := by
    intro k hk1 hk2
    obtain ⟨j, rfl⟩ : ∃ j, k = tr.length + j := ⟨k - tr.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show tr.length + j - tr.length = j by omega]
    cases hj : es[j]? with
    | none => rfl
    | some e =>
      cases e with
      | congestion t cv =>
        cases hpc : congestionNow ((tr ++ es).take (tr.length + j)) with
        | none => rfl
        | some pc =>
          dsimp only
          rw [Nat.sub_eq_zero_of_le (hnoGrow j t cv pc hj hpc)]
          split <;> rfl
      | _ => rfl
  have hlenA : (tr ++ es).length = tr.length + es.length := List.length_append
  by_cases hi'L : i' < tr.length
  · have hget2' : tr[i']? = some (.sent s n) := by
      rw [List.getElem?_append_left hi'L] at hget2; exact hget2
    have hstream' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
      rw [List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hstream; exact hstream
    obtain ⟨o1, o2⟩ := hsum i' s n hii' hi'L hget2' hstream' y (by omega) (by omega) hocc (stay_of_prefix (by simp) hstay)
    have heq := repairHist_sum_append tr.length es.length i' _ _
      (fun k hk => by
        show (match (tr ++ es)[k]?, congestionNow ((tr ++ es).take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn ((tr ++ es).take k) = false then c.cwnd - pc.cwnd else 0
          | _, _ => 0) = (match tr[k]?, congestionNow (tr.take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
          | _, _ => 0)
        rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)])
      hz
    have hM := repairHist_maxSmss_append tr es i'
    rw [hlenA] at hM
    rw [hlenA, heq]
    rcases hre with hre | hre
    · rw [hre]
      exact ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
    · rw [hre]
      refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      by_cases hr : c.congestion.round_end.val ≤ y
      · rw [o1 hr]; exact Nat.zero_le _
      · exact Nat.le_trans (o2 (by omega)) hM
  · rw [hlenA, repairHist_sum_append tr.length es.length i' _ _ (fun _ _ => rfl) hz]
    have hnil : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) = [] :=
      List.filter_eq_nil_iff.mpr (fun k hk => by
        rw [List.mem_range] at hk; simp only [decide_eq_true_eq]; omega)
    rw [hnil]
    exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩

/-- `UnackedRxLe` after an arrival `x` followed by events other than arrivals: the new row's
RCV.NXT is the protocol's (`hrs`) and its right edge is less than half a cycle past it
(`hwin`); out of SYN-SENT before, the Agreed stays, RCV.NXT does not move back and the right
edge does not move forward (`hold`). -/
theorem unackedRxLe_arrival {st st' : conn.State} {nx nx' ed ed' : Nat} {a a' : Agreed}
    {p p' : List TcpProtoSpec.Event} (h : UnackedRxLe st nx ed a p)
    (hft0 : HasFourTuple st' → HasFourTuple st) (hss : st' = .SynSent → st = .SynSent)
    (hold : st ≠ .SynSent → a' = a ∧ nx ≤ nx' ∧ ed' ≤ ed)
    (x : TcpProtoSpec.Rx) (Y : List TcpProtoSpec.Event) (hp : p' = p ++ [.received x] ++ Y)
    (hY : ∀ r, TcpProtoSpec.Event.received r ∈ Y → False)
    (hxq : st' = .SynSent → x.taken = false)
    (hrs : HasFourTuple st' → x.taken = true → ∃ rs,
      TcpProtoSpec.receiveState a' (p ++ [.received x] ++ Y) = some rs ∧ rs.next = UInt32.ofNat nx')
    (hwin : HasFourTuple st' → ed' < nx' + 2 ^ 31) :
    UnackedRxLe st' nx' ed' a' p' := by
  have hp' : p' = p ++ ([.received x] ++ Y) := by rw [hp, List.append_assoc]
  rw [hp']
  refine unackedRxLe_append h hft0 hss hold (fun hs r hr => ?_) ?_
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_singleton, TcpProtoSpec.Event.received.injEq] at hr
      subst hr
      exact hxq hs
    · exact (hY r hr).elim
  · intro hft j rx q _ hx hn hra _
    cases j with
    | zero =>
      simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq,
        TcpProtoSpec.Event.received.injEq] at hx
      subst hx
      have htake : (p ++ ([TcpProtoSpec.Event.received x] ++ Y)).take (p.length + 0) = p := by
        simp
      rw [htake] at hn hra
      obtain ⟨rs, hrs1, hrs2⟩ := hrs hft (needsAck_taken hn)
      have hmap := receiveState_next_append_nonrx a' (p ++ [.received x]) Y hY
      rw [hrs1, receiveState_snoc_inv] at hmap
      simp only [TcpProtoSpec.receiveStep, hra, Option.map_some] at hmap
      refine ⟨nx', ?_, Nat.le_refl _, hwin hft⟩
      rw [← hrs2]
      exact (Option.some.inj hmap).symm
    | succ j =>
      simp only [List.singleton_append, List.getElem?_cons_succ] at hx
      exact (hY rx (List.mem_of_getElem? hx)).elim

end TcpLayerTopInv
