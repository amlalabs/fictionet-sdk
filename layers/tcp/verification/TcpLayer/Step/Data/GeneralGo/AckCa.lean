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
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Scoreboard

/-! # Congestion-avoidance growth before an ACK (`TcpLayerTopDataGeneralGoAckCa`)

`TcpLayerTopDataProcBurst.proc_rx_react_burst_ok` takes, for the `.received`
entry of an ACK, the RFC 5681 §3.1 bound on congestion-avoidance growth since
each segment the ACK newly acknowledges (`hca_rx`): the cwnd increments
recorded after the segment, in congestion avoidance with Reno, sum to at most
one SMSS. `RowMatchesInc.cong_sync` carries the same sum (counting increments
at `ssthresh ≤ cwnd`, a larger sum) for every segment still outstanding
across recovery states.

`hca_rx_of_cong_sync`: on a synchronized row, the bound
holds for every segment occupying an outstanding position, whatever the ACK.
-/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoAckSeq

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckCa

private theorem sum_map_le {l : List Nat} {f g : Nat → Nat} (h : ∀ k ∈ l, f k ≤ g k) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

/-- One term of the sum: counting increments at `ssthresh < cwnd` gives at
most what counting them at `ssthresh ≤ cwnd` gives. -/
private theorem ca_term_mono (o : Option (Entry Msg)) (q : Option CongestionVars) (b1 b2 : Bool) :
    (match o, q with
     | some (.congestion _ c), some pc =>
       if b1 = false ∧ pc.ssthresh < pc.cwnd ∧ b2 = true then c.cwnd - pc.cwnd else 0
     | _, _ => 0) ≤
    (match o, q with
     | some (.congestion _ c), some pc =>
       if b1 = false ∧ pc.ssthresh ≤ pc.cwnd ∧ b2 = true then c.cwnd - pc.cwnd else 0
     | _, _ => 0) := by
  cases o with
  | none => exact Nat.le_refl 0
  | some e =>
    cases q with
    | none => cases e <;> exact Nat.le_refl 0
    | some pc =>
      cases e with
      | congestion t c =>
        show (if b1 = false ∧ pc.ssthresh < pc.cwnd ∧ b2 = true then c.cwnd - pc.cwnd else 0) ≤
          (if b1 = false ∧ pc.ssthresh ≤ pc.cwnd ∧ b2 = true then c.cwnd - pc.cwnd else 0)
        split
        · rename_i h1
          split
          · exact Nat.le_refl _
          · rename_i h2
            exact absurd ⟨h1.1, Nat.le_of_lt h1.2.1, h1.2.2⟩ h2
        · exact Nat.zero_le _
      | _ => exact Nat.le_refl 0

/-- `hca_rx` of `proc_rx_react_burst_ok` for any arrival `x`, on a row with
its SYN sent and synchronized (`established`). -/
theorem hca_rx_of_cong_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    (hsyn : row.send.iss.val < row.send.max.val)
    (hle : row.send.una.val ≤ row.send.max.val)
    (hspan : row.send.max.val - row.send.una.val < 4294967296) (x : Rx) :
    let tr := entries inc.log
    let a := inc.agreed
    ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
      (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
        match tr[k]?, congestionNow (tr.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧
            caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1) := by
  intro tr a i s n hi hs hss hy
  obtain ⟨y, hocc, hstay, -⟩ := hy
  obtain ⟨-, huna, hnxt⟩ := snd_una_nxt hm hft hsyn
  have hout' : outstanding (sndState inc.agreed inc.proto) y = true := by
    have h := hstay tr.length hi (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_refl _)] at h
  obtain ⟨yN, h1, h2, hyN⟩ := outstanding_nat _ _ _ y huna hnxt hle hspan hout'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hca, -⟩ := hm.cong_sync hft hest
  have hocc' : occupies s.seg (UInt32.ofNat yN) = true := by rw [hyN]; exact hocc
  have hcs := hca i s n hi hs hss yN h1 h2 hocc' (by rw [hyN]; exact hstay)
  simp only [] at hcs
  have hfilt : (List.range tr.length).filter (fun k => decide (i < k)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr
    intro k hk
    have hk' := List.mem_range.mp hk
    apply decide_eq_decide.mpr
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1
  have hle_sum := sum_map_le (l := (List.range tr.length).filter (fun k => decide (i < k)))
    (f := fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧
          caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
      | _, _ => 0)
    (g := fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
          caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
      | _, _ => 0)
    (fun k _ => ca_term_mono _ _ _ _)
  rw [hfilt] at hle_sum
  by_cases hre : row.congestion.round_end.val ≤ yN
  · rw [hfilt]
    exact Nat.le_trans (Nat.le_trans hle_sum (Nat.le_of_eq (hcs.1 hre))) (Nat.zero_le _)
  · rw [hfilt]
    exact Nat.le_trans hle_sum (hcs.2 (by omega))

end TcpLayerTopDataGeneralGoAckCa
