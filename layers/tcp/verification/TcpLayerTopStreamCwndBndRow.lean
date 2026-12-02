import TcpLayerTopRowRecovery
import TcpLayerTopRowReads

/-! # TcpLayerTopStreamCwndBndRow: the row facts `row_cwndBnd_new` reads at the emit

`row_cwndBnd_new` takes four facts of the row a stream send is planned on:

* `floor_of_row`: outside fast recovery cwnd is at least one SMSS (`CwndFloor`);
* `pos_of_row`: cwnd is not zero outside fast recovery (`CwndFloor`, `MssPos`) or with nothing
  outstanding (fast recovery with SND.UNA = SND.MAX contradicts `FastUnaLe` and the NewReno
  recovery end of `RowRecovery.newreno_sync`), once our SYN is sent;
* `hlt_of_row`: a Limited Transmit credit only while Limited Transmit is allowed
  (`RowRecovery.lt_credit`), outside TIME-WAIT on an established connection;
* `hiw_of_row`: the initial window's segment count (RFC 5681 section 3.1) from
  `RowRecovery.iw_count` and the native planner's count (`sendable_counted`): the spec counts
  the sends of new text since ESTABLISHED other than Limited Transmit sends, at most
  `iwSends`, which counts them all, at most the native `iw_sent`, below the native count, which
  is one segment after a lost SYN or SYN,ACK and the initial window's otherwise.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopStreamCwndBndRow

variable {Bf Rn : Type}

/-- `floor`: a resend owed outside fast recovery has cwnd >= SMSS. -/
theorem floor_of_row {row : conn.Conn Bf Rn}
    (cf : TcpLayerTopRowReads.CwndFloor row) (four : HasFourTuple row.state) :
    row.congestion.recovery ≠ .Fast → row.incarnation.resend ≠ .No →
      row.congestion.mss.val ≤ row.congestion.cwnd.val :=
  fun hF _ => (cf four).2.1 (Or.inl hF)

/-- `pos`: cwnd is not zero outside fast recovery or with nothing outstanding. -/
theorem pos_of_row {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (cf : TcpLayerTopRowReads.CwndFloor row) (mp : TcpLayerTopRowReads.MssPos row)
    (fu : TcpLayerTopRowReads.FastUnaLe row) (rr : TcpLayerTopRowRecovery.RowRecovery row inc)
    (four : HasFourTuple row.state) (sent : row.send.iss.val < row.send.max.val) :
    row.congestion.recovery ≠ .Fast ∨ row.send.max = row.send.una →
      0 < row.congestion.cwnd.val := by
  intro h
  by_cases hF : row.congestion.recovery = .Fast
  · rcases h with h | idle
    · exact absurd hF h
    · exfalso
      have iv : row.send.max.val = row.send.una.val := congrArg UScalar.val idle
      have le := fu four hF
      obtain ⟨some_, none_⟩ := rr.newreno_sync four sent
      cases e : newRenoRecoveryEnd inc.agreed (entries inc.log) with
      | none => have := none_ e; omega
      | some v =>
        obtain ⟨-, -, h3⟩ := some_ v e
        rcases h3 with h3 | ⟨-, -, nf⟩
        · omega
        · exact nf hF
  · have := (cf four).2.1 (Or.inl hF)
    have := mp four
    omega

/-- `hlt`: a Limited Transmit credit only while Limited Transmit is allowed. -/
theorem hlt_of_row {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (lt : TcpLayerTopRowIwCount.LtCredit row inc) (four : HasFourTuple row.state)
    (ntw : row.state ≠ .TimeWait) (est : established inc.agreed inc.proto = true) :
    row.send_cold.limited_credit ≠ 0#u8 →
      limitedTransmitAllowed inc.agreed (entries inc.log) = true :=
  lt four ntw est

/-- The spec's count leaves out the Limited Transmit sends `iwSends` counts. -/
theorem specCount_le_iwSends (a : Agreed) (tr : List (Entry Msg)) :
    ((prefixes tr).filter fun q => match q.2 with
      | .sent t _ => established a (proj q.1) && streamSend a (proj q.1) t.seg &&
          0 < newOctets a (proj q.1) t.seg && !limitedTransmitSend a q.1 t.seg
      | _ => false).length ≤ TcpLayerTopRowIwCount.iwSends a tr := by
  unfold TcpLayerTopRowIwCount.iwSends
  apply List.Sublist.length_le
  apply List.monotone_filter_right
  intro q hq
  rcases q with ⟨pre, e⟩
  cases e <;> simp_all

theorem one_le_initialWindowSegments (m : Nat) : 1 ≤ initialWindowSegments m := by
  unfold initialWindowSegments
  split_ifs <;> omega

/-- `hiw` from `RowRecovery.iw_count` and new text queued past SND.MAX. A normal new text
send finds `iw_sent` below the native cap. A persist send can instead use a log with no prior
sends of new text. -/
theorem hiw_of_row {row : conn.Conn Bf Rn} {inc : Inc Msg} {x : Tx}
    (iw : TcpLayerTopRowIwCount.IwCount row inc) (four : HasFourTuple row.state)
    (ntw : row.state ≠ .TimeWait) (est : established inc.agreed inc.proto = true)
    (smss : ∀ c, congestionNow (entries inc.log) = some c → c.smss = row.congestion.mss.val)
    (fastEp : row.congestion.recovery = .Fast →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (queued : 0 < newOctets inc.agreed inc.proto x.seg →
      row.send.fin = .None ∨ row.send.max.val < textStart row + row.send_buffer.len.val)
    (cap : (row.cold_mask.val &&& conn.COLD_IW.val) ≠ 0 →
      row.send.una.val = row.send.iss.val + 1 → row.congestion.recovery ≠ .Fast →
      0 < newOctets inc.agreed inc.proto x.seg →
      limitedTransmitSend inc.agreed (entries inc.log) x.seg = false →
      TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) = 0 ∨
      row.send_cold.iw_sent.val <
        (if row.congestion.cwnd.val ≤ row.congestion.mss.val ∧ row.congestion.recovery ≠ .Timeout
         then 1 else initialWindowSegments row.congestion.mss.val)) :
    ∀ c, congestionNow (entries inc.log) = some c →
      firstDataAcked inc.agreed inc.proto = false → recoveryEntered inc.agreed (entries inc.log) = false →
      0 < newOctets inc.agreed inc.proto x.seg →
      limitedTransmitSend inc.agreed (entries inc.log) x.seg = false →
      let iwSegs := if synLost inc.proto then 1 else initialWindowSegments c.smss
      (((prefixes (entries inc.log)).filter fun q => match q.2 with
        | .sent t _ => established inc.agreed (proj q.1) && streamSend inc.agreed (proj q.1) t.seg &&
            0 < newOctets inc.agreed (proj q.1) t.seg && !limitedTransmitSend inc.agreed q.1 t.seg
        | _ => false).length) < iwSegs := by
  intro c hc fda re hnew hnlt
  have notFast : row.congestion.recovery ≠ .Fast := by
    intro hF
    have hr := recoveryEntered_of_lossEpisode inc.agreed (entries inc.log) est (fastEp hF)
    rw [re] at hr; cases hr
  obtain ⟨bit, una, sends, lost⟩ := iw four ntw est fda re (queued hnew)
  have hle := specCount_le_iwSends inc.agreed (entries inc.log)
  have one := one_le_initialWindowSegments row.congestion.mss.val
  rw [smss c hc]
  dsimp only
  rcases cap bit una notFast hnew hnlt with noSends | hcap
  · split_ifs <;> omega
  · by_cases hs : synLost inc.proto = true
    · obtain ⟨lc, lr⟩ := lost hs
      rw [ite_eq_left ⟨lc, lr⟩] at hcap
      rw [ite_eq_left hs]
      omega
    · rw [ite_eq_right hs]
      split_ifs at hcap <;> omega

end TcpLayerTopStreamCwndBndRow

#print axioms TcpLayerTopStreamCwndBndRow.floor_of_row
#print axioms TcpLayerTopStreamCwndBndRow.pos_of_row
#print axioms TcpLayerTopStreamCwndBndRow.hlt_of_row
#print axioms TcpLayerTopStreamCwndBndRow.hiw_of_row
