import TcpLayer.Inv.PathRetry.Def
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.SampleFromAck
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Flight.SentOnceHistory

/-! # The segment a send time of the packet table comes from

A send time the packet table gives an ACK (`tableSentAt`) is that of a segment
in the log that went once and that the ACK newly acknowledges (RFC 6298
section 3, Karn's algorithm). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerPathRetry (RowPathRetry)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckObs

/-- Sequence numbers less than 2^31 apart keep their order. -/
theorem serial_lt (a b : Nat) (ordered : a < b) (span : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  simp only [TcpProtoSpec.Before.lt32,
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt ordered) (by omega),
    Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> omega

/-- A send time the packet table gives is that of a segment sent once that this receive newly
acknowledges, with the same elapsed time as the native observation. -/
theorem table_sample_history {B E Message : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {c : conn.Conn B E} {agreed : Agreed} {tr : List (Entry Message)}
    {x : Rx} {ack sentAt : U64}
    (table : RowFlightWf lwE c) (retry : RowPathRetry lwE c agreed tr)
    (limit : c.send.max.val ≤ seq.LIMIT.val)
    (flight : c.send.max.val - c.send.una.val < 2147483648)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (postUna : (sndState agreed (proj tr ++ [.received x])).una = UInt32.ofNat ack.val)
    (clock : x.t = c.now.val)
    (known : TcpLayerTopCloseArriveAckSpec.tableSentAt eR eM c c.incarnation.send.una ack = some sentAt) :
    ∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
      streamSend agreed (proj (tr.take i)) s.seg = true ∧
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState agreed (proj tr)) y = true ∧
        lt32 y (sndState agreed (proj tr ++ [.received x])).una = true) ∧
      c.now.val - sentAt.val = x.t - s.t ∧ sentOnce agreed tr i s := by
  obtain ⟨answer, run, -⟩ := TcpLayerFlight.sent_once_rfc table limit
    c.incarnation.send.una ack (TcpEffect.sendingFinAt c.send.fin)
  unfold TcpLayerTopCloseArriveAckSpec.tableSentAt at known
  rw [run, Result.match.ok] at known
  dsimp only at known
  split at known
  · cases known
  rename_i sentOnce_
  cases known
  obtain ⟨i, s, n, _, _, entry, time, stream, once, carries, -⟩ :=
    TcpLayerFlight.sent_once_history_rfc table limit retry.once (TcpEffect.sending_fin_at_eq _) run
      sentOnce_
  refine ⟨i, s, n, (List.getElem?_eq_some_iff.mp entry).1, entry, stream,
    ⟨UInt32.ofNat c.send.una.val, carries,
      retry.history.outstanding _ (Nat.le_refl _) (advancing.trans_le ackMax), ?_⟩,
    by rw [clock, time], once⟩
  rw [postUna]
  exact serial_lt _ _ advancing (by omega)

end TcpLayerTopDataGeneralGoAckObs
