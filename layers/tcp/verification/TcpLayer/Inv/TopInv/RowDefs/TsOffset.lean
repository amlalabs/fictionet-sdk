import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # The timestamp offset of a row that may use Timestamps (`TsOffsetSync`)

A row works out its timestamp offset (RFC 7323 section 5.4) only when it may
use Timestamps. A segment carries a TSval when the row agreed Timestamps
(`agreed.stamps`), or when it is this end's SYN, which goes only in SYN-SENT,
and the SYN offers them (`Conn::options`); the SYN's offer is
`syn_timestamp_offer` (`TcpLayerUser.connSynTimestampOffer`). `TsMay` names
those.

* `TsMay row`: the row agreed Timestamps, or it is in SYN-SENT and its SYN
  offers them;
* `TsOffsetSync key row`: a row with both ends that may use Timestamps has
  the offset of its ends;
* `TsOffsetSync.frame`: a row keeps the clause when it keeps its ends and
  offset and may use Timestamps only where it might before.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}

/-- Row `row` may send a TSval: it agreed Timestamps, or it is in SYN-SENT and
its SYN offers them. -/
def TsMay (row : conn.Conn Bf Rn) : Prop :=
  row.agreed.stamps = .On ∨
    (row.state = .SynSent ∧ TcpLayerUser.connSynTimestampOffer row = true)

/-- A row with both ends that may use Timestamps has the timestamp offset of
its ends. -/
def TsOffsetSync (key : Std.Array U8 32#usize) (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → TsMay row →
    let net := match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    row.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
        (UInt16.ofNat row.ends.remote_port.val)) % 4294967296

/-- The SYN's offer read from equal fields. -/
theorem connSynTimestampOffer_eq {row row' : conn.Conn Bf Rn}
    (active : row'.send_cold.active_ts_offer = row.send_cold.active_ts_offer)
    (offer : row'.settings.offer_timestamps = row.settings.offer_timestamps) :
    TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row := by
  unfold TcpLayerUser.connSynTimestampOffer
  rw [active, show row'.offer_timestamps = row.offer_timestamps from offer]

/-- `TsMay` read from equal fields. -/
theorem TsMay.of_eq {row row' : conn.Conn Bf Rn} (h : TsMay row')
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (synSent : row'.state = .SynSent → row.state = .SynSent ∧
      TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row) :
    TsMay row := by
  rcases h with h | ⟨hs, ho⟩
  · exact Or.inl (stamps ▸ h)
  · obtain ⟨hs', eo⟩ := synSent hs
    exact Or.inr ⟨hs', eo ▸ ho⟩

/-- A row outside SYN-SENT that may use Timestamps agreed them. -/
theorem TsMay.stamps {row : conn.Conn Bf Rn} (h : TsMay row) (notSynSent : row.state ≠ .SynSent) :
    row.agreed.stamps = .On := by
  rcases h with h | ⟨hs, -⟩
  · exact h
  · exact absurd hs notSynSent

/-- A row outside SYN-SENT that keeps its agreed Timestamps may use Timestamps
only where it might before. -/
theorem TsMay.of_stamps {row row' : conn.Conn Bf Rn} (h : TsMay row')
    (stamps : row'.agreed.stamps = row.agreed.stamps) (notSynSent : row'.state ≠ .SynSent) :
    TsMay row :=
  Or.inl (stamps ▸ h.stamps notSynSent)

/-- The frame of `TsOffsetSync`: a row that keeps its ends and timestamp
offset, has both ends only where it had them, and may use Timestamps only
where it might before, keeps the clause. -/
theorem TsOffsetSync.frame {key : Std.Array U8 32#usize} {row row' : conn.Conn Bf Rn}
    (h : TsOffsetSync key row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (may : TsMay row' → TsMay row)
    (ends : row'.ends = row.ends)
    (off : row'.send_cold.ts_offset = row.send_cold.ts_offset) :
    TsOffsetSync key row' := by
  intro hft hmay
  have := h (four hft) (may hmay)
  simp only at this ⊢
  rw [ends, off]; exact this

/-- `TsOffsetSync.frame` for a row that keeps its state, ends, settings' offer,
send cold state and agreed Timestamps. -/
theorem TsOffsetSync.of_same {key : Std.Array U8 32#usize} {row row' : conn.Conn Bf Rn}
    (h : TsOffsetSync key row) (state : row'.state = row.state) (ends : row'.ends = row.ends)
    (offer : row'.settings.offer_timestamps = row.settings.offer_timestamps)
    (cold : row'.send_cold = row.send_cold) (stamps : row'.agreed.stamps = row.agreed.stamps) :
    TsOffsetSync key row' :=
  h.frame (fun hft => state ▸ hft)
    (fun hmay => hmay.of_eq stamps (fun hs => ⟨state ▸ hs,
      connSynTimestampOffer_eq (congrArg conn.SendCold.active_ts_offer cold) offer⟩))
    ends (congrArg conn.SendCold.ts_offset cold)

/-- `TsOffsetSync.frame` for a row outside SYN-SENT that keeps its ends,
offset and agreed Timestamps and has both ends only where it had them. -/
theorem TsOffsetSync.of_stamps {key : Std.Array U8 32#usize} {row row' : conn.Conn Bf Rn}
    (h : TsOffsetSync key row) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (notSynSent : row'.state ≠ .SynSent) (ends : row'.ends = row.ends)
    (off : row'.send_cold.ts_offset = row.send_cold.ts_offset)
    (stamps : row'.agreed.stamps = row.agreed.stamps) : TsOffsetSync key row' :=
  h.frame four (fun hmay => hmay.of_stamps stamps notSynSent) ends off

/-- A row that may not use Timestamps keeps the clause. -/
theorem TsOffsetSync.of_not_may {key : Std.Array U8 32#usize} {row : conn.Conn Bf Rn}
    (h : ¬ TsMay row) : TsOffsetSync key row :=
  fun _ hmay => absurd hmay h

end TcpLayerTopInv
