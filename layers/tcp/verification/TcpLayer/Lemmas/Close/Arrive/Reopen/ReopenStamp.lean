import TcpLayer.Effect.Arrive.ReopenedOfferingTimestamps
import TcpLayer.Lemmas.Row.TsStamped
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec

/-! # The row the TIME-WAIT arm of `arrive_row_with` answers (`reopenStamp`)

`reopenStamp key row` seats the timestamp offset of the row's ends when the
row was reopened by the segment and offers Timestamps, and keeps the row
otherwise. `reopenStamp_stamped` says what it answers; `Stamped.reopened`
gives the reopened row its `TsOffsetSync`, and `ReopenNativeFacts.stamp`
carries the reopen's facts to the row it answers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerReopenedOffering TcpLayerTopInv TcpLayerTsStamped

set_option autoImplicit false

namespace TcpLayerReopenStamp

variable {B E : Type}

theorem reopenStamp_stamped (key : Std.Array U8 32#usize) (row : conn.Conn B E) :
    ∃ row', reopenStamp key row = ok row' ∧ Stamped key row row' (reopenedOffering row) := by
  unfold reopenStamp
  exact seat_stamped key row (reopenedOffering row)

/-- A reopened row (SYN-RECEIVED) that agreed Timestamps only when it offers them has
its `TsOffsetSync` after `reopenStamp`. -/
theorem _root_.TcpLayerTsStamped.Stamped.reopened {key : Std.Array U8 32#usize}
    {row row' : conn.Conn B E} (st : Stamped key row row' (reopenedOffering row))
    (synReceived : row.state = .SynReceived)
    (offer : row.agreed.stamps = .On → row.settings.offer_timestamps = true) :
    TsOffsetSync key row' := by
  intro four may
  obtain ⟨off, same⟩ := st.rest
  have notSynSent : row'.state ≠ .SynSent := by
    rw [st.state, synReceived]; nofun
  have stamps : row.agreed.stamps = .On := by
    have on := may.stamps notSynSent
    rw [same] at on; exact on
  have offering : reopenedOffering row = true := by
    unfold reopenedOffering
    have state : row.incarnation.state = .SynReceived := synReceived
    rw [state, offer stamps]; rfl
  exact st.tsOffsetSync_of_seated offering four may

/-- A reopened row agrees Timestamps only when it offers them. -/
theorem _root_.TcpLayerTopCloseArriveSpec.ReopenNativeFacts.offer_of_stamps
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write} {c c' : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {now : U64} (facts : TcpLayerTopCloseArriveSpec.ReopenNativeFacts lwB c c' decoded seg ends now)
    (on : c'.agreed.stamps = .On) : c'.settings.offer_timestamps = true := by
  rw [facts.agreed_stamps] at on
  rw [facts.settings]
  split at on
  · rename_i both
    exact (Bool.and_eq_true_iff.mp both).1
  · cases on

/-- The reopen's facts hold of the row the TIME-WAIT arm answers. -/
theorem _root_.TcpLayerTopCloseArriveSpec.ReopenNativeFacts.stamp {key : Std.Array U8 32#usize}
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write} {c c0 c' : conn.Conn B E} {cond : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {now : U64} (facts : TcpLayerTopCloseArriveSpec.ReopenNativeFacts lwB c c0 decoded seg ends now)
    (st : Stamped key c0 c' cond) :
    TcpLayerTopCloseArriveSpec.ReopenNativeFacts lwB c c' decoded seg ends now := by
  obtain ⟨off, rfl⟩ := st.rest
  exact { facts with
    send_cold := by show { c0.send_cold with ts_offset := off } = _; rw [facts.send_cold] }

end TcpLayerReopenStamp
