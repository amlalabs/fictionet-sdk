import FictionetLayerTcp.Groups.conn_DEFAULT_MSS_V4
import Library
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::send_mss_for`, the one place proofs read it

`Conn::send_mss_for self mss stamps` computes the effective send MSS:
the minimum of the peer's advertised MSS (or the network default `DEFAULT_MSS_V4`
/ `DEFAULT_MSS_V6` when `mss` is `none`), our local `receive_mss` (`MSS_V4` /
`MSS_V6`), and `send_cold.path_mss`, minus `TIMESTAMPS_LEN` (clamped at `0` via
`seq::sub0`) when `syn_timestamp_offer` is enabled and `stamps` is `true`.

`send_mss_for_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.send_mss_for`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The peer's advertised send MSS, defaulting to `DEFAULT_MSS_V4` (536) or
`DEFAULT_MSS_V6` (1220) when no MSS option is present. -/
def sendMssPeer (net : fictionet_proto_tcp.segment.Network) (mss : Option U16) : U64 :=
  match mss with
  | none =>
    match net with
    | .V4 _ _ => conn.DEFAULT_MSS_V4
    | .V6 _ _ => conn.DEFAULT_MSS_V6
  | some m => UScalar.cast .U64 m

/-- Our local receive MSS for the connection's network (`MSS_V4` or `MSS_V6`). -/
def sendMssReceive (net : fictionet_proto_tcp.segment.Network) : U64 :=
  match net with
  | .V4 _ _ => conn.MSS_V4
  | .V6 _ _ => conn.MSS_V6

/-- Whether the active SYN offers the Timestamps option. -/
def sendMssTimestampOffer (self : conn.Conn B E) : Bool :=
  match self.incarnation.send_cold.active_ts_offer with
  | .Current => self.settings.offer_timestamps
  | .Off => false
  | .On => true

/-- Option bytes subtracted from the effective send MSS: `TIMESTAMPS_LEN` (12)
when this end offers Timestamps and the peer carried them, `0` otherwise. -/
def sendMssOptions (self : conn.Conn B E) (stamps : Bool) : U64 :=
  if sendMssTimestampOffer self && stamps then arrive.TIMESTAMPS_LEN else 0#u64

/-- The effective send MSS computed by `Conn::send_mss_for`. -/
def sendMssFor (self : conn.Conn B E) (mss : Option U16) (stamps : Bool) : U64 :=
  let raw :=
    lesser
      (lesser (sendMssPeer self.incarnation.ends.network mss)
        (sendMssReceive self.incarnation.ends.network))
      self.incarnation.send_cold.path_mss
  core.num.U64.saturating_sub raw (sendMssOptions self stamps)

private theorem syn_timestamp_offer_eq (row : conn.Conn B E) :
    conn.Conn.syn_timestamp_offer iR iM eR eM row = ok (sendMssTimestampOffer row) := by
  unfold conn.Conn.syn_timestamp_offer sendMssTimestampOffer
  cases row.incarnation.send_cold.active_ts_offer <;> rfl

private theorem syn_timestamp_offer_row_eq (self : conn.Conn B E)
    (n : fictionet_proto_tcp.segment.Network) :
    conn.Conn.syn_timestamp_offer iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              ends := { self.incarnation.ends with network := n } } } =
      ok (sendMssTimestampOffer self) := by
  rw [syn_timestamp_offer_eq]
  rfl

private theorem receive_mss_eq (row : conn.Conn B E) :
    arrive.Conn.receive_mss iR iM eR eM row =
      ok (sendMssReceive row.incarnation.ends.network) := by
  unfold arrive.Conn.receive_mss sendMssReceive
  cases row.incarnation.ends.network <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem receive_mss_row_eq (self : conn.Conn B E)
    (n : fictionet_proto_tcp.segment.Network) :
    arrive.Conn.receive_mss iR iM eR eM
        { self with
          incarnation :=
            { self.incarnation with
              ends := { self.incarnation.ends with network := n } } } =
      ok (sendMssReceive n) := by
  rw [receive_mss_eq]

private theorem seq_sub0_eq (a b : U64) :
    seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := by
  unfold seq.sub0
  rfl

/-- The effect lemma of `Conn::send_mss_for`, the only proof that unfolds it. -/
theorem send_mss_for_eq (self : conn.Conn B E) (mss : Option U16) (stamps : Bool) :
    arrive.Conn.send_mss_for iR iM eR eM self mss stamps =
      ok (sendMssFor self mss stamps) := by
  have hopts :
      (if sendMssTimestampOffer self && stamps then ok arrive.TIMESTAMPS_LEN else ok 0#u64) =
        ok (sendMssOptions self stamps) := by
    unfold sendMssOptions
    cases sendMssTimestampOffer self && stamps <;> simp only [↓reduceIte, Bool.false_eq_true]
  unfold arrive.Conn.send_mss_for sendMssFor
  cases self.incarnation.ends.network <;>
    cases mss <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, sendMssPeer] <;>
    rw [syn_timestamp_offer_row_eq, bind_ok, hopts, bind_ok, receive_mss_row_eq, bind_ok,
      min64_eq, bind_ok, min64_eq, bind_ok, seq_sub0_eq]

/-- `sendMssPeer` as a natural number. -/
theorem sendMssPeer_val (net : fictionet_proto_tcp.segment.Network) (mss : Option U16) :
    (sendMssPeer net mss).val =
      match mss with
      | none => match net with | .V4 _ _ => 536 | .V6 _ _ => 1220
      | some m => m.val := by
  unfold sendMssPeer
  cases mss with
  | none =>
    cases net with
    | V4 _ _ => exact conn.DEFAULT_MSS_V4_val
    | V6 _ _ => exact conn.DEFAULT_MSS_V6_val
  | some m =>
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    have hm := m.hBounds
    simp only [UScalarTy.numBits] at hm
    exact Nat.mod_eq_of_lt (by omega)

/-- `sendMssReceive` as a natural number. -/
theorem sendMssReceive_val (net : fictionet_proto_tcp.segment.Network) :
    (sendMssReceive net).val =
      match net with | .V4 _ _ => 1460 | .V6 _ _ => 1220 := by
  unfold sendMssReceive
  cases net with
  | V4 _ _ => exact conn.MSS_V4_val
  | V6 _ _ => exact conn.MSS_V6_val

/-- `sendMssOptions` as a natural number. -/
theorem sendMssOptions_val (self : conn.Conn B E) (stamps : Bool) :
    (sendMssOptions self stamps).val =
      if sendMssTimestampOffer self && stamps then 12 else 0 := by
  unfold sendMssOptions
  cases sendMssTimestampOffer self && stamps <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rfl
  · exact arrive.TIMESTAMPS_LEN_val

/-- `sendMssFor` as a natural number. -/
theorem sendMssFor_val (self : conn.Conn B E) (mss : Option U16) (stamps : Bool) :
    (sendMssFor self mss stamps).val =
      min (min (sendMssPeer self.incarnation.ends.network mss).val
          (sendMssReceive self.incarnation.ends.network).val)
        self.incarnation.send_cold.path_mss.val -
      (sendMssOptions self stamps).val := by
  unfold sendMssFor
  rw [Library.u64_saturating_sub_val, lesser_val, lesser_val]

/-- A run of `send_mss_for` answers `sendMssFor self mss stamps`, with its value
as a natural number. -/
theorem send_mss_for_val (self : conn.Conn B E) (mss : Option U16) (stamps : Bool) (out : U64)
    (run : arrive.Conn.send_mss_for iR iM eR eM self mss stamps = ok out) :
    out.val =
      min (min (sendMssPeer self.incarnation.ends.network mss).val
          (sendMssReceive self.incarnation.ends.network).val)
        self.incarnation.send_cold.path_mss.val -
      (sendMssOptions self stamps).val := by
  rw [send_mss_for_eq] at run
  rw [← Library.ok_inj run]
  exact sendMssFor_val self mss stamps

/-- `send_mss_for` always succeeds, returning `sendMssFor self mss stamps`. -/
theorem send_mss_for_exists (self : conn.Conn B E) (mss : Option U16) (stamps : Bool) :
    ∃ out : U64,
      arrive.Conn.send_mss_for iR iM eR eM self mss stamps = ok out ∧
      out.val =
        min (min (sendMssPeer self.incarnation.ends.network mss).val
            (sendMssReceive self.incarnation.ends.network).val)
          self.incarnation.send_cold.path_mss.val -
        (sendMssOptions self stamps).val :=
  ⟨sendMssFor self mss stamps, send_mss_for_eq iR iM eR eM self mss stamps,
    sendMssFor_val self mss stamps⟩

end TcpEffect
