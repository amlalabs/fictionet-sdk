import TcpLayer.Effect.Arrive.ReceiveMss
import FictionetLayerTcp.Groups.congestion_LARGEST_WINDOW
import Library
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # `Conn::agree`, the one place proofs read it

`arrive.Conn.agree self mss window_scale stamps sack_permitted offered_shift`
records the peer's initial option agreement on `self`:

1. Reads the stored `receive_mss` via `arrive.Conn.receive_mss`.
2. Negotiates window scaling (`0`, `0`, `Scaling.Off` when `window_scale` is
   `none`; `min shift 14`, `offered_shift`, `Scaling.On` when `some shift`).
3. Queries `conn.Conn.syn_timestamp_offer` and, when enabled and `stamps` is
   `some (ts, _)`, sets `ts_recent := ts`, `agreed.stamps := Stamps.On`,
   and `recv_cold.ts_recent_at := self.now`; otherwise
   sets `agreed.stamps := Stamps.Off` and keeps `ts_recent` and
   `recv_cold`.
4. Sets `agreed.sack` (`On`/`Off`) and chooses congestion `Repair`
   (`Sack`/`Partial`) from `sack_permitted`.
5. Computes `send_mss` via `arrive.Conn.send_mss_for` using `mss` and
   `stamps.isSome`.
6. Opens congestion control via `congestion.Congestion.opened`, keeping
   `cwnd := send_mss` when `self` is in `SYN-SENT` with `Recovery.Timeout`.
7. Refreshes the cold mask via `conn.Conn.refresh_cold_mask`.

`agree_effect` states a run as `AgreeRun`. This is the only file that unfolds
`arrive.Conn.agree`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Send window shift agreed from the peer's window-scale option: `0` when
absent, otherwise `min shift 14`. -/
def agreeSendShift : Option U8 → U8
  | none => 0#u8
  | some shift => if shift > 14#u8 then 14#u8 else shift

/-- Receive window shift agreed from the peer's window-scale option: `0` when
absent, otherwise `offered_shift`. -/
def agreeReceiveShift (window_scale : Option U8) (offered_shift : U8) : U8 :=
  match window_scale with
  | none => 0#u8
  | some _ => offered_shift

/-- Window scaling mode agreed from the peer's window-scale option. -/
def agreeScaling : Option U8 → conn.Scaling
  | none => conn.Scaling.Off
  | some _ => conn.Scaling.On

/-- `ts_recent` after timestamp negotiation. -/
def agreeTsRecent (self : conn.Conn B E) (ts_offer : Bool)
    (stamps : Option (U32 × U32)) : U32 :=
  match ts_offer, stamps with
  | true, some (value, _) => value
  | _, _ => self.incarnation.ts_recent

/-- Agreed timestamp mode after timestamp negotiation. -/
def agreeStamps (ts_offer : Bool) (stamps : Option (U32 × U32)) : conn.Stamps :=
  match ts_offer, stamps with
  | true, some _ => conn.Stamps.On
  | _, _ => conn.Stamps.Off

/-- Cold receive state after timestamp negotiation: records
`ts_recent_at := self.now` when timestamps are agreed. -/
def agreeRecvCold (self : conn.Conn B E) (ts_offer : Bool)
    (stamps : Option (U32 × U32)) : conn.RecvCold :=
  match ts_offer, stamps with
  | true, some _ => { self.incarnation.recv_cold with ts_recent_at := self.now }
  | _, _ => self.incarnation.recv_cold

/-- SACK agreement mode from the peer's `SACK-Permitted` option. -/
def agreeSack : fictionet_proto_tcp.segment.Permitted → conn.Sack
  | .No => conn.Sack.Off
  | .Yes => conn.Sack.On

/-- Loss-repair mode from the peer's `SACK-Permitted` option. -/
def agreeRepair : fictionet_proto_tcp.segment.Permitted → congestion.Repair
  | .No => congestion.Repair.Partial
  | .Yes => congestion.Repair.Sack

/-- Whether `agree` keeps `cwnd` at `send_mss` after `Congestion.opened`: true
when `self` is in `SYN-SENT` with `Recovery.Timeout`. -/
def agreeKeepSingleCwnd (self : conn.Conn B E) : Bool :=
  match self.incarnation.state, self.incarnation.congestion.recovery with
  | .SynSent, .Timeout => true
  | _, _ => false

/-- Congestion state passed to `refresh_cold_mask`: clamps `cwnd` to `send_mss`
when `self` is in `SYN-SENT` with `Recovery.Timeout`. -/
def agreeCongestion (self : conn.Conn B E) (opened_cg : congestion.Congestion)
    (send_mss : U64) : congestion.Congestion :=
  if agreeKeepSingleCwnd self then { opened_cg with cwnd := send_mss } else opened_cg

/-- Row passed to `conn.Conn.syn_timestamp_offer` after setting `receive_mss`,
`send_shift`, `receive_shift`, and `scaling`. -/
def agreeOfferRow (self : conn.Conn B E) (receive_mss : U64)
    (window_scale : Option U8) (offered_shift : U8) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        agreed :=
          { self.incarnation.agreed with
            receive_mss := receive_mss,
            send_shift := agreeSendShift window_scale,
            receive_shift := agreeReceiveShift window_scale offered_shift,
            scaling := agreeScaling window_scale } } }

/-- Row passed to `arrive.Conn.send_mss_for` after negotiating scaling,
timestamps, and SACK. -/
def agreeSendMssRow (self : conn.Conn B E) (receive_mss : U64)
    (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (ts_offer : Bool) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        ts_recent := agreeTsRecent self ts_offer stamps,
        agreed :=
          { self.incarnation.agreed with
            receive_mss := receive_mss,
            send_shift := agreeSendShift window_scale,
            receive_shift := agreeReceiveShift window_scale offered_shift,
            stamps := agreeStamps ts_offer stamps,
            scaling := agreeScaling window_scale,
            sack := agreeSack sack_permitted },
        recv_cold := agreeRecvCold self ts_offer stamps } }

/-- Row passed to `conn.Conn.refresh_cold_mask` at the end of `agree`. -/
def agreePreRefresh (self : conn.Conn B E) (receive_mss : U64)
    (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (ts_offer : Bool) (send_mss : U64)
    (opened_cg : congestion.Congestion) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        ts_recent := agreeTsRecent self ts_offer stamps,
        agreed :=
          { self.incarnation.agreed with
            send_mss := send_mss,
            receive_mss := receive_mss,
            send_shift := agreeSendShift window_scale,
            receive_shift := agreeReceiveShift window_scale offered_shift,
            stamps := agreeStamps ts_offer stamps,
            scaling := agreeScaling window_scale,
            sack := agreeSack sack_permitted },
        congestion := agreeCongestion self opened_cg send_mss,
        recv_cold := agreeRecvCold self ts_offer stamps } }

/-- What a run of `arrive.Conn.agree` does: determines `receive_mss`, negotiates
window scaling, checks `syn_timestamp_offer` and negotiates timestamps and SACK,
selects `send_mss` via `send_mss_for`, opens congestion control via
`Congestion.opened` (clamping `cwnd` to `send_mss` on a timed-out `SYN-SENT`
row), and refreshes the cold mask. -/
inductive AgreeRun (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (offered_shift : U8) :
    conn.Conn B E → Prop
  /-- Negotiates `receive_mss`, window scaling, timestamps, SACK, `send_mss`,
  opens congestion control, and refreshes the cold mask to produce `out`. -/
  | agreed {receive_mss send_mss : U64} {ts_offer : Bool}
      {opened_cg : congestion.Congestion} {out : conn.Conn B E}
      (receive_mss_ok : arrive.Conn.receive_mss iR iM eR eM self = ok receive_mss)
      (ts_offer_ok :
        conn.Conn.syn_timestamp_offer iR iM eR eM
          (agreeOfferRow self receive_mss window_scale offered_shift) = ok ts_offer)
      (send_mss_ok :
        arrive.Conn.send_mss_for iR iM eR eM
          (agreeSendMssRow self receive_mss window_scale stamps sack_permitted offered_shift ts_offer)
          mss stamps.isSome = ok send_mss)
      (congestion_ok :
        congestion.Congestion.opened send_mss self.incarnation.send.iss
          (agreeRepair sack_permitted) = ok opened_cg)
      (refresh_ok :
        conn.Conn.refresh_cold_mask iR iM eR eM
          (agreePreRefresh self receive_mss window_scale stamps sack_permitted offered_shift
            ts_offer send_mss opened_cg) = ok out) :
      AgreeRun self mss window_scale stamps sack_permitted offered_shift out

private def sackPermittedBool : fictionet_proto_tcp.segment.Permitted → Bool
  | .No => false
  | .Yes => true

private def stateIsSynSent : conn.State → Bool
  | .SynSent => true
  | _ => false

private def recoveryIsTimeout : congestion.Recovery → Bool
  | .Timeout => true
  | _ => false

private def agreeBody (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (offered_shift : U8) :
    Result (conn.Conn B E) := do
  let receive_mss ← arrive.Conn.receive_mss iR iM eR eM self
  let ts_offer ←
    conn.Conn.syn_timestamp_offer iR iM eR eM
      (agreeOfferRow self receive_mss window_scale offered_shift)
  let send_mss ←
    arrive.Conn.send_mss_for iR iM eR eM
      (agreeSendMssRow self receive_mss window_scale stamps sack_permitted offered_shift ts_offer)
      mss stamps.isSome
  let opened_cg ←
    congestion.Congestion.opened send_mss self.incarnation.send.iss
      (agreeRepair sack_permitted)
  conn.Conn.refresh_cold_mask iR iM eR eM
    (agreePreRefresh self receive_mss window_scale stamps sack_permitted offered_shift
      ts_offer send_mss opened_cg)

private theorem agree_body_eq (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (offered_shift : U8) :
    arrive.Conn.agree iR iM eR eM self mss window_scale stamps sack_permitted offered_shift =
      agreeBody iR iM eR eM self mss window_scale stamps sack_permitted offered_shift := by
  unfold arrive.Conn.agree agreeBody
  refine congrArg (fun k => Std.bind (arrive.Conn.receive_mss iR iM eR eM self) k)
    (funext fun receive_mss => ?_)
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (agreeSendShift window_scale, agreeReceiveShift window_scale offered_shift,
      agreeScaling window_scale))).trans ?_
  · cases window_scale with
    | none => rfl
    | some shift =>
      by_cases hshift : shift > 14#u8 <;>
        simp only [agreeSendShift, agreeReceiveShift, agreeScaling, hshift, ↓reduceIte, bind_ok]
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  refine congrArg
    (fun k =>
      Std.bind
        (conn.Conn.syn_timestamp_offer iR iM eR eM
          (agreeOfferRow self receive_mss window_scale offered_shift))
        k)
    (funext fun ts_offer => ?_)
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (agreeTsRecent self ts_offer stamps, agreeStamps ts_offer stamps,
      agreeRecvCold self ts_offer stamps, stamps))).trans ?_
  · cases ts_offer with
    | false => cases stamps <;> rfl
    | true =>
      cases stamps with
      | none => rfl
      | some p =>
        cases p
        rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (sackPermittedBool sack_permitted))).trans ?_
  · cases sack_permitted <;> rfl
  rw [bind_ok]
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (agreeSack sack_permitted))).trans ?_
  · cases sack_permitted <;> rfl
  rw [bind_ok, Library.option_is_some]
  refine congrArg
    (fun k =>
      Std.bind
        (arrive.Conn.send_mss_for iR iM eR eM
          (agreeSendMssRow self receive_mss window_scale stamps sack_permitted offered_shift
            ts_offer)
          mss stamps.isSome)
        k)
    (funext fun send_mss => ?_)
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (sackPermittedBool sack_permitted))).trans ?_
  · cases sack_permitted <;> rfl
  rw [bind_ok]
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (agreeRepair sack_permitted))).trans ?_
  · cases sack_permitted <;> rfl
  rw [bind_ok]
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (self.incarnation.state, stateIsSynSent self.incarnation.state))).trans ?_
  · cases self.incarnation.state <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (recoveryIsTimeout self.incarnation.congestion.recovery))).trans ?_
  · cases self.incarnation.congestion.recovery <;> rfl
  rw [bind_ok]
  refine congrArg
    (fun k =>
      Std.bind
        (congestion.Congestion.opened send_mss self.incarnation.send.iss
          (agreeRepair sack_permitted))
        k)
    (funext fun opened_cg => ?_)
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (agreeCongestion self opened_cg send_mss))).trans ?_
  · unfold agreeCongestion agreeKeepSingleCwnd stateIsSynSent recoveryIsTimeout
    cases self.incarnation.state <;> cases self.incarnation.congestion.recovery <;> rfl
  rw [bind_ok]
  rfl

/-- Forward direction of `agree_effect`. -/
theorem agree_to_run {self out : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {stamps : Option (U32 × U32)}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {offered_shift : U8}
    (h : arrive.Conn.agree iR iM eR eM self mss window_scale stamps sack_permitted offered_shift =
      ok out) :
    AgreeRun iR iM eR eM self mss window_scale stamps sack_permitted offered_shift out := by
  rw [agree_body_eq] at h
  unfold agreeBody at h
  obtain ⟨receiveMss, hReceiveMss, h⟩ := Library.bind_ok_inv h
  obtain ⟨tsOffer, hTsOffer, h⟩ := Library.bind_ok_inv h
  obtain ⟨sendMss, hSendMss, h⟩ := Library.bind_ok_inv h
  obtain ⟨openedCg, hCg, h⟩ := Library.bind_ok_inv h
  exact .agreed hReceiveMss hTsOffer hSendMss hCg h

/-- Backward direction of `agree_effect`. -/
theorem agree_of_run {self out : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {stamps : Option (U32 × U32)}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {offered_shift : U8}
    (run : AgreeRun iR iM eR eM self mss window_scale stamps sack_permitted offered_shift out) :
    arrive.Conn.agree iR iM eR eM self mss window_scale stamps sack_permitted offered_shift =
      ok out := by
  rw [agree_body_eq]
  unfold agreeBody
  match run with
  | .agreed (receive_mss_ok := hReceiveMss) (ts_offer_ok := hTsOffer)
      (send_mss_ok := hSendMss) (congestion_ok := hCg) (refresh_ok := hRefresh) =>
    rw [hReceiveMss, bind_ok, hTsOffer, bind_ok, hSendMss, bind_ok, hCg, bind_ok]
    exact hRefresh

/-- `arrive.Conn.agree` succeeds with `out` iff `AgreeRun` holds. -/
theorem agree_effect (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (offered_shift : U8)
    (out : conn.Conn B E) :
    arrive.Conn.agree iR iM eR eM self mss window_scale stamps sack_permitted offered_shift =
      ok out ↔
      AgreeRun iR iM eR eM self mss window_scale stamps sack_permitted offered_shift out :=
  ⟨agree_to_run iR iM eR eM, agree_of_run iR iM eR eM⟩

/-- Handshake option negotiation preserves the local receive MSS. -/
theorem agree_receive_mss {row row' : conn.Conn B E} {mss : Option U16}
    {windowScale : Option U8} {stamps : Option (U32 × U32)}
    {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree iR iM eR eM row mss windowScale stamps sack shift = ok row') :
    row'.incarnation.agreed.receive_mss = row.incarnation.agreed.receive_mss := by
  match agree_to_run iR iM eR eM run with
  | .agreed (receive_mss_ok := read) (refresh_ok := refresh) .. =>
    rw [receive_mss_eq] at read
    obtain rfl := Result.ok_injective read
    obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    rw [mask] at refresh
    obtain rfl := Result.ok_injective refresh
    rfl

/-- Every run of `arrive.Conn.agree` produces the same connection. -/
theorem AgreeRun.det {self out1 out2 : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {stamps : Option (U32 × U32)}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {offered_shift : U8}
    (h1 : AgreeRun iR iM eR eM self mss window_scale stamps sack_permitted offered_shift out1)
    (h2 : AgreeRun iR iM eR eM self mss window_scale stamps sack_permitted offered_shift out2) :
    out1 = out2 :=
  Library.ok_inj ((agree_of_run iR iM eR eM h1).symm.trans (agree_of_run iR iM eR eM h2))

/-- Negotiating options leaves the invalid ACK timestamp unchanged. -/
theorem agree_invalid_ack_at {row row' : conn.Conn B E} {mss : Option U16}
    {windowScale : Option U8} {stamps : Option (U32 × U32)}
    {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree iR iM eR eM row mss windowScale stamps sack shift = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at := by
  match (agree_effect iR iM eR eM row mss windowScale stamps sack shift row').mp run with
  | .agreed (ts_offer := offer) (refresh_ok := refresh) .. =>
    obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    rw [mask] at refresh
    obtain rfl := Result.ok_injective refresh
    change (agreeRecvCold row offer stamps).invalid_ack_at = _
    cases offer <;> cases stamps <;> rfl

end TcpEffect
