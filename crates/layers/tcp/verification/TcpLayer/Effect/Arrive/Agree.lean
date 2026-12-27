import TcpLayer.Effect.Arrive.ReceiveMss
import FictionetLayerTcp.Groups.congestion_LARGEST_WINDOW
import Library
import TcpLayer.Effect.Conn.RefreshColdMask
import FictionetLayerTcp.Groups.arrive_Conn_agree
import FictionetLayerTcp.Groups.congestion_Congestion_opened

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

/-- Forward direction of `agree_effect`. -/
theorem agree_to_run {self out : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {stamps : Option (U32 × U32)}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {offered_shift : U8}
    (h : arrive.Conn.agree iR iM eR eM self mss window_scale stamps sack_permitted offered_shift =
      ok out) :
    AgreeRun iR iM eR eM self mss window_scale stamps sack_permitted offered_shift out := by
  unfold arrive.Conn.agree at h
  obtain ⟨receiveMss, hReceiveMss, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨i1, i2, sc⟩, hws, h⟩ := Library.bind_ok_inv h
  have hwsEq : i1 = agreeSendShift window_scale ∧
      i2 = agreeReceiveShift window_scale offered_shift ∧ sc = agreeScaling window_scale := by
    cases window_scale with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at hws
      exact ⟨hws.1.symm, hws.2.1.symm, hws.2.2.symm⟩
    | some shift =>
      by_cases hshift : shift > 14#u8 <;>
        simp only [agreeSendShift, agreeReceiveShift, agreeScaling, hshift, ↓reduceIte, bind_ok,
          Result.ok.injEq, Prod.mk.injEq] at hws ⊢ <;>
        exact ⟨hws.1.symm, hws.2.1.symm, hws.2.2.symm⟩
  obtain ⟨rfl, rfl, rfl⟩ := hwsEq
  obtain ⟨tsOffer, hTsOffer, h⟩ := Library.bind_ok_inv h
  obtain ⟨tsTup, hts, h⟩ := Library.bind_ok_inv h
  have htsEq : tsTup = (agreeTsRecent self tsOffer stamps, agreeStamps tsOffer stamps,
      agreeRecvCold self tsOffer stamps, stamps) := by
    cases tsOffer with
    | false => cases stamps <;> exact (Result.ok_injective hts).symm
    | true =>
      cases stamps with
      | none => exact (Result.ok_injective hts).symm
      | some p => cases p; exact (Result.ok_injective hts).symm
  subst htsEq
  obtain ⟨b1, hb1, h⟩ := Library.bind_ok_inv h
  obtain ⟨sk, hsk, h⟩ := Library.bind_ok_inv h
  have hskEq : sk = agreeSack sack_permitted := by
    cases sack_permitted <;> (obtain rfl := Result.ok_injective hb1; exact (Result.ok_injective hsk).symm)
  subst hskEq
  rw [Library.option_is_some] at h
  obtain ⟨sendMss, hSendMss, h⟩ := Library.bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := Library.bind_ok_inv h
  obtain ⟨rep, hrep, h⟩ := Library.bind_ok_inv h
  have hrepEq : rep = agreeRepair sack_permitted := by
    cases sack_permitted <;> (obtain rfl := Result.ok_injective hb3; exact (Result.ok_injective hrep).symm)
  subst hrepEq
  obtain ⟨⟨s3, b4⟩, hsb, h⟩ := Library.bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := Library.bind_ok_inv h
  have hkeep : s3 = self.incarnation.state ∧ (b4 && b5) = agreeKeepSingleCwnd self := by
    unfold agreeKeepSingleCwnd
    revert hsb hb5
    cases self.incarnation.state <;> cases self.incarnation.congestion.recovery <;>
      intro hsb hb5 <;>
      (simp only [Result.ok.injEq, Prod.mk.injEq] at hsb hb5
       obtain ⟨rfl, rfl⟩ := hsb
       subst hb5
       exact ⟨rfl, rfl⟩)
  obtain ⟨rfl, hkeep⟩ := hkeep
  obtain ⟨openedCg, hCg, h⟩ := Library.bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := Library.bind_ok_inv h
  have hc1Eq : c1 = agreeCongestion self openedCg sendMss := by
    rw [hkeep] at hc1
    unfold agreeCongestion
    split <;> simp_all only [↓reduceIte, Bool.false_eq_true, Result.ok.injEq]
  subst hc1Eq
  exact .agreed hReceiveMss hTsOffer hSendMss hCg h

/-- Backward direction of `agree_effect`. -/
theorem agree_of_run {self out : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {stamps : Option (U32 × U32)}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {offered_shift : U8}
    (run : AgreeRun iR iM eR eM self mss window_scale stamps sack_permitted offered_shift out) :
    arrive.Conn.agree iR iM eR eM self mss window_scale stamps sack_permitted offered_shift =
      ok out := by
  unfold arrive.Conn.agree
  match run with
  | .agreed (ts_offer := tsOffer) (receive_mss_ok := hReceiveMss) (ts_offer_ok := hTsOffer)
      (send_mss_ok := hSendMss) (congestion_ok := hCg) (refresh_ok := hRefresh) =>
    rw [hReceiveMss, bind_ok]
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (agreeSendShift window_scale, agreeReceiveShift window_scale offered_shift,
        agreeScaling window_scale))).trans ?_
    · cases window_scale with
      | none => rfl
      | some shift =>
        by_cases hshift : shift > 14#u8 <;>
          simp only [agreeSendShift, agreeReceiveShift, agreeScaling, hshift, ↓reduceIte, bind_ok]
    rw [bind_ok]
    refine (congrArg (fun result => Std.bind result _) hTsOffer).trans ?_
    rw [bind_ok]
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (agreeTsRecent self tsOffer stamps, agreeStamps tsOffer stamps,
        agreeRecvCold self tsOffer stamps, stamps))).trans ?_
    · cases tsOffer with
      | false => cases stamps <;> rfl
      | true =>
        cases stamps with
        | none => rfl
        | some p => cases p; rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    cases sack_permitted <;>
      simp only [agreeRepair, bind_ok, ↓reduceIte, Bool.false_eq_true,
        Library.option_is_some] at hCg hRefresh ⊢ <;>
      refine (congrArg (fun result => Std.bind result _) hSendMss).trans ?_ <;>
      rw [bind_ok] <;>
      split <;> rename_i hst <;> rw [bind_ok] <;> split <;> rename_i hrec <;>
      simp only [bind_ok, hCg] <;>
      simp only [agreePreRefresh, agreeCongestion, agreeKeepSingleCwnd, hst, hrec,
        Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, bind_ok, uncurry_apply_pair] at hRefresh ⊢ <;>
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
