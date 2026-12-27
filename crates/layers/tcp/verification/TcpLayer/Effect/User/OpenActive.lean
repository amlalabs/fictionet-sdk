import Library
import FictionetLayerTcp
import TcpLayer.Effect.Conn.DeviceMss

/-! # `Conn::open_active` and `Conn::open_active_with_mtu`, the one place proofs read them

`open_active_with_mtu` is the row's half of an active OPEN (RFC 9293 section
3.10.1) using the device IP MTU `mtu` (`0` = standalone defaults). A refused
OPEN answers the refusal and leaves the row as it was. Otherwise the row's
settings are reset, it takes the connection's ends, the checksum base of its
four-tuple (`pseudo_const` of the network plus both ports) and the network's
largest segment, drops the port of any earlier passive OPEN
(`listener_port = none`), and starts sending (`start_sending`); then it enters SYN-SENT
with `receive_mss = device_mss(network, mtu)` and `send_mss = min(default, receive_mss)`,
a fresh congestion state (`Congestion::opened`), an empty receive side at
`CYCLE`, no reports and cleared reopen state, and its cold mask refreshed
(`refresh_cold_mask`). The answer is `Ok` and the row is marked changed.

`open_active_with_mtu_effect` and `open_active_effect` are the only proofs that
unfold `user.Conn.open_active_with_mtu` and `user.Conn.open_active`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The default send MSS before the peer's option on `network` (RFC 9293 §3.7.1, RFC 8200 §8.3). -/
def defaultSendMss (network : fictionet_proto_tcp.segment.Network) : U64 :=
  match network with
  | .V4 _ _ => conn.DEFAULT_MSS_V4
  | .V6 _ _ => conn.DEFAULT_MSS_V6

/-- The standalone (`mtu = 0`) receive and send MSS pair on `network`. -/
def defaultMssPair (network : fictionet_proto_tcp.segment.Network) : U64 × U64 :=
  match network with
  | .V4 _ _ => (conn.MSS_V4, conn.DEFAULT_MSS_V4)
  | .V6 _ _ => (conn.MSS_V6, conn.DEFAULT_MSS_V6)

/-- The row `start_sending` gets: the reset row with the connection's ends, the
checksum base and largest segment of its four-tuple, opened actively, owing
a pull, no recovery exit, no listener port, at `now` and in `generation`. -/
abbrev activeRow (reset : conn.Conn B E) (ends : conn.Ends) (baseSum : U64) (maxLen : Usize)
    (now generation : U64) :
    conn.Conn B E :=
  { reset with
    incarnation := { reset.incarnation with
      ends, tx_base_sum := baseSum, tx_max_len := maxLen, opened := .Active, wait_v6 := 0#u128 }
    recovery_exit := none, owes := true, now, listener_port := none, generation }

/-- The row `refresh_cold_mask` gets: the started row in SYN-SENT with the
chosen MSS pair, the congestion state `cg`, an empty receive side at
`CYCLE`, no reports and cleared reopen state. -/
abbrev synSentRow (started : conn.Conn B E) (receiveMss sendMss : U64) (cg : congestion.Congestion) :
    conn.Conn B E :=
  { started with
    incarnation := { started.incarnation with
      state := .SynSent
      agreed := { started.incarnation.agreed with send_mss := sendMss, receive_mss := receiveMss }
      recv := { started.incarnation.recv with next := seq.CYCLE, edge := seq.CYCLE, irs := seq.CYCLE }
      congestion := cg
      tw_at_far := false
      recv_cold := { started.incarnation.recv_cold with consumed := seq.CYCLE } }
    reports := { started.reports with
      close := .None, urgent := false, icmp := conn.IcmpReport.NONE, r1 := false,
      abandoned := 0#u64, pending := false }
    reopen := { from_tw := false, prev_max := seq.CYCLE } }

/-- What a run of `open_active_with_mtu` answered. -/
inductive OpenActiveMtuRun (self : conn.Conn B E) (ends : conn.Ends) (now generation : U64)
    (mtu : U32) :
    core.result.Result Unit user.CallError × conn.Conn B E → Prop
  /-- The OPEN is refused: the refusal, and the row as it was. -/
  | refused {e : user.CallError} (refusal : user.Conn.open_active_refusal self ends = ok (some e)) :
      OpenActiveMtuRun self ends now generation mtu (.Err e, self)
  /-- The OPEN is taken: the row is started and enters SYN-SENT. -/
  | opened {reset started refreshed : conn.Conn B E} {pseudo withLocal baseSum : U64} {maxLen : Usize}
      {cg : congestion.Congestion}
      (refusal : user.Conn.open_active_refusal self ends = ok none)
      (resetSettings : user.Conn.reset_settings iR iM eR eM { self with orphaned := false } = ok reset)
      (pseudoConst : fictionet_proto_tcp.segment.pseudo_const ends.network = ok pseudo)
      (addLocal : pseudo + core.convert.num.FromU64U16.from ends.local_port = ok withLocal)
      (addRemote : withLocal + core.convert.num.FromU64U16.from ends.remote_port = ok baseSum)
      (maxSegmentLen : fictionet_proto_tcp.segment.max_segment_len ends.network = ok maxLen)
      (startSending : user.Conn.start_sending iR iM eR eM
        (activeRow reset ends baseSum maxLen now generation) = ok started)
      (congestionOpened : congestion.Congestion.opened
        (lesser (defaultSendMss ends.network) (deviceMss ends.network mtu))
        started.incarnation.send.iss congestion.Repair.Partial = ok cg)
      (refreshColdMask : conn.Conn.refresh_cold_mask iR iM eR eM
        (synSentRow started (deviceMss ends.network mtu)
          (lesser (defaultSendMss ends.network) (deviceMss ends.network mtu)) cg) = ok refreshed) :
      OpenActiveMtuRun self ends now generation mtu (.Ok (), { refreshed with changed := true })

theorem open_active_with_mtu_to_run {self : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    {r : core.result.Result Unit user.CallError × conn.Conn B E}
    (h : user.Conn.open_active_with_mtu iR iM eR eM self ends now generation mtu = ok r) :
    OpenActiveMtuRun iR iM eR eM self ends now generation mtu r := by
  unfold user.Conn.open_active_with_mtu at h
  obtain ⟨o, refusal, h⟩ := bind_ok_inv h
  cases o with
  | some e =>
    cases Result.ok_injective h
    exact .refused refusal
  | none =>
    simp only [lift, bind_ok] at h
    obtain ⟨reset, resetSettings, h⟩ := bind_ok_inv h
    obtain ⟨pseudo, pseudoConst, h⟩ := bind_ok_inv h
    obtain ⟨withLocal, addLocal, h⟩ := bind_ok_inv h
    obtain ⟨baseSum, addRemote, h⟩ := bind_ok_inv h
    obtain ⟨maxLen, maxSegmentLen, h⟩ := bind_ok_inv h
    obtain ⟨started, startSending, h⟩ := bind_ok_inv h
    rw [device_mss_eq, bind_ok] at h
    obtain ⟨defMss, hdef, h⟩ := bind_ok_inv h
    have hdefEq : defMss = defaultSendMss ends.network := by
      revert hdef
      cases ends.network <;> intro hdef <;> exact (Result.ok_injective hdef).symm
    subst hdefEq
    rw [min64_eq, bind_ok] at h
    obtain ⟨cg, congestionOpened, h⟩ := bind_ok_inv h
    obtain ⟨refreshed, refreshColdMask, h⟩ := bind_ok_inv h
    cases Result.ok_injective h
    exact .opened refusal resetSettings pseudoConst addLocal addRemote maxSegmentLen startSending
      congestionOpened refreshColdMask

theorem open_active_with_mtu_of_run {self : conn.Conn B E} {ends : conn.Ends}
    {now generation : U64} {mtu : U32}
    {r : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : OpenActiveMtuRun iR iM eR eM self ends now generation mtu r) :
    user.Conn.open_active_with_mtu iR iM eR eM self ends now generation mtu = ok r := by
  unfold user.Conn.open_active_with_mtu
  cases run with
  | refused refusal => simp only [refusal, bind_ok]
  | opened refusal resetSettings pseudoConst addLocal addRemote maxSegmentLen startSending
      congestionOpened refreshColdMask =>
    simp only [activeRow, synSentRow] at startSending refreshColdMask
    simp only [refusal, resetSettings, pseudoConst, lift, addLocal, addRemote, maxSegmentLen,
      startSending, device_mss_eq, bind_ok]
    cases hnet : ends.network <;>
      simp only [hnet, defaultSendMss] at congestionOpened refreshColdMask ⊢ <;>
      simp only [min64_eq, congestionOpened, refreshColdMask, bind_ok]

/-- `open_active_with_mtu`, stated once: a run answers `r` iff `OpenActiveMtuRun` says so. -/
theorem open_active_with_mtu_effect (self : conn.Conn B E) (ends : conn.Ends)
    (now generation : U64) (mtu : U32)
    (r : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.open_active_with_mtu iR iM eR eM self ends now generation mtu = ok r ↔
      OpenActiveMtuRun iR iM eR eM self ends now generation mtu r :=
  ⟨open_active_with_mtu_to_run iR iM eR eM, open_active_with_mtu_of_run iR iM eR eM⟩

private theorem default_mss_zero_eq (network : fictionet_proto_tcp.segment.Network) :
    deviceMss network 0#u32 = (defaultMssPair network).1 ∧
    lesser (defaultSendMss network) (deviceMss network 0#u32) = (defaultMssPair network).2 := by
  cases network with
  | V4 _ _ =>
    refine ⟨by simp [deviceMss, defaultMssPair], ?_⟩
    simp only [deviceMss, defaultSendMss, defaultMssPair, ↓reduceIte, lesser,
      conn.DEFAULT_MSS_V4_eq, conn.MSS_V4_eq]
    decide
  | V6 _ _ =>
    refine ⟨by simp [deviceMss, defaultMssPair], ?_⟩
    simp only [deviceMss, defaultSendMss, defaultMssPair, ↓reduceIte, lesser,
      conn.DEFAULT_MSS_V6_eq, conn.MSS_V6_eq]
    decide

/-- Standalone `open_active` is `open_active_with_mtu` at `mtu = 0`. -/
theorem open_active_eq_mtu_zero (self : conn.Conn B E) (ends : conn.Ends) (now generation : U64) :
    user.Conn.open_active iR iM eR eM self ends now generation =
      user.Conn.open_active_with_mtu iR iM eR eM self ends now generation 0#u32 := by
  unfold user.Conn.open_active
  rfl

/-- What a run of standalone `open_active` (`mtu = 0`) answered. -/
inductive OpenActiveRun (self : conn.Conn B E) (ends : conn.Ends) (now generation : U64) :
    core.result.Result Unit user.CallError × conn.Conn B E → Prop
  /-- The OPEN is refused: the refusal, and the row as it was. -/
  | refused {e : user.CallError} (refusal : user.Conn.open_active_refusal self ends = ok (some e)) :
      OpenActiveRun self ends now generation (.Err e, self)
  /-- The OPEN is taken: the row is started and enters SYN-SENT. -/
  | opened {reset started refreshed : conn.Conn B E} {pseudo withLocal baseSum : U64} {maxLen : Usize}
      {receiveMss sendMss : U64} {cg : congestion.Congestion}
      (refusal : user.Conn.open_active_refusal self ends = ok none)
      (resetSettings : user.Conn.reset_settings iR iM eR eM { self with orphaned := false } = ok reset)
      (pseudoConst : fictionet_proto_tcp.segment.pseudo_const ends.network = ok pseudo)
      (addLocal : pseudo + core.convert.num.FromU64U16.from ends.local_port = ok withLocal)
      (addRemote : withLocal + core.convert.num.FromU64U16.from ends.remote_port = ok baseSum)
      (maxSegmentLen : fictionet_proto_tcp.segment.max_segment_len ends.network = ok maxLen)
      (startSending : user.Conn.start_sending iR iM eR eM
        (activeRow reset ends baseSum maxLen now generation) = ok started)
      (mssFor : (receiveMss, sendMss) = defaultMssPair ends.network)
      (congestionOpened : congestion.Congestion.opened sendMss started.incarnation.send.iss
        congestion.Repair.Partial = ok cg)
      (refreshColdMask : conn.Conn.refresh_cold_mask iR iM eR eM
        (synSentRow started receiveMss sendMss cg) = ok refreshed) :
      OpenActiveRun self ends now generation (.Ok (), { refreshed with changed := true })

theorem open_active_to_run {self : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {r : core.result.Result Unit user.CallError × conn.Conn B E}
    (h : user.Conn.open_active iR iM eR eM self ends now generation = ok r) :
    OpenActiveRun iR iM eR eM self ends now generation r := by
  unfold user.Conn.open_active at h
  cases open_active_with_mtu_to_run iR iM eR eM h with
  | refused refusal => exact .refused refusal
  | opened refusal resetSettings pseudoConst addLocal addRemote maxSegmentLen startSending
      congestionOpened refreshColdMask =>
    obtain ⟨h1, h2⟩ := default_mss_zero_eq ends.network
    rw [h2] at congestionOpened
    rw [h2, h1] at refreshColdMask
    exact .opened refusal resetSettings pseudoConst addLocal addRemote maxSegmentLen startSending
      (Prod.eta (defaultMssPair ends.network)).symm congestionOpened refreshColdMask

theorem open_active_of_run {self : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {r : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : OpenActiveRun iR iM eR eM self ends now generation r) :
    user.Conn.open_active iR iM eR eM self ends now generation = ok r := by
  unfold user.Conn.open_active
  apply open_active_with_mtu_of_run iR iM eR eM
  cases run with
  | refused refusal => exact .refused refusal
  | @opened _ _ _ _ _ _ _ receiveMss sendMss _ refusal resetSettings pseudoConst addLocal addRemote
      maxSegmentLen startSending mssFor congestionOpened refreshColdMask =>
    obtain ⟨h1, h2⟩ := default_mss_zero_eq ends.network
    have hrm : receiveMss = deviceMss ends.network 0#u32 := by
      rw [h1]; exact congrArg Prod.fst mssFor
    have hsm : sendMss = lesser (defaultSendMss ends.network) (deviceMss ends.network 0#u32) := by
      rw [h2]; exact congrArg Prod.snd mssFor
    rw [hsm] at congestionOpened
    rw [hrm, hsm] at refreshColdMask
    exact .opened refusal resetSettings pseudoConst addLocal addRemote maxSegmentLen startSending
      congestionOpened refreshColdMask

/-- `open_active`, stated once: a run answers `r` exactly when `OpenActiveRun` says so. -/
theorem open_active_effect (self : conn.Conn B E) (ends : conn.Ends) (now generation : U64)
    (r : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.open_active iR iM eR eM self ends now generation = ok r ↔
      OpenActiveRun iR iM eR eM self ends now generation r :=
  ⟨open_active_to_run iR iM eR eM, open_active_of_run iR iM eR eM⟩

end TcpEffect
