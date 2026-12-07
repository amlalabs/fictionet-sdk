import Library
import FictionetLayerTcp

/-! # `Conn::open_active`, the one place proofs read it

`open_active` is the row's half of an active OPEN (RFC 9293 section
3.10.1). A refused OPEN answers the refusal and leaves the row as it was.
Otherwise the row's settings are reset, it takes the connection's ends, the
checksum base of its four-tuple (`pseudo_const` of the network plus both
ports) and the network's largest segment, and starts sending
(`start_sending`); then it enters SYN-SENT with the MSS pair of the network
(`mss_for`), a fresh congestion state (`Congestion::opened`), an empty
receive side at `CYCLE`, no reports and no saved incarnation, and its cold
mask refreshed (`refresh_cold_mask`). The answer is `Ok` and the row is
marked changed.

`open_active_effect` states a run as `OpenActiveRun`. It is the only proof
that unfolds `user.Conn.open_active`. Read a run with
`cases (open_active_effect …).mp h with | refused refusal => … | opened … => …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `start_sending` gets: the reset row with the connection's ends, the
checksum base and largest segment of its four-tuple, opened actively, owing
a pull, no recovery exit, at `now` and in `generation`. -/
abbrev activeRow (reset : conn.Conn B E) (ends : conn.Ends) (baseSum : U64) (maxLen : Usize)
    (now generation : U64) :
    conn.Conn B E :=
  { reset with
    incarnation := { reset.incarnation with
      ends, tx_base_sum := baseSum, tx_max_len := maxLen, opened := .Active }
    recovery_exit := none, owes := true, now, generation }

/-- The row `refresh_cold_mask` gets: the started row in SYN-SENT with the
network's MSS pair, the congestion state `cg`, an empty receive side at
`CYCLE`, no reports and no saved incarnation. -/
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
    reopen := { saved := none, from_tw := false, prev_max := seq.CYCLE } }

/-- What a run of `open_active` answered. -/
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
      (mssFor : user.Conn.mss_for iR iM eR eM ends.network = ok (receiveMss, sendMss))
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
    obtain ⟨⟨receiveMss, sendMss⟩, mssFor, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨cg, congestionOpened, h⟩ := bind_ok_inv h
    obtain ⟨refreshed, refreshColdMask, h⟩ := bind_ok_inv h
    cases Result.ok_injective h
    exact .opened refusal resetSettings pseudoConst addLocal addRemote maxSegmentLen startSending
      mssFor congestionOpened refreshColdMask

theorem open_active_of_run {self : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {r : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : OpenActiveRun iR iM eR eM self ends now generation r) :
    user.Conn.open_active iR iM eR eM self ends now generation = ok r := by
  unfold user.Conn.open_active
  cases run with
  | refused refusal => simp only [refusal, bind_ok]
  | opened refusal resetSettings pseudoConst addLocal addRemote maxSegmentLen startSending mssFor
      congestionOpened refreshColdMask =>
    simp only [activeRow, synSentRow] at startSending refreshColdMask
    simp only [refusal, resetSettings, pseudoConst, lift, addLocal, addRemote, maxSegmentLen,
      startSending, mssFor, uncurry_apply_pair, congestionOpened, refreshColdMask, bind_ok]

/-- `open_active`, stated once: a run answers `r` exactly when `OpenActiveRun` says so. -/
theorem open_active_effect (self : conn.Conn B E) (ends : conn.Ends) (now generation : U64)
    (r : core.result.Result Unit user.CallError × conn.Conn B E) :
    user.Conn.open_active iR iM eR eM self ends now generation = ok r ↔
      OpenActiveRun iR iM eR eM self ends now generation r :=
  ⟨open_active_to_run iR iM eR eM, open_active_of_run iR iM eR eM⟩

end TcpEffect
