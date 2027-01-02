import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import TcpLayer.Lemmas.Cookie.Tag

/-! # The facts of a SYN-RECEIVED row whose SYN,ACK has not gone (`TcpLayerTopHandshakeSynRecvUnsentEnv`)

`UnsentEnv`: the facts of a SYN-RECEIVED row `c` with SND.MAX = SND.UNA =
ISS and of the log `p` (agreement `a`, receive state `rs`) it stands for,
that the reading of its arrival uses. They are `SynRecvEnv`'s without the
send-sequence fields (`snd_sync` holds only once SND.ISS < SND.MAX) and
without the timestamp ones (Timestamps are not in force before the SYN,ACK,
`TcpLayerTopHandshakeSynRecvUnsentRfc.tsOkNow_unsent`), with the log's lack
of a SYN of ours (`syns`) and the window's bound (`wnd_bound`) in their
place.

`unsentEnv_of_slot` gives them for a slot's row from `RowsInv`, `HostReads`
and `RowMatchesInc` (as `TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot`
does for a row whose SYN,ACK went), with its clock moved forward to any `n`
at or past its own, given `hwnd`: RCV.WND is at most 65535 before the SYN,ACK
has gone (`accept_syn`'s `offer_syn_window`), which the invariant does not
carry.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvUnsentEnv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}

/-- The facts of a SYN-RECEIVED row `c` whose SYN,ACK has not gone and of the
log `p` (agreement `a`, receive state `rs`) it stands for. -/
structure UnsentEnv (deviceMtu : Aeneas.Std.U32) (c : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState) : Prop where
  state : c.state = .SynReceived
  /-- SND.MAX = ISS: the SYN,ACK has not gone. -/
  max_iss : c.send.max = c.send.iss
  /-- SND.UNA is ISS in SYN-RECEIVED (`RowsInv.syn_una_iss_sync`). -/
  una_iss : c.send.una = c.send.iss
  send_lim : c.send.max.val < seq.LIMIT.val
  recv_cycle : seq.CYCLE.val ≤ c.recv.irs.val
  recv_irs_nxt : c.recv.irs.val ≤ c.recv.next.val
  irs_near : c.recv.next.val - c.recv.irs.val ≤ 2147483648
  recv_nxt_lim : c.recv.next.val < seq.LIMIT.val
  recv_win : c.recv.edge.val - c.recv.next.val ≤ 1073741824
  /-- `RowsInv.cold_mask_sound`. -/
  cold : ColdMaskSound c
  /-- `RowsInv.slot_wf`. -/
  challenge_le : c.challenge.count.val ≤ c.settings.challenge_limit.val
  /-- `RowMatchesInc.phase_eq`. -/
  phase : phase a p = .synReceived
  /-- `RowMatchesInc.state_sync`. -/
  time_wait : timeWait a p = false
  /-- `RowMatchesInc.syn_recv_passive`. -/
  passive : passiveOpen p = true ↔ c.opened = .Passive
  /-- The native passive return predicate reads the same history as `relistens`. -/
  relistens_row : TcpProtoSpec.relistens a p = TcpLayerReturnsToListen.returnsToListen c
  /-- `RowMatchesInc.agreed_sync`. -/
  paws : a.pawsEnabled = true
  /-- `RowMatchesInc.unsent_syn_no_syns`. -/
  syns : ourSyns p = []
  peer_irs : ∃ peer, peerSyn p = some peer ∧ peer.seg.header.seq = UInt32.ofNat c.recv.irs.val
  retry_listener : TcpLayerReturnsToListen.returnsToListen c = true ↔
    relistens a p = true ∧ reopenedLog p = false
  /-- The log's endpoint trace. -/
  lr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs
  /-- `RowMatchesInc.rcv_sync`. -/
  rcv : receiveState a p = some rs
  /-- `RowMatchesInc.rcv_sync`. -/
  rcv_next : rs.next = rxRcvNxt c
  /-- Every announced window, from RCV.NXT on, is inside the current one. -/
  windows : ∀ sa ∈ sentAcks a p, ∀ w, remainingWindow (rxRcvNxt c) sa = some w →
    w.1 = rxRcvNxt c ∧ w.2 ≤ rxRcvWnd c
  /-- RCV.WND fits the unscaled window field. -/
  wnd_bound : rxRcvWnd c ≤ 65535
  /-- `RowMatchesInc.window_offered`: nothing of ours has gone but resets. -/
  offered : RcvWndOffered 65535 a p (rxRcvNxt c) (rxRcvWnd c)
  /-- `RowMatchesInc.invalid_ack_sync`. -/
  invalid_ack_sync : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
    match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) a p with
    | none => c.incarnation.recv_cold.invalid_ack_at = seq.FAR
    | some t => c.incarnation.recv_cold.invalid_ack_at.val = t

/-- The receive-side bounds the native arrival reads. -/
theorem UnsentEnv.recv_bounds {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : UnsentEnv deviceMtu c a p rs) :
    4294967296 ≤ c.recv.next.val ∧ c.recv.next.val < 2 ^ 62 ∧
      c.recv.edge.val - c.recv.next.val ≤ 1073741824 := by
  have h1 : seq.CYCLE.val ≤ c.recv.irs.val := env.recv_cycle
  have h2 : c.recv.irs.val ≤ c.recv.next.val := env.recv_irs_nxt
  have h3 : c.recv.next.val < seq.LIMIT.val := env.recv_nxt_lim
  have hc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hl : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  rw [hc] at h1
  rw [hl] at h3
  exact ⟨by omega, h3, env.recv_win⟩

/-- ISS (= SND.MAX) is below `2^62`. -/
theorem UnsentEnv.iss_lt {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : UnsentEnv deviceMtu c a p rs) : c.send.iss.val < 2 ^ 62 := by
  have h := env.send_lim
  have hl : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  rw [hl, env.max_iss] at h
  exact h

/-- `effectiveRcvWnd` of a decision on the row is RCV.WND. -/
theorem UnsentEnv.eff_wnd {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : UnsentEnv deviceMtu c a p rs) (x : Rx) (hn : x.d.rcvNxt = rxRcvNxt c) (hw : x.d.rcvWnd = rxRcvWnd c) :
    effectiveRcvWnd a p x = rxRcvWnd c := by
  rw [← hw]
  apply TcpLayerTopDataProcRecvOk.effectiveRcvWnd_eq_of_remainingWindow_le
  rw [hn, hw]
  exact env.windows

variable {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem unsentEnv_of_slot
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (onlyLogged : OnlyLogged (toHostLog l))
    (hslot : SlotSome mem s i row)
    (hsr : row.state = .SynReceived)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hunsent : row.send.max.val ≤ row.send.iss.val)
    (hwnd : row.recv.edge.val - row.recv.next.val ≤ 65535)
    (n : U64) :
    ∃ rs, UnsentEnv deviceMtu { row with now := n } inc.agreed inc.proto rs := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hsr]; intro h; cases h
  have hwf := hRows.slot_wf i row hslot
  have hchal := hwf.challenge_le
  have hY := hwf.connected
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, -, -, -, -, -,
    hirs_lo, hirs_nxt, hnxt_edge, hW_le, -, hedge_lim, -⟩ := hY hft
  have hmax : row.send.max = row.send.iss := UScalar.eq_of_val_eq (by omega)
  have hph : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hsr]
  have htw : timeWait inc.agreed inc.proto = false := by
    rw [(hm.state_sync hft).1, hsr]
  obtain ⟨rs, hrs, hrs_nxt, -, -, -, -, hrem, -⟩ := hm.rcv_sync hft hnss
  obtain ⟨-, -, -, -, hpaws, -⟩ := hm.agreed_sync hft hnss
  obtain ⟨net0, -, -, het0⟩ :=
    (hR.1 (slotRecordId i row) hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hvu : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key net0 0
      inc.agreed inc.proto := het0.2.2.2.2.1
  have huna : row.send.una = row.send.iss := (hRows.syn_una_iss_sync i row hslot hft).1 (Or.inr hsr)
  have back := relistens_of_row hm hsr
    (TcpLayerTopNoWireClose.no_wire_close_of_hostReads hR onlyLogged hm.in_names
      (List.mem_of_getLast? hlast))
  obtain ⟨syns, _, unset⟩ := hm.unsent_syn_no_syns hft (by rw [hmax])
  obtain ⟨peer, recorded⟩ := Option.isSome_iff_exists.mp
    (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr inc.agreed inc.proto hph)
  obtain ⟨_, _, irs⟩ := unset peer recorded rfl
  refine ⟨rs, ?_⟩
  exact
    { state := hsr
      max_iss := hmax
      una_iss := huna
      send_lim := hmax_lim
      recv_cycle := hirs_lo
      recv_irs_nxt := hirs_nxt
      irs_near := TcpLayerTopHandshakeSynRecv.recv_cursor_near_irs hph (hm.recv_buf_bytes hft hnss).2.1
      recv_nxt_lim := hnxt_edge.trans_lt (Nat.lt_of_lt_of_le hedge_lim (Nat.sub_le _ _))
      recv_win := hW_le
      cold := hRows.cold_mask_sound i row hslot
      challenge_le := hchal
      phase := hph
      time_wait := htw
      passive := hm.syn_recv_passive hsr
      relistens_row := back
      paws := hpaws
      syns := syns
      peer_irs := ⟨peer, recorded, irs⟩
      retry_listener := retry_listener_of_row (row := row) back (hm.syn_recv_reopen_log hsr)
      lr_le := fun tc htc =>
        (TcpLayerTopDataProcRecvOk.tsState_lastRecord_le_lastSegment _ _ hvu.2.2.2.2.2.2.1 tc htc).1
      rcv := hrs
      rcv_next := hrs_nxt
      windows := hrem
      wnd_bound := by
        show row.recv.edge.val - row.recv.next.val ≤ 65535
        omega
      offered := by
        have offered := hm.window_offered hft hnss rs hrs
        rw [unsentSpace, ite_eq_left syns, hrs_nxt] at offered
        exact offered
      invalid_ack_sync := hm.invalid_ack_sync hft }

#print axioms UnsentEnv.recv_bounds
#print axioms UnsentEnv.iss_lt
#print axioms UnsentEnv.eff_wnd
#print axioms unsentEnv_of_slot

end TcpLayerTopHandshakeSynRecvUnsentEnv
