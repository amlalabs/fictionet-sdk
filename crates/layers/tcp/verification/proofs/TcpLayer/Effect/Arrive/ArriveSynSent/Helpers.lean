import FictionetLayerTcp.Groups.arrive_Conn_echoes_unsent
import TcpLayer.Effect.Arrive.EchoesUnsent
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.OfferSynWindow
import Library
import FictionetLayerTcp.Groups.arrive_Conn_arrive_syn_sent
import FictionetLayerTcp.Groups.arrive_Conn_mark_crossed_syn
import TcpLayer.Effect.Output.StartWait

/-! # `Conn::arrive_syn_sent`, the one place proofs read it

`arrive.Conn.arrive_syn_sent self mss window_scale sack_permitted seg bytes shift`
handles an incoming segment in `SYN-SENT` (RFC 9293 section 3.10.7.3):

1. If `ACK` is set, `seg.ack` is lifted from `SND.UNA`:
   - If `ack ≤ SND.ISS` or `ack > SND.MAX`, `arrive.reset_for seg` answers and
     `owes` is set to `true`.
   - Else if `echoes_unsent` is true, `arrive.reset_for seg` answers while
     keeping `owes := true`.
   - Otherwise `ack ∈ (SND.ISS, SND.MAX]`, `echoesUnsent self seg.stamps = false`,
     and `ack` is acceptable when `SND.UNA < ack`.
2. If `RST` is set:
   - With an acceptable `ACK`, `arrive.Conn.reset` resets `{ self with owes := true }`
     and answers `Reply.None`.
   - Otherwise, `Reply.None` and `{ self with owes := true }` are returned.
3. If `SYN` is clear, `Reply.None` and `{ self with owes := true }` are returned.
4. If `SYN` is set:
   - `send_mss_for` selects the send MSS; if `0`, `{ self with owes := true }` is
     reset when `ACK` was acceptable, and `arrive.reset_for seg` answers.
   - Otherwise, the shared handshake step (`SynSentHandshake`) marks the row heard,
     sets `RCV.IRS`/`RCV.NXT`, negotiates options via `agree`, preserves `Timeout`
     recovery when a resent SYN arrives without an acceptable ACK, negotiates ECN,
     and refreshes the cold mask.
   - With an acceptable `ACK`, the row moves to `ESTABLISHED` via `syn_acked` and
     `offer_syn_window`, running `arrive_text` when `URG`, text, or `FIN` is present.
   - Otherwise, the row moves to `SYN-RECEIVED` and sets `ack_owed`, `SND.NXT := SND.ISS`,
     and `SND.WL2 := CYCLE + u64::from(seg.ack)`.

`arrive_syn_sent_effect` states a run as `ArriveSynSentRun`. This is the only
file that unfolds `arrive.Conn.arrive_syn_sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Outcome of the `SYN-SENT` acknowledgment and timestamp-echo checks before
`RST`/`SYN` inspection: either `ACK` is clear (`ack_acceptable = false`), or
`ACK` is set, `seq.lift_seq` places it in `(SND.ISS, SND.MAX]`, its timestamp
echo is not unsent (`echoesUnsent self stamps = false`), and
`ack_acceptable = decide (SND.UNA < ack)`. -/
inductive SynSentAckStatus (self : conn.Conn B E) (flags : U8) (wire_ack : U32)
    (stamps : Option (U32 × U32)) : Bool → Prop
  /-- `ACK` is clear: no acknowledgment is acceptable. -/
  | no_ack (no_ack : (flags &&& arrive.ACK) = 0#u8) :
      SynSentAckStatus self flags wire_ack stamps false
  /-- `ACK` is set, lifted into `(SND.ISS, SND.MAX]`, and carries no unsent
  timestamp echo: acceptable when above `SND.UNA`. -/
  | ack {ack : U64}
      (is_ack : (flags &&& arrive.ACK) ≠ 0#u8)
      (lift_ok : seq.lift_seq self.incarnation.send.una wire_ack = ok ack)
      (gt_iss : self.incarnation.send.iss < ack)
      (le_max : ack ≤ self.incarnation.send.max)
      (echo_ok : echoesUnsent self stamps = false) :
      SynSentAckStatus self flags wire_ack stamps (decide (self.incarnation.send.una < ack))

/-- Every `SYN-SENT` acknowledgment status determines the same `ack_acceptable` boolean. -/
theorem SynSentAckStatus.det {self : conn.Conn B E} {flags : U8} {wire_ack : U32}
    {stamps : Option (U32 × U32)} {b1 b2 : Bool}
    (h1 : SynSentAckStatus self flags wire_ack stamps b1)
    (h2 : SynSentAckStatus self flags wire_ack stamps b2) : b1 = b2 := by
  match h1 with
  | .no_ack (no_ack := hna1) =>
    match h2 with
    | .no_ack .. => rfl
    | .ack (is_ack := ha2) .. => exact absurd hna1 ha2
  | .ack (is_ack := ha1) (lift_ok := hl1) .. =>
    match h2 with
    | .no_ack (no_ack := hna2) => exact absurd hna2 ha1
    | .ack (lift_ok := hl2) .. =>
      cases Library.ok_inj (hl1.symm.trans hl2)
      rfl

/-- Row passed to `arrive.Conn.agree` after marking `self` heard and initializing
`last_ack_sent`, `recv.next`, `recv.edge`, `recv.irs`, `recv.urgent`, and
`recv_cold.consumed`. -/
def synSentAgreeInput (self1 : conn.Conn B E) (irs rcv_next : U64) : conn.Conn B E :=
  { self1 with
    incarnation := { self1.incarnation with
      last_ack_sent := rcv_next,
      recv := { self1.incarnation.recv with
        next := rcv_next, edge := rcv_next, irs := irs, urgent := rcv_next },
      recv_cold := { self1.incarnation.recv_cold with consumed := rcv_next } } }

/-- Row after `agree`: keeps `congestion.Recovery.Timeout` if `self1` had resent
its SYN and the incoming segment carried no acceptable ACK. -/
def synSentAfterAgree (self1 self2 : conn.Conn B E) (ack_acceptable : Bool) : conn.Conn B E :=
  if (match self1.incarnation.congestion.recovery with | .Timeout => true | _ => false) &&
      (¬ ack_acceptable) then
    { self2 with incarnation := { self2.incarnation with
      congestion := { self2.incarnation.congestion with recovery := congestion.Recovery.Timeout } } }
  else self2

/-- Row passed to `refresh_cold_mask` after ECN negotiation on `self3`. -/
def synSentEcnInput (self3 : conn.Conn B E) (flags : U8) (ack_acceptable : Bool) :
    conn.Conn B E :=
  let ecn_enabled := match self3.incarnation.ecn.enabled with | .Off => false | .On => true
  let has_ece := (flags &&& arrive.ECE) != 0#u8
  let has_cwr := (flags &&& arrive.CWR) != 0#u8
  let agreed' :=
    if ecn_enabled &&
        (((has_ece && (¬ has_cwr)) && ack_acceptable) ||
          ((has_ece && has_cwr) && (¬ ack_acceptable))) then
      { self3.incarnation.agreed with ecn := conn.Ecn.On }
    else self3.incarnation.agreed
  { self3 with incarnation := { self3.incarnation with agreed := agreed' } }

/-- Row passed to `syn_acked` when an acceptable `SYN,ACK` moves to `ESTABLISHED`. -/
def synSentSynAckedInput (self4 : conn.Conn B E) (seg : arrive.Seg) (ack1 : U64) :
    conn.Conn B E :=
  let win := core.convert.num.FromU64U16.from seg.window
  let send_next := if self4.incarnation.send.next < ack1 then ack1 else self4.incarnation.send.next
  { self4 with incarnation := { self4.incarnation with
    state := conn.State.Established, has_rx_ack_window := true, last_rx_ack_window := seg.window,
    send := { self4.incarnation.send with
      una := ack1, next := send_next, window := win,
      wl1 := self4.incarnation.recv.irs, wl2 := ack1, max_window := win, taken := win,
      edge := core.num.U64.saturating_add ack1 win } } }

/-- A crossing SYN gives the receive window's origin after our SYN was sent. -/
def synSentCrossingEdge (self4 : conn.Conn B E) : Result U64 :=
  if self4.incarnation.send.iss < self4.incarnation.send.max then
    synWindowEdge iR iM eR eM self4
  else
    ok self4.incarnation.recv.edge

/-- Row passed to `refresh_cold_mask` when a `SYN` moves to `SYN-RECEIVED`. -/
def synSentSynReceivedInput (self4 : conn.Conn B E) (window : U16) (edge : U64) : conn.Conn B E :=
  let win := core.convert.num.FromU64U16.from window
  let crossing :=
    if self4.incarnation.send.iss < self4.incarnation.send.max then conn.Crossing.Awaited
    else conn.Crossing.Settled
  let first_syn_ack :=
    if self4.incarnation.send.iss < self4.incarnation.send.max then conn.FirstSynAck.Owed
    else self4.incarnation.send_cold.first_syn_ack
  { self4 with incarnation := { self4.incarnation with
    state := conn.State.SynReceived,
    recv := { self4.incarnation.recv with edge := edge },
    send := { self4.incarnation.send with
      window := win, wl1 := self4.incarnation.recv.irs, max_window := win, taken := win,
      edge := if self4.incarnation.send.iss < self4.incarnation.send.max then
          core.num.U64.saturating_add self4.incarnation.send.una win
        else self4.incarnation.send.edge },
    send_cold := { self4.incarnation.send_cold with
      crossing := crossing, first_syn_ack := first_syn_ack } } }

/-- Final `SYN-RECEIVED` row after setting `ack_owed`, `SND.NXT`, and `SND.WL2`. -/
def synSentSynReceivedOutput (self5 : conn.Conn B E) (wl2 : U64) : conn.Conn B E :=
  { self5 with incarnation := { self5.incarnation with
    ack_owed := true,
    send := { self5.incarnation.send with next := self5.incarnation.send.iss, wl2 := wl2 } } }

/-- Shared negotiation prefix of `arrive_syn_sent` once `send_mss_for` returns
a nonzero MSS: marks the row heard, sets `RCV.IRS` and `RCV.NXT`, negotiates
options via `agree`, restores `Timeout` recovery when needed, negotiates ECN,
and refreshes the cold mask. -/
inductive SynSentHandshake (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8) (ack_acceptable : Bool) (self4 : conn.Conn B E) : Prop
  /-- Successful handshake negotiation prefix producing `self4`. -/
  | intro {self1 : conn.Conn B E} {irs rcv_next : U64} {self2 : conn.Conn B E}
      (heard_ok : alive.Conn.heard iR iM eR eM { self with owes := true } self.now = ok self1)
      (irs_ok : seq.CYCLE + core.convert.num.FromU64U32.from seg.seq = ok irs)
      (next_ok : irs + 1#u64 = ok rcv_next)
      (agree_ok : arrive.Conn.agree iR iM eR eM (synSentAgreeInput self1 irs rcv_next)
        mss window_scale seg.stamps sack_permitted shift = ok self2)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (synSentEcnInput (synSentAfterAgree self1 self2 ack_acceptable) seg.flags ack_acceptable) =
        ok self4) :
      SynSentHandshake self mss window_scale sack_permitted seg shift ack_acceptable self4

/-- What a run of `arrive.Conn.arrive_syn_sent` produces. -/
inductive ArriveSynSentRun (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) :
    arrive.Reply × conn.Conn B E → Prop
  /-- `ACK` is set and falls outside `(SND.ISS, SND.MAX]`: sends a reset via
  `reset_for` and sets `owes := true`. -/
  | unacceptable_ack {ack : U64} {reply : arrive.Reply}
      (is_ack : (seg.flags &&& arrive.ACK) ≠ 0#u8)
      (lift_ok : seq.lift_seq self.incarnation.send.una seg.ack = ok ack)
      (out_of_range : ack ≤ self.incarnation.send.iss ∨ self.incarnation.send.max < ack)
      (reset_for_ok : arrive.reset_for seg = ok reply) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (reply, { self with owes := true })
  /-- An in-range `ACK` that echoes an unsent timestamp answers through
  `reset_for` and keeps `owes := true`. -/
  | unsent_echo {ack : U64} {reply : arrive.Reply}
      (is_ack : (seg.flags &&& arrive.ACK) ≠ 0#u8)
      (lift_ok : seq.lift_seq self.incarnation.send.una seg.ack = ok ack)
      (gt_iss : self.incarnation.send.iss < ack)
      (le_max : ack ≤ self.incarnation.send.max)
      (unsent : echoesUnsent self seg.stamps = true)
      (reset_for_ok : arrive.reset_for seg = ok reply) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (reply, { self with owes := true })
  /-- `RST` is set with an acceptable `ACK`: resets `{ self with owes := true }`. -/
  | rst_reset {out : conn.Conn B E}
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps true)
      (is_rst : (seg.flags &&& arrive.RST) ≠ 0#u8)
      (reset_ok : arrive.Conn.reset iR iM eR eM { self with owes := true } = ok out) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (arrive.Reply.None, out)
  /-- `RST` is set without an acceptable `ACK`: drops the segment with `owes := true`. -/
  | rst_ignored
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps false)
      (is_rst : (seg.flags &&& arrive.RST) ≠ 0#u8) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (arrive.Reply.None, { self with owes := true })
  /-- `RST` and `SYN` are both clear: drops the segment with `owes := true`. -/
  | no_syn {ack_acceptable : Bool}
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps ack_acceptable)
      (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (no_syn : (seg.flags &&& arrive.SYN) = 0#u8) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (arrive.Reply.None, { self with owes := true })
  /-- `SYN` is set with an acceptable `ACK`, but `send_mss_for` returns `0`:
  resets `{ self with owes := true }` and replies via `reset_for`. -/
  | zero_mss_reset {out : conn.Conn B E} {reply : arrive.Reply}
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps true)
      (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
      (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
        seg.stamps.isSome = ok 0#u64)
      (reset_ok : arrive.Conn.reset iR iM eR eM { self with owes := true } = ok out)
      (reset_for_ok : arrive.reset_for seg = ok reply) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift (reply, out)
  /-- `SYN` is set without an acceptable `ACK`, and `send_mss_for` returns `0`:
  keeps `{ self with owes := true }` and replies via `reset_for`. -/
  | zero_mss_keep {reply : arrive.Reply}
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps false)
      (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
      (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
        seg.stamps.isSome = ok 0#u64)
      (reset_for_ok : arrive.reset_for seg = ok reply) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (reply, { self with owes := true })
  /-- `SYN,ACK` with acceptable `ACK` and nonzero MSS, and no `URG`, text, or `FIN`:
  transitions to `ESTABLISHED` via `syn_acked` and `offer_syn_window`. -/
  | established {mss_val : U64} {self4 : conn.Conn B E} {ack1 : U64}
      {self5 self6 : conn.Conn B E}
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps true)
      (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
      (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
        seg.stamps.isSome = ok mss_val)
      (mss_ne : mss_val ≠ 0#u64)
      (handshake : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift
        true self4)
      (ack1_ok : seq.lift_seq self4.incarnation.send.una seg.ack = ok ack1)
      (syn_acked_ok : arrive.Conn.syn_acked iR iM eR eM (synSentSynAckedInput self4 seg ack1)
        seg = ok self5)
      (offer_syn_window_ok : arrive.Conn.offer_syn_window iR iM eR eM
        { self5 with incarnation := { self5.incarnation with ack_owed := true }, changed := true } =
        ok self6)
      (no_urg : (seg.flags &&& arrive.URG) = 0#u8)
      (no_text : seg.text = 0#usize)
      (no_fin : (seg.flags &&& arrive.FIN) = 0#u8) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (arrive.Reply.None, self6)
  /-- `SYN,ACK` with acceptable `ACK` and nonzero MSS, with `URG`, text, or `FIN`:
  transitions to `ESTABLISHED` and processes the rest via `arrive_text`. -/
  | established_text {mss_val : U64} {self4 : conn.Conn B E} {ack1 : U64}
      {self5 self6 self7 : conn.Conn B E}
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps true)
      (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
      (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
        seg.stamps.isSome = ok mss_val)
      (mss_ne : mss_val ≠ 0#u64)
      (handshake : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift
        true self4)
      (ack1_ok : seq.lift_seq self4.incarnation.send.una seg.ack = ok ack1)
      (syn_acked_ok : arrive.Conn.syn_acked iR iM eR eM (synSentSynAckedInput self4 seg ack1)
        seg = ok self5)
      (offer_syn_window_ok : arrive.Conn.offer_syn_window iR iM eR eM
        { self5 with incarnation := { self5.incarnation with ack_owed := true }, changed := true } =
        ok self6)
      (has_text_or_ctrl : (seg.flags &&& arrive.URG) ≠ 0#u8 ∨ 0#usize < seg.text ∨
        (seg.flags &&& arrive.FIN) ≠ 0#u8)
      (arrive_text_ok : arrive.Conn.arrive_text iR iM eR eM self6 seg bytes = ok self7) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (arrive.Reply.None, self7)
  /-- `SYN` without an acceptable `ACK` and nonzero MSS: moves to `SYN-RECEIVED`. -/
  | syn_received {mss_val : U64} {self4 self5 : conn.Conn B E} {edge wl2' : U64}
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps false)
      (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
      (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
        seg.stamps.isSome = ok mss_val)
      (mss_ne : mss_val ≠ 0#u64)
      (handshake : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift
        false self4)
      (edge_ok : synSentCrossingEdge iR iM eR eM self4 = ok edge)
      (refresh2_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (synSentSynReceivedInput self4 seg.window edge) = ok self5)
      (wl2_ok : seq.CYCLE + core.convert.num.FromU64U32.from seg.ack = ok wl2') :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (arrive.Reply.None, synSentSynReceivedOutput self5 wl2')

theorem synSentAckStatus_cases {self : conn.Conn B E} {flags : U8} {wire_ack : U32}
    {stamps : Option (U32 × U32)} {b : Bool}
    (h : SynSentAckStatus self flags wire_ack stamps b) :
    ((flags &&& arrive.ACK) = 0#u8 ∧ b = false) ∨
      (∃ ack, (flags &&& arrive.ACK) ≠ 0#u8 ∧
        seq.lift_seq self.incarnation.send.una wire_ack = ok ack ∧
        self.incarnation.send.iss < ack ∧ ack ≤ self.incarnation.send.max ∧
        echoesUnsent self stamps = false ∧
        b = decide (self.incarnation.send.una < ack)) := by
  cases h with
  | no_ack hna => exact Or.inl ⟨hna, rfl⟩
  | ack ha hl hgt hle he => exact Or.inr ⟨_, ha, hl, hgt, hle, he, rfl⟩


namespace ArriveSynSentInternal

def recoveryIsTimeout : congestion.Recovery → Bool
  | .Timeout => true
  | _ => false

def ecnIsOn : conn.Ecn → Bool
  | .On => true
  | .Off => false

theorem match_recovery_eq (self1 : conn.Conn B E) :
    (match self1.incarnation.congestion.recovery with
    | congestion.Recovery.None => ok (congestion.Recovery.None, false)
    | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, false)
    | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, true)) =
      ok (self1.incarnation.congestion.recovery,
        recoveryIsTimeout self1.incarnation.congestion.recovery) := by
  cases self1.incarnation.congestion.recovery <;> rfl

theorem match_ecn_eq (self3 : conn.Conn B E) :
    (match self3.incarnation.ecn.enabled with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)) =
      ok (self3.incarnation.ecn.enabled, ecnIsOn self3.incarnation.ecn.enabled) := by
  cases self3.incarnation.ecn.enabled <;> rfl

theorem if_ok_eq {α : Type _} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b) = ok (if c then a else b) := by
  split <;> rfl

theorem agreeInput_eta (self1 : conn.Conn B E) (irs rcv_next : U64) :
    ({ self1 with
      incarnation :=
        { self1.incarnation with
          last_ack_sent := rcv_next,
          recv :=
            { self1.incarnation.recv with
              next := rcv_next, edge := rcv_next, irs := irs, urgent := rcv_next },
          congestion := { self1.incarnation.congestion with
            recovery := self1.incarnation.congestion.recovery },
          recv_cold := { self1.incarnation.recv_cold with consumed := rcv_next } } } :
      conn.Conn B E) = synSentAgreeInput self1 irs rcv_next := rfl

theorem afterAgree_eq (self1 self2 : conn.Conn B E) (ack_acceptable : Bool) :
    (if (recoveryIsTimeout self1.incarnation.congestion.recovery && (¬ ack_acceptable)) = true then
      { self2 with
        incarnation :=
          { self2.incarnation with
            congestion :=
              { self2.incarnation.congestion with
                recovery := congestion.Recovery.Timeout } } }
    else self2) = synSentAfterAgree self1 self2 ack_acceptable := by
  unfold synSentAfterAgree recoveryIsTimeout
  cases self1.incarnation.congestion.recovery <;> rfl

theorem ecnIsOn_eq (e : conn.Ecn) :
    ecnIsOn e = (match e with | .Off => false | .On => true) := by
  cases e <;> rfl

theorem ecnInput_eq (self3 : conn.Conn B E) (flags : U8) (ack_acceptable : Bool) :
    { self3 with
      incarnation :=
        { self3.incarnation with
          agreed :=
            if (ecnIsOn self3.incarnation.ecn.enabled &&
                (((((flags &&& arrive.ECE) != 0#u8) && (¬ ((flags &&& arrive.CWR) != 0#u8))) &&
                    ack_acceptable) ||
                  ((((flags &&& arrive.ECE) != 0#u8) && ((flags &&& arrive.CWR) != 0#u8)) &&
                    (¬ ack_acceptable)))) = true then
              { self3.incarnation.agreed with ecn := conn.Ecn.On }
            else self3.incarnation.agreed,
          ecn := { self3.incarnation.ecn with enabled := self3.incarnation.ecn.enabled } } } =
      synSentEcnInput self3 flags ack_acceptable := by
  rw [ecnIsOn_eq]
  rfl

private theorem mark_crossed_syn_eq (row : conn.Conn B E) :
    arrive.Conn.mark_crossed_syn iR iM eR eM row = (do
      let edge ← synSentCrossingEdge iR iM eR eM row
      let sent := row.incarnation.send.iss < row.incarnation.send.max
      ok { row with
        incarnation.recv.edge := edge
        incarnation.send.edge := if sent then
          core.num.U64.saturating_add row.incarnation.send.una row.incarnation.send.window
        else row.incarnation.send.edge
        incarnation.send_cold.crossing := if sent then .Awaited else .Settled
        incarnation.send_cold.first_syn_ack := if sent then .Owed else row.incarnation.send_cold.first_syn_ack }) := by
  unfold arrive.Conn.mark_crossed_syn synSentCrossingEdge
  by_cases sent : row.incarnation.send.iss < row.incarnation.send.max
  · simp only [sent, ↓reduceIte, offer_syn_window_eq, Std.bind_assoc, bind_ok, lift]
  · simp only [sent, ↓reduceIte, bind_ok]

theorem synSentSynReceivedInput_step {α : Type _} (self4 : conn.Conn B E) (window : U16)
    (k : conn.Conn B E → Result α) :
    (do
      let marked ← arrive.Conn.mark_crossed_syn iR iM eR eM
        { self4 with
          incarnation.send.window := core.convert.num.FromU64U16.from window
          incarnation.send.wl1 := self4.incarnation.recv.irs
          incarnation.send.max_window := core.convert.num.FromU64U16.from window
          incarnation.send.taken := core.convert.num.FromU64U16.from window }
      let refreshed ← conn.Conn.refresh_cold_mask iR iM eR eM { marked with incarnation.state := .SynReceived }
      k refreshed) =
    (do
      let edge ← synSentCrossingEdge iR iM eR eM self4
      let refreshed ← conn.Conn.refresh_cold_mask iR iM eR eM (synSentSynReceivedInput self4 window edge)
      k refreshed) := by
  rw [mark_crossed_syn_eq]
  unfold synSentSynReceivedInput synSentCrossingEdge
  by_cases sent : self4.incarnation.send.iss < self4.incarnation.send.max
  · simp only [sent, ↓reduceIte, synWindowEdge_send]
    change Std.bind (Std.bind (synWindowEdge iR iM eR eM self4) _) _ =
      Std.bind (synWindowEdge iR iM eR eM self4) _
    simp only [Std.bind_assoc, Std.bind_ok]
    rfl
  · simp only [sent, ↓reduceIte]
    change Std.bind (Std.bind (ok _) _) _ = Std.bind (ok _) _
    simp only [Std.bind_ok]
    rfl

end ArriveSynSentInternal

end TcpEffect
