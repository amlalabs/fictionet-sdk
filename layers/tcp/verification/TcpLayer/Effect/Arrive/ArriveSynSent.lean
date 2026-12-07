import FictionetLayerTcp.Groups.arrive_Conn_echoes_unsent
import TcpLayer.Effect.Arrive.EchoesUnsent
import TcpLayer.Effect.Arrive.Has
import Library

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
     `offer_window`, running `arrive_text` when `URG`, text, or `FIN` is present.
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
      wl1 := self4.incarnation.recv.irs, wl2 := ack1, max_window := win } } }

/-- Row passed to `refresh_cold_mask` when a `SYN` moves to `SYN-RECEIVED`. -/
def synSentSynReceivedInput (self4 : conn.Conn B E) (window : U16) : conn.Conn B E :=
  let win := core.convert.num.FromU64U16.from window
  let crossing :=
    if self4.incarnation.send.iss < self4.incarnation.send.max then conn.Crossing.Awaited
    else conn.Crossing.Settled
  let first_syn_ack :=
    if self4.incarnation.send.iss < self4.incarnation.send.max then conn.FirstSynAck.Owed
    else self4.incarnation.send_cold.first_syn_ack
  { self4 with incarnation := { self4.incarnation with
    state := conn.State.SynReceived,
    send := { self4.incarnation.send with
      window := win, wl1 := self4.incarnation.recv.irs, max_window := win },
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
  transitions to `ESTABLISHED` via `syn_acked` and `offer_window`. -/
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
      (offer_window_ok : arrive.Conn.offer_window iR iM eR eM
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
      (offer_window_ok : arrive.Conn.offer_window iR iM eR eM
        { self5 with incarnation := { self5.incarnation with ack_owed := true }, changed := true } =
        ok self6)
      (has_text_or_ctrl : (seg.flags &&& arrive.URG) ≠ 0#u8 ∨ 0#usize < seg.text ∨
        (seg.flags &&& arrive.FIN) ≠ 0#u8)
      (arrive_text_ok : arrive.Conn.arrive_text iR iM eR eM self6 seg bytes = ok self7) :
      ArriveSynSentRun self mss window_scale sack_permitted seg bytes shift
        (arrive.Reply.None, self7)
  /-- `SYN` without an acceptable `ACK` and nonzero MSS: moves to `SYN-RECEIVED`. -/
  | syn_received {mss_val : U64} {self4 self5 : conn.Conn B E} {wl2' : U64}
      (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps false)
      (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
      (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
      (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
        seg.stamps.isSome = ok mss_val)
      (mss_ne : mss_val ≠ 0#u64)
      (handshake : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift
        false self4)
      (refresh2_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (synSentSynReceivedInput self4 seg.window) = ok self5)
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

private def recoveryIsTimeout : congestion.Recovery → Bool
  | .Timeout => true
  | _ => false

private def ecnIsOn : conn.Ecn → Bool
  | .On => true
  | .Off => false

private theorem match_recovery_eq (self1 : conn.Conn B E) :
    (match self1.incarnation.congestion.recovery with
    | congestion.Recovery.None => ok (congestion.Recovery.None, false)
    | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, false)
    | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, true)) =
      ok (self1.incarnation.congestion.recovery,
        recoveryIsTimeout self1.incarnation.congestion.recovery) := by
  cases self1.incarnation.congestion.recovery <;> rfl

private theorem match_ecn_eq (self3 : conn.Conn B E) :
    (match self3.incarnation.ecn.enabled with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)) =
      ok (self3.incarnation.ecn.enabled, ecnIsOn self3.incarnation.ecn.enabled) := by
  cases self3.incarnation.ecn.enabled <;> rfl

private theorem if_ok_eq {α : Type _} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b) = ok (if c then a else b) := by
  split <;> rfl

private theorem agreeInput_eta (self1 : conn.Conn B E) (irs rcv_next : U64) :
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

private theorem afterAgree_eq (self1 self2 : conn.Conn B E) (ack_acceptable : Bool) :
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

private theorem ecnIsOn_eq (e : conn.Ecn) :
    ecnIsOn e = (match e with | .Off => false | .On => true) := by
  cases e <;> rfl

private theorem ecnInput_eq (self3 : conn.Conn B E) (flags : U8) (ack_acceptable : Bool) :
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

private theorem synSentSynReceivedInput_step {α : Type _} (self4 : conn.Conn B E) (window : U16)
    (k : conn.Conn B E → Result α) :
    (do
      let (c, fsa) ←
        if self4.incarnation.send.iss < self4.incarnation.send.max then
          ok (conn.Crossing.Awaited, conn.FirstSynAck.Owed)
        else ok (conn.Crossing.Settled, self4.incarnation.send_cold.first_syn_ack)
      Std.bind
        (conn.Conn.refresh_cold_mask iR iM eR eM
          { self4 with
            incarnation :=
              { self4.incarnation with
                state := conn.State.SynReceived,
                send :=
                  { self4.incarnation.send with
                    window := core.convert.num.FromU64U16.from window,
                    wl1 := self4.incarnation.recv.irs,
                    max_window := core.convert.num.FromU64U16.from window },
                send_cold :=
                  { self4.incarnation.send_cold with crossing := c, first_syn_ack := fsa } } })
        k) =
      Std.bind
        (conn.Conn.refresh_cold_mask iR iM eR eM (synSentSynReceivedInput self4 window)) k := by
  unfold synSentSynReceivedInput
  by_cases h : self4.incarnation.send.iss < self4.incarnation.send.max <;>
    simp only [h, ↓reduceIte, bind_ok, uncurry_apply_pair]

private def synTail (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack_acceptable : Bool) :
    Result (arrive.Reply × conn.Conn B E) := do
  let b3 := core.option.Option.is_some seg.stamps
  let i ← arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss b3
  if i = 0#u64 then
    let self1 ←
      if ack_acceptable then arrive.Conn.reset iR iM eR eM { self with owes := true }
      else ok { self with owes := true }
    let r ← arrive.reset_for seg
    ok (r, self1)
  else
    let self1 ← alive.Conn.heard iR iM eR eM { self with owes := true } self.now
    let i1 ← lift (core.convert.num.FromU64U32.from seg.seq)
    let i2 ← seq.CYCLE + i1
    let i3 ← i2 + 1#u64
    let (r, syn_resent) ←
      match self1.incarnation.congestion.recovery with
      | congestion.Recovery.None => ok (congestion.Recovery.None, false)
      | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, false)
      | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, true)
    let self2 ←
      arrive.Conn.agree iR iM eR eM
        { self1 with
          incarnation :=
            { self1.incarnation with
              last_ack_sent := i3,
              recv :=
                { self1.incarnation.recv with
                  next := i3, edge := i3, irs := i2, urgent := i3 },
              congestion := { self1.incarnation.congestion with recovery := r },
              recv_cold := { self1.incarnation.recv_cold with consumed := i3 } } }
        mss window_scale seg.stamps sack_permitted shift
    let self3 ←
      if syn_resent && (¬ ack_acceptable) then
        ok
          { self2 with
            incarnation :=
              { self2.incarnation with
                congestion :=
                  { self2.incarnation.congestion with
                    recovery := congestion.Recovery.Timeout } } }
      else ok self2
    let (e, ecn_enabled) ←
      match self3.incarnation.ecn.enabled with
      | conn.Ecn.Off => ok (conn.Ecn.Off, false)
      | conn.Ecn.On => ok (conn.Ecn.On, true)
    let b4 ← arrive.has seg.flags arrive.ECE
    let b5 ← arrive.has seg.flags arrive.CWR
    let a ←
      if ecn_enabled &&
          (((b4 && (¬ b5)) && ack_acceptable) || ((b4 && b5) && (¬ ack_acceptable))) then
        ok { self3.incarnation.agreed with ecn := conn.Ecn.On }
      else ok self3.incarnation.agreed
    let self4 ←
      conn.Conn.refresh_cold_mask iR iM eR eM
        { self3 with
          incarnation :=
            { self3.incarnation with
              agreed := a,
              ecn := { self3.incarnation.ecn with enabled := e } } }
    let i4 ← lift (core.convert.num.FromU64U16.from seg.window)
    if ack_acceptable then
      let ack1 ← seq.lift_seq self4.incarnation.send.una seg.ack
      let i5 ←
        if self4.incarnation.send.next < ack1 then ok ack1
        else ok self4.incarnation.send.next
      let self5 ←
        arrive.Conn.syn_acked iR iM eR eM
          { self4 with
            incarnation :=
              { self4.incarnation with
                state := conn.State.Established,
                has_rx_ack_window := true,
                last_rx_ack_window := seg.window,
                send :=
                  { self4.incarnation.send with
                    una := ack1, next := i5, window := i4,
                    wl1 := self4.incarnation.recv.irs, wl2 := ack1, max_window := i4 } } }
          seg
      let self6 ←
        arrive.Conn.offer_window iR iM eR eM
          { self5 with
            incarnation := { self5.incarnation with ack_owed := true },
            changed := true }
      let b6 ← arrive.has seg.flags arrive.URG
      let b7 ← arrive.has seg.flags arrive.FIN
      if (b6 || (seg.text > 0#usize)) || b7 then
        let self7 ← arrive.Conn.arrive_text iR iM eR eM self6 seg bytes
        ok (arrive.Reply.None, self7)
      else ok (arrive.Reply.None, self6)
    else
      let (c, fsa) ←
        if self4.incarnation.send.iss < self4.incarnation.send.max then
          ok (conn.Crossing.Awaited, conn.FirstSynAck.Owed)
        else ok (conn.Crossing.Settled, self4.incarnation.send_cold.first_syn_ack)
      let self5 ←
        conn.Conn.refresh_cold_mask iR iM eR eM
          { self4 with
            incarnation :=
              { self4.incarnation with
                state := conn.State.SynReceived,
                send :=
                  { self4.incarnation.send with
                    window := i4, wl1 := self4.incarnation.recv.irs, max_window := i4 },
                send_cold :=
                  { self4.incarnation.send_cold with crossing := c, first_syn_ack := fsa } } }
      let i5 ← lift (core.convert.num.FromU64U32.from seg.ack)
      let i6 ← seq.CYCLE + i5
      ok (arrive.Reply.None,
        { self5 with
          incarnation :=
            { self5.incarnation with
              ack_owed := true,
              send :=
                { self5.incarnation.send with
                  next := self5.incarnation.send.iss, wl2 := i6 } } })

private def body (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) :
    Result (arrive.Reply × conn.Conn B E) := do
  let b ← arrive.has seg.flags arrive.ACK
  if b then
    let ack ← seq.lift_seq self.incarnation.send.una seg.ack
    if (ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max) then
      let r ← arrive.reset_for seg
      ok (r, { self with owes := true })
    else
      let b1 ← arrive.Conn.echoes_unsent iR iM eR eM { self with owes := true } seg.stamps
      if b1 then
        let r ← arrive.reset_for seg
        ok (r, { self with owes := true })
      else
        let b2 ← arrive.has seg.flags arrive.RST
        if b2 then
          if (self.incarnation.send.una < ack) && (ack <= self.incarnation.send.max) then
            let self1 ← arrive.Conn.reset iR iM eR eM { self with owes := true }
            ok (arrive.Reply.None, self1)
          else ok (arrive.Reply.None, { self with owes := true })
        else
          let b3 ← arrive.has seg.flags arrive.SYN
          if b3 then
            synTail iR iM eR eM self mss window_scale sack_permitted seg bytes shift
              ((self.incarnation.send.una < ack) && (ack <= self.incarnation.send.max))
          else ok (arrive.Reply.None, { self with owes := true })
  else
    let b1 ← arrive.has seg.flags arrive.RST
    if b1 then ok (arrive.Reply.None, { self with owes := true })
    else
      let b2 ← arrive.has seg.flags arrive.SYN
      if b2 then synTail iR iM eR eM self mss window_scale sack_permitted seg bytes shift false
      else ok (arrive.Reply.None, { self with owes := true })

private theorem arrive_syn_sent_body (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg bytes shift =
      body iR iM eR eM self mss window_scale sack_permitted seg bytes shift := by
  unfold arrive.Conn.arrive_syn_sent body
  refine congrArg (Std.bind _) (funext fun b => ?_)
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine congrArg (Std.bind _) (funext fun b1 => ?_)
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine congrArg (Std.bind _) (funext fun b2 => ?_)
      cases b2 with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        unfold synTail
        dsimp only
        refine congrArg (Std.bind _) (funext fun i => ?_)
        by_cases hi : i = 0#u64
        · simp only [hi, Bool.false_eq_true, ↓reduceIte]; rw [bind_ok]
        · simp only [hi, ↓reduceIte]
          repeat refine congrArg (Std.bind _) (funext fun v => ?_)
          rfl
    | true => rfl
  | true =>
    simp only [↓reduceIte]
    refine congrArg (Std.bind _) (funext fun ack => ?_)
    by_cases hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) = true
    · simp only [hout, ↓reduceIte]
    · simp only [hout]
      refine congrArg (Std.bind _) (funext fun b1 => ?_)
      cases b1 with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine congrArg (Std.bind _) (funext fun b2 => ?_)
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine congrArg (Std.bind _) (funext fun b3 => ?_)
          cases b3 with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            unfold synTail
            rfl
        | true => rfl

private theorem synTail_to_run {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack_acceptable : Bool}
    {out : arrive.Reply × conn.Conn B E}
    (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps ack_acceptable)
    (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
    (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (h : synTail iR iM eR eM self mss window_scale sack_permitted seg bytes shift ack_acceptable =
      ok out) :
    ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out := by
  unfold synTail at h
  obtain ⟨mss_val, hmms, h⟩ := Library.bind_ok_inv h
  rw [Library.option_is_some] at hmms
  by_cases hzero : mss_val = 0#u64
  · simp only [hzero, ↓reduceIte] at h
    rw [hzero] at hmms
    by_cases hacc : ack_acceptable = true
    · rw [hacc] at h ack_status
      simp only [↓reduceIte] at h
      obtain ⟨self1, hreset, h⟩ := Library.bind_ok_inv h
      obtain ⟨reply, hreply, h⟩ := Library.bind_ok_inv h
      rw [← Library.ok_inj h]
      exact .zero_mss_reset ack_status no_rst is_syn hmms hreset hreply
    · have hfalse : ack_acceptable = false := Bool.eq_false_iff.mpr hacc
      rw [hfalse] at h ack_status
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      obtain ⟨reply, hreply, h⟩ := Library.bind_ok_inv h
      rw [← Library.ok_inj h]
      exact .zero_mss_keep ack_status no_rst is_syn hmms hreply
  · simp only [hzero, ↓reduceIte] at h
    obtain ⟨self1, hheard, h⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨irs, hirs, h⟩ := Library.bind_ok_inv h
    obtain ⟨rcv_next, hnext, h⟩ := Library.bind_ok_inv h
    rw [match_recovery_eq, bind_ok] at h
    simp only [uncurry_apply_pair, agreeInput_eta] at h
    obtain ⟨self2, hagree, h⟩ := Library.bind_ok_inv h
    rw [if_ok_eq, bind_ok, afterAgree_eq] at h
    rw [match_ecn_eq, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    rw [TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok, if_ok_eq, bind_ok,
      ecnInput_eq] at h
    obtain ⟨self4, hrefresh, h⟩ := Library.bind_ok_inv h
    have hs : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift
        ack_acceptable self4 :=
      .intro hheard hirs hnext hagree hrefresh
    by_cases hacc : ack_acceptable = true
    · rw [hacc] at h ack_status hs
      simp only [↓reduceIte] at h
      obtain ⟨ack1, hack1, h⟩ := Library.bind_ok_inv h
      rw [if_ok_eq, bind_ok] at h
      obtain ⟨self5, hsynAcked, h⟩ := Library.bind_ok_inv h
      obtain ⟨self6, hoffer, h⟩ := Library.bind_ok_inv h
      rw [TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok] at h
      split at h
      · rename_i hctrl
        obtain ⟨self7, harrive, h⟩ := Library.bind_ok_inv h
        rw [← Library.ok_inj h]
        have hctrl' : (seg.flags &&& arrive.URG) ≠ 0#u8 ∨ 0#usize < seg.text ∨
            (seg.flags &&& arrive.FIN) ≠ 0#u8 := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt] at hctrl
          rcases hctrl with (hu | ht) | hf
          · exact Or.inl hu
          · exact Or.inr (Or.inl ht)
          · exact Or.inr (Or.inr hf)
        exact .established_text ack_status no_rst is_syn hmms hzero hs hack1 hsynAcked
          hoffer hctrl' harrive
      · rename_i hnoctrl
        rw [← Library.ok_inj h]
        have hfalse' := Bool.eq_false_iff.mpr hnoctrl
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
          gt_iff_lt] at hfalse'
        obtain ⟨⟨hurg, hlen⟩, hfin⟩ := hfalse'
        have hzero_len : seg.text = 0#usize := by scalar_tac
        exact .established ack_status no_rst is_syn hmms hzero hs hack1 hsynAcked
          hoffer hurg hzero_len hfin
    · have hfalse : ack_acceptable = false := Bool.eq_false_iff.mpr hacc
      rw [hfalse] at h ack_status hs
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [synSentSynReceivedInput_step] at h
      obtain ⟨self5, hrefresh2, h⟩ := Library.bind_ok_inv h
      obtain ⟨wl2', hwl2, h⟩ := Library.bind_ok_inv h
      rw [← Library.ok_inj h]
      exact .syn_received ack_status no_rst is_syn hmms hzero hs hrefresh2 hwl2

private theorem synTail_handshake_of_run {self self4 : conn.Conn B E}
    {mss : Option U16} {window_scale : Option U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
    {bytes : Slice U8} {shift : U8} {ack_acceptable : Bool} {mss_val : U64}
    (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
      seg.stamps.isSome = ok mss_val)
    (mss_ne : mss_val ≠ 0#u64)
    (hs : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift
      ack_acceptable self4) :
    synTail iR iM eR eM self mss window_scale sack_permitted seg bytes shift ack_acceptable =
      (if ack_acceptable then do
        let ack1 ← seq.lift_seq self4.incarnation.send.una seg.ack
        let self5 ←
          arrive.Conn.syn_acked iR iM eR eM (synSentSynAckedInput self4 seg ack1) seg
        let self6 ←
          arrive.Conn.offer_window iR iM eR eM
            { self5 with
              incarnation := { self5.incarnation with ack_owed := true },
              changed := true }
        let b6 ← arrive.has seg.flags arrive.URG
        let b7 ← arrive.has seg.flags arrive.FIN
        if (b6 || (seg.text > 0#usize)) || b7 then
          let self7 ← arrive.Conn.arrive_text iR iM eR eM self6 seg bytes
          ok (arrive.Reply.None, self7)
        else ok (arrive.Reply.None, self6)
      else do
        let self5 ←
          conn.Conn.refresh_cold_mask iR iM eR eM (synSentSynReceivedInput self4 seg.window)
        let i6 ← seq.CYCLE + core.convert.num.FromU64U32.from seg.ack
        ok (arrive.Reply.None, synSentSynReceivedOutput self5 i6)) := by
  match hs with
  | .intro (heard_ok := hheard) (irs_ok := hirs) (next_ok := hnext) (agree_ok := hagree)
      (refresh_ok := hrefresh) =>
    unfold synTail; dsimp only
    rw [Library.option_is_some, mss_ok, bind_ok]
    simp only [mss_ne, ↓reduceIte]
    rw [hheard, bind_ok]
    simp only [lift, bind_ok]
    rw [hirs, bind_ok, hnext, bind_ok]
    rw [match_recovery_eq, bind_ok]
    simp only [uncurry_apply_pair, agreeInput_eta]
    rw [hagree, bind_ok]
    rw [if_ok_eq, bind_ok, afterAgree_eq]
    rw [match_ecn_eq, bind_ok]
    simp only [uncurry_apply_pair]
    rw [TcpLayerHas.has_eq, bind_ok, TcpLayerHas.has_eq, bind_ok, if_ok_eq, bind_ok,
      ecnInput_eq, hrefresh, bind_ok]
    by_cases hacc : ack_acceptable = true
    · simp only [hacc, ↓reduceIte, if_ok_eq, bind_ok]; rfl
    · have hfalse : ack_acceptable = false := Bool.eq_false_iff.mpr hacc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, synSentSynReceivedInput_step]; rfl

private theorem arrive_syn_sent_syn_eq {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack_acceptable : Bool}
    (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps ack_acceptable)
    (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
    (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg bytes shift =
      synTail iR iM eR eM self mss window_scale sack_permitted seg bytes shift ack_acceptable := by
  rw [arrive_syn_sent_body]
  unfold body
  have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := by simp [no_rst]
  have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr is_syn
  rcases synSentAckStatus_cases ack_status with ⟨hna, rfl⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, rfl⟩
  · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := by simp [hna]
    simp only [TcpLayerHas.has_eq, bind_ok, hack, hrst, hsyn, Bool.false_eq_true, ↓reduceIte]
  · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
      exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
    have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle
    simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok,
      hack, hlift, hout, hecho, hrst, hsyn, hle', Bool.and_true, Bool.false_eq_true, ↓reduceIte]

theorem arrive_syn_sent_to_run {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {out : arrive.Reply × conn.Conn B E}
    (h : arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg
      bytes shift = ok out) :
    ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out := by
  rw [arrive_syn_sent_body] at h
  unfold body at h
  rw [TcpLayerHas.has_eq, bind_ok] at h
  by_cases hack : (seg.flags &&& arrive.ACK) = 0#u8
  · simp only [hack, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    rw [TcpLayerHas.has_eq, bind_ok] at h
    by_cases hrst : (seg.flags &&& arrive.RST) = 0#u8
    · simp only [hrst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      rw [TcpLayerHas.has_eq, bind_ok] at h
      by_cases hsyn : (seg.flags &&& arrive.SYN) = 0#u8
      · simp only [hsyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        rw [← Library.ok_inj h]
        exact .no_syn (.no_ack hack) hrst hsyn
      · have hsyn' : ((seg.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
        simp only [hsyn', ↓reduceIte] at h
        exact synTail_to_run iR iM eR eM (.no_ack hack) hrst hsyn h
    · have hrst' : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr hrst
      simp only [hrst', ↓reduceIte] at h
      rw [← Library.ok_inj h]
      exact .rst_ignored (.no_ack hack) hrst
  · have hack' : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
    simp only [hack', ↓reduceIte] at h
    obtain ⟨ack, hlift, h⟩ := Library.bind_ok_inv h
    by_cases hout : ack ≤ self.incarnation.send.iss ∨ self.incarnation.send.max < ack
    · have hcond : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact hout
      simp only [hcond, ↓reduceIte] at h
      obtain ⟨reply, hreply, h⟩ := Library.bind_ok_inv h
      rw [← Library.ok_inj h]
      exact .unacceptable_ack hack hlift hout hreply
    · have hcond : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨fun hle => hout (Or.inl hle), fun hgt => hout (Or.inr hgt)⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      have hgt_iss : self.incarnation.send.iss < ack :=
        Nat.lt_of_not_le (fun hle => hout (Or.inl hle))
      have hle_max : ack ≤ self.incarnation.send.max :=
        Nat.le_of_not_lt (fun hgt => hout (Or.inr hgt))
      rw [echoes_unsent_eq, echoesUnsent_with_owes, bind_ok] at h
      cases hecho : echoesUnsent self seg.stamps with
      | true =>
        simp only [hecho, ↓reduceIte] at h
        obtain ⟨reply, reset, result⟩ := Library.bind_ok_inv h
        rw [← Library.ok_inj result]
        exact .unsent_echo hack hlift hgt_iss hle_max hecho reset
      | false =>
        simp only [hecho, Bool.false_eq_true, ↓reduceIte] at h
        have hack_status := SynSentAckStatus.ack hack hlift hgt_iss hle_max hecho
        have hack_eq : ((self.incarnation.send.una < ack) && (ack <= self.incarnation.send.max)) =
            decide (self.incarnation.send.una < ack) := by
          have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle_max
          simp only [hle', Bool.and_true]
        rw [TcpLayerHas.has_eq, bind_ok] at h
        by_cases hrst : (seg.flags &&& arrive.RST) = 0#u8
        · simp only [hrst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          rw [TcpLayerHas.has_eq, bind_ok] at h
          by_cases hsyn : (seg.flags &&& arrive.SYN) = 0#u8
          · simp only [hsyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            rw [← Library.ok_inj h]
            exact .no_syn hack_status hrst hsyn
          · have hsyn' : ((seg.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
            simp only [hsyn', ↓reduceIte, hack_eq] at h
            exact synTail_to_run iR iM eR eM hack_status hrst hsyn h
        · have hrst' : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr hrst
          simp only [hrst', ↓reduceIte, hack_eq] at h
          by_cases huna : self.incarnation.send.una < ack
          · have huna' : decide (self.incarnation.send.una < ack) = true := decide_eq_true huna
            simp only [huna', ↓reduceIte] at h
            rw [huna'] at hack_status
            obtain ⟨self1, hreset, h⟩ := Library.bind_ok_inv h
            rw [← Library.ok_inj h]
            exact .rst_reset hack_status hrst hreset
          · have huna' : decide (self.incarnation.send.una < ack) = false := decide_eq_false huna
            simp only [huna', Bool.false_eq_true, ↓reduceIte] at h
            rw [huna'] at hack_status
            rw [← Library.ok_inj h]
            exact .rst_ignored hack_status hrst

theorem arrive_syn_sent_of_run {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {out : arrive.Reply × conn.Conn B E}
    (run : ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg
      bytes shift = ok out := by
  match run with
  | .unacceptable_ack (ack := ack) (is_ack := is_ack) (lift_ok := lift_ok)
      (out_of_range := out_of_range) (reset_for_ok := reset_for_ok) =>
    rw [arrive_syn_sent_body]
    unfold body
    have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr is_ack
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt]
      exact out_of_range
    simp only [TcpLayerHas.has_eq, bind_ok, hack, lift_ok, hout, ↓reduceIte, reset_for_ok]
  | .unsent_echo (ack := ack) (is_ack := is_ack) (lift_ok := lift_ok) (gt_iss := gt_iss)
      (le_max := le_max) (unsent := unsent) (reset_for_ok := reset_for_ok) =>
    rw [arrive_syn_sent_body]
    unfold body
    have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr is_ack
    have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
        false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
      exact ⟨Nat.not_le.mpr gt_iss, Nat.not_lt.mpr le_max⟩
    simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
      lift_ok, hout, unsent, Bool.false_eq_true, ↓reduceIte, reset_for_ok]
  | .rst_reset (ack_status := ack_status) (is_rst := is_rst) (reset_ok := reset_ok) =>
    rw [arrive_syn_sent_body]
    unfold body
    have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr is_rst
    rcases synSentAckStatus_cases ack_status with ⟨_, hf⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, heq⟩
    · cases hf
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
      have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
      have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle
      have huna : decide (self.incarnation.send.una < ack) = true := heq.symm
      simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
        hlift, hout, hecho, Bool.false_eq_true, ↓reduceIte, hrst, hle', huna, Bool.and_true,
        reset_ok]
  | .rst_ignored (ack_status := ack_status) (is_rst := is_rst) =>
    rw [arrive_syn_sent_body]
    unfold body
    have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true := bne_iff_ne.mpr is_rst
    rcases synSentAckStatus_cases ack_status with ⟨hna, _⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, heq⟩
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := by simp [hna]
      simp only [TcpLayerHas.has_eq, bind_ok, hack, hrst, Bool.false_eq_true, ↓reduceIte]
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
      have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
      have hle' : decide (ack ≤ self.incarnation.send.max) = true := decide_eq_true hle
      have huna : decide (self.incarnation.send.una < ack) = false := heq.symm
      simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
        hlift, hout, hecho, Bool.false_eq_true, ↓reduceIte, hrst, hle', huna, Bool.and_true]
  | .no_syn (ack_status := ack_status) (no_rst := no_rst) (no_syn := no_syn) =>
    rw [arrive_syn_sent_body]
    unfold body
    have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := by simp [no_rst]
    have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false := by simp [no_syn]
    rcases synSentAckStatus_cases ack_status with ⟨hna, _⟩ | ⟨ack, ha, hlift, hgt, hle, hecho, _⟩
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := by simp [hna]
      simp only [TcpLayerHas.has_eq, bind_ok, hack, hrst, hsyn, Bool.false_eq_true, ↓reduceIte]
    · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr ha
      have hout : ((ack <= self.incarnation.send.iss) || (ack > self.incarnation.send.max)) =
          false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt]
        exact ⟨Nat.not_le.mpr hgt, Nat.not_lt.mpr hle⟩
      simp only [TcpLayerHas.has_eq, echoes_unsent_eq, echoesUnsent_with_owes, bind_ok, hack,
        hlift, hout, hecho, hrst, hsyn, Bool.false_eq_true, ↓reduceIte]
  | .zero_mss_reset (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (reset_ok := reset_ok) (reset_for_ok := reset_for_ok) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    unfold synTail
    simp only [Library.option_is_some, mss_ok, bind_ok, ↓reduceIte, reset_ok, reset_for_ok]
  | .zero_mss_keep (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (reset_for_ok := reset_for_ok) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    unfold synTail
    simp only [Library.option_is_some, mss_ok, bind_ok, Bool.false_eq_true, ↓reduceIte,
      reset_for_ok]
  | .established (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake) (ack1_ok := ack1_ok)
      (syn_acked_ok := syn_acked_ok) (offer_window_ok := offer_window_ok)
      (no_urg := no_urg) (no_text := no_text) (no_fin := no_fin) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    rw [synTail_handshake_of_run iR iM eR eM mss_ok mss_ne handshake]
    have hurg : ((seg.flags &&& arrive.URG) != 0#u8) = false := by simp [no_urg]
    have hfin : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by simp [no_fin]
    have hlen : ¬ (seg.text > 0#usize) := by rw [no_text]; exact Nat.lt_irrefl _
    simp only [bind_ok, ↓reduceIte, ack1_ok, syn_acked_ok, offer_window_ok,
      TcpLayerHas.has_eq, hurg, hfin, Bool.false_or, decide_eq_false hlen, Bool.false_eq_true]
  | .established_text (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake) (ack1_ok := ack1_ok)
      (syn_acked_ok := syn_acked_ok) (offer_window_ok := offer_window_ok)
      (has_text_or_ctrl := has_text_or_ctrl) (arrive_text_ok := arrive_text_ok) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    rw [synTail_handshake_of_run iR iM eR eM mss_ok mss_ne handshake]
    have hctrl : ((((seg.flags &&& arrive.URG) != 0#u8) || decide (seg.text > 0#usize)) ||
        ((seg.flags &&& arrive.FIN) != 0#u8)) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt]
      rcases has_text_or_ctrl with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [bind_ok, ↓reduceIte, ack1_ok, syn_acked_ok, offer_window_ok,
      TcpLayerHas.has_eq, hctrl, arrive_text_ok]
  | .syn_received (ack_status := ack_status) (no_rst := no_rst) (is_syn := is_syn)
      (mss_ok := mss_ok) (mss_ne := mss_ne) (handshake := handshake)
      (refresh2_ok := refresh2_ok) (wl2_ok := wl2_ok) =>
    rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
    rw [synTail_handshake_of_run iR iM eR eM mss_ok mss_ne handshake]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, refresh2_ok, wl2_ok]

/-- The effect lemma of `Conn::arrive_syn_sent`. -/
theorem arrive_syn_sent_effect (self : conn.Conn B E) (mss : Option U16)
    (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8)
    (out : arrive.Reply × conn.Conn B E) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg
      bytes shift = ok out ↔
      ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out :=
  ⟨arrive_syn_sent_to_run iR iM eR eM, arrive_syn_sent_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.arrive_syn_sent` produces the same reply and connection. -/
theorem ArriveSynSentRun.det {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {out1 out2 : arrive.Reply × conn.Conn B E}
    (h1 : ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out1)
    (h2 : ArriveSynSentRun iR iM eR eM self mss window_scale sack_permitted seg bytes shift out2) :
    out1 = out2 :=
  Library.ok_inj
    ((arrive_syn_sent_of_run iR iM eR eM h1).symm.trans
      (arrive_syn_sent_of_run iR iM eR eM h2))

/-- Monadic equality for `arrive.Conn.arrive_syn_sent` when `send_mss_for` returns `0`. -/
theorem arrive_syn_sent_zero_mss_eq {self : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack_acceptable : Bool}
    (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps ack_acceptable)
    (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
    (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
      seg.stamps.isSome = ok 0#u64) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg bytes shift =
      (do
        let self1 ←
          if ack_acceptable then arrive.Conn.reset iR iM eR eM { self with owes := true }
          else ok { self with owes := true }
        let r ← arrive.reset_for seg
        ok (r, self1)) := by
  rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
  unfold synTail
  simp only [Library.option_is_some, mss_ok, bind_ok, ↓reduceIte]

/-- Monadic equality for `arrive.Conn.arrive_syn_sent` on a `SYN,ACK` that
completes the handshake through `offer_window`, before the `arrive_text` branch. -/
theorem arrive_syn_sent_synAck_eq {self self4 self5 self6 : conn.Conn B E} {mss : Option U16}
    {window_scale : Option U8} {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {mss_val ack1 : U64}
    (ack_status : SynSentAckStatus self seg.flags seg.ack seg.stamps true)
    (no_rst : (seg.flags &&& arrive.RST) = 0#u8)
    (is_syn : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (mss_ok : arrive.Conn.send_mss_for iR iM eR eM { self with owes := true } mss
      seg.stamps.isSome = ok mss_val)
    (mss_ne : mss_val ≠ 0#u64)
    (hs : SynSentHandshake iR iM eR eM self mss window_scale sack_permitted seg shift true self4)
    (ack1_ok : seq.lift_seq self4.incarnation.send.una seg.ack = ok ack1)
    (syn_acked_ok : arrive.Conn.syn_acked iR iM eR eM (synSentSynAckedInput self4 seg ack1)
      seg = ok self5)
    (offer_window_ok : arrive.Conn.offer_window iR iM eR eM
      { self5 with incarnation := { self5.incarnation with ack_owed := true }, changed := true } =
      ok self6) :
    arrive.Conn.arrive_syn_sent iR iM eR eM self mss window_scale sack_permitted seg bytes shift =
      (if (((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
          ((seg.flags &&& arrive.FIN) != 0#u8) then
        (do
          let self7 ← arrive.Conn.arrive_text iR iM eR eM self6 seg bytes
          ok (arrive.Reply.None, self7))
      else ok (arrive.Reply.None, self6)) := by
  rw [arrive_syn_sent_syn_eq iR iM eR eM ack_status no_rst is_syn]
  rw [synTail_handshake_of_run iR iM eR eM mss_ok mss_ne hs]
  simp only [↓reduceIte, ack1_ok, syn_acked_ok, offer_window_ok, bind_ok, TcpLayerHas.has_eq]

end TcpEffect
