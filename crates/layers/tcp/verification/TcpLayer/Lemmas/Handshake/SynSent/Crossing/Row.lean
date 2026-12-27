import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Lemmas.Cookie.NoKeyTactic

/-! # SYN-SENT: a crossing `<SYN>` (simultaneous open), the native row

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without RST and
without ACK, on a SYN-SENT connection, sets RCV.NXT = SEG.SEQ + 1 and
IRS = SEG.SEQ, enters SYN-RECEIVED, and answers `<SEQ=ISS><ACK=RCV.NXT>
<CTL=SYN,ACK>` (here: SND.NXT goes back to ISS and the ACK is owed, so the
next pull sends the SYN,ACK). The send MSS left by the peer's options must be
positive (section 3.7.1); the zero case is `arrive_syn_sent_zeroMss_bare_spec`.

* `arrive_syn_sent_crossing_spec`: `arrive.Conn.arrive_syn_sent` on such a
  segment returns no reply and the row the native code builds, written as an
  update of the row `agree` returns (`c2`), with `heard` and `agree` named;
* `arrive_syn_sent_crossing_facts`: the same row against the SYN-SENT row it
  comes from (state, sequence variables, timers, buffers);
* `take_general_synSent_crossing`: the host's `take_general` writing that row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines (callTime)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingRow

open TcpLayerTopHandshakeConnOps (fromU64U16_val fromU64U32_val)

/-- The ECN setup test of a crossing `<SYN>`: ECN wanted on the row and the
SYN carries ECE and CWR (RFC 3168 section 6.1.1). -/
def CrossingEcnSetup {B E : Type} (c2 : conn.Conn B E) (flags : U8) : Bool :=
  (match c2.incarnation.ecn.enabled with | .On => true | .Off => false) &&
    ((flags &&& arrive.ECE) != 0#u8) && ((flags &&& arrive.CWR) != 0#u8)

/-- A `<SYN>` without ACK or RST leaving a positive send MSS: the row `heard`
and `agree` build, moved to SYN-RECEIVED with the peer's window, SND.NXT back
at ISS, the ACK owed, and a crossing SYN,ACK awaited when the SYN was sent. -/
theorem arrive_syn_sent_crossing_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) :
    ∃ (c1 c2 : conn.Conn B E) (irs nxt wnd wl2 : U64) (mask : U8),
      irs.val = seq.CYCLE.val + seg.seq.val ∧
      nxt.val = irs.val + 1 ∧
      wnd.val = seg.window.val ∧
      wl2.val = seq.CYCLE.val + seg.ack.val ∧
      alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok c1 ∧
      arrive.Conn.agree bR bM eR eM
        { c1 with
          incarnation :=
            { c1.incarnation with
              last_ack_sent := nxt
              recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
              recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok c2 ∧
      ((mask &&& conn.COLD_DEFERRED) = (c2.incarnation.cold_mask &&& conn.COLD_DEFERRED) ∧
        mask.val &&& conn.COLD_LIMITED.val = c2.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) ∧
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
        ok (.None,
          { c2 with
            incarnation :=
              { c2.incarnation with
                state := .SynReceived
                ack_owed := true
                cold_mask := mask
                congestion := { c2.incarnation.congestion with recovery :=
                  if c1.incarnation.congestion.recovery = congestion.Recovery.Timeout then congestion.Recovery.Timeout
                  else c2.incarnation.congestion.recovery }
                agreed := if CrossingEcnSetup c2 seg.flags then
                    { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed
                send := { c2.incarnation.send with
                  window := wnd, wl1 := c2.incarnation.recv.irs, max_window := wnd,
                  taken := wnd,
                  edge := if c2.incarnation.send.iss < c2.incarnation.send.max then
                    core.num.U64.saturating_add c2.incarnation.send.una wnd else c2.incarnation.send.edge,
                  next := c2.incarnation.send.iss, wl2 := wl2 }
                send_cold := { c2.incarnation.send_cold with
                  crossing := if c2.incarnation.send.iss < c2.incarnation.send.max then
                    .Awaited else .Settled
                  first_syn_ack := if c2.incarnation.send.iss < c2.incarnation.send.max then
                    .Owed else c2.incarnation.send_cold.first_syn_ack } } }) := by
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  obtain ⟨c1, hheard, -⟩ := TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
    { c with owes := true } c.now
  have hsq := fromU64U32_val seg.seq
  obtain ⟨irs, hirs, hirsv⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  obtain ⟨nxt, hnxt, hnxtv⟩ := ok_of_spec (UScalar.add_spec (x := irs) (y := 1#u64) (by scalar_tac))
  let c1' : conn.Conn B E :=
    { c1 with
      incarnation :=
        { c1.incarnation with
          last_ack_sent := nxt
          recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
          recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
  obtain ⟨c2, hagree, -⟩ := TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM c1' mss ws seg.stamps
    sack_perm shift hshift
  have hwin := fromU64U16_val seg.window
  have hak := fromU64U32_val seg.ack
  obtain ⟨wl2, hwl2, hwl2v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.ack) (by scalar_tac))
  have rcm := fun x : conn.Conn B E =>
    TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM x
  choose mk hmk hmkd using rcm
  let ag : conn.Agreed := if CrossingEcnSetup c2 seg.flags then
    { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed
  let cg := { c2.incarnation.congestion with recovery :=
    if c1.incarnation.congestion.recovery = congestion.Recovery.Timeout then congestion.Recovery.Timeout
    else c2.incarnation.congestion.recovery }
  let x3 : conn.Conn B E :=
    { c2 with incarnation := { c2.incarnation with agreed := ag, congestion := cg } }
  let wnd := core.convert.num.FromU64U16.from seg.window
  let x4 : conn.Conn B E :=
    { c2 with
      incarnation :=
        { c2.incarnation with
          state := .SynReceived
          cold_mask := mk x3
          agreed := ag
          congestion := cg
          send :=
            { c2.incarnation.send with
              window := wnd
              wl1 := c2.incarnation.recv.irs
              max_window := wnd
              taken := wnd
              edge := if c2.incarnation.send.iss < c2.incarnation.send.max then
                core.num.U64.saturating_add c2.incarnation.send.una wnd else c2.incarnation.send.edge }
          send_cold := { c2.incarnation.send_cold with
            crossing := if c2.incarnation.send.iss < c2.incarnation.send.max then
              .Awaited else .Settled
            first_syn_ack := if c2.incarnation.send.iss < c2.incarnation.send.max then
              .Owed else c2.incarnation.send_cold.first_syn_ack } } }
  refine ⟨c1, c2, irs, nxt, wnd, wl2, mk x4,
    by rw [hirsv, hsq], by simp [hnxtv], hwin, by rw [hwl2v, hak], hheard, hagree,
    ⟨by simp only [x4, x3, hmkd],
      by
        have l4 := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_lim bR bM eR eM x4 _ (hmk x4)
        have l3 := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_lim bR bM eR eM x3 _ (hmk x3)
        exact l4.trans l3⟩, ?_⟩
  have hnoAck0 : (seg.flags &&& arrive.ACK) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noAck
  have hnoRst0 : (seg.flags &&& arrive.RST) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noRst
  have hsyn0 : (seg.flags &&& arrive.SYN) ≠ 0#u8 := bne_iff_ne.mp synSet
  have hroom' : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      seg.stamps.isSome = ok v := by rwa [Library.option_is_some] at room
  have hrecEq : TcpEffect.synSentAfterAgree c1 c2 false =
      { c2 with incarnation := { c2.incarnation with congestion := cg } } := by
    unfold TcpEffect.synSentAfterAgree
    cases recovery : c1.incarnation.congestion.recovery <;> simp [cg, recovery]
  have hecnEq : TcpEffect.synSentEcnInput (TcpEffect.synSentAfterAgree c1 c2 false) seg.flags false =
      x3 := by
    rw [hrecEq]
    unfold TcpEffect.synSentEcnInput
    obtain ⟨⟨en, eo, co, ru, th⟩, hE⟩ : ∃ e, c2.incarnation.ecn = e := ⟨_, rfl⟩
    obtain ⟨⟨sm, rm, ss, rs, st, sc, sk, ae⟩, hA⟩ : ∃ a, c2.incarnation.agreed = a := ⟨_, rfl⟩
    simp only [x3, ag, cg, CrossingEcnSetup, hE, hA]
    cases en <;>
      by_cases hece : ((seg.flags &&& arrive.ECE) != 0#u8) = true <;>
      by_cases hcwr : ((seg.flags &&& arrive.CWR) != 0#u8) = true <;>
      simp [hece, hcwr]
  have hrefresh1 : conn.Conn.refresh_cold_mask bR bM eR eM
      (TcpEffect.synSentEcnInput (TcpEffect.synSentAfterAgree c1 c2 false) seg.flags false) =
      ok { x3 with incarnation := { x3.incarnation with cold_mask := mk x3 } } := by
    rw [hecnEq]; exact hmk x3
  have hsynRecvIn : TcpEffect.synSentSynReceivedInput
      { x3 with incarnation := { x3.incarnation with cold_mask := mk x3 } } seg.window = x4 := by
    unfold TcpEffect.synSentSynReceivedInput
    by_cases hlt : c2.incarnation.send.iss < c2.incarnation.send.max <;>
      simp [x4, x3, ag, cg, wnd, hlt]
  have hrefresh2 : conn.Conn.refresh_cold_mask bR bM eR eM
      (TcpEffect.synSentSynReceivedInput
        { x3 with incarnation := { x3.incarnation with cold_mask := mk x3 } } seg.window) =
      ok { x4 with incarnation := { x4.incarnation with cold_mask := mk x4 } } := by
    rw [hsynRecvIn]; exact hmk x4
  exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
    (.syn_received (.no_ack hnoAck0) hnoRst0 hsyn0 hroom' positive
      (.intro hheard hirs hnxt hagree hrefresh1) hrefresh2 hwl2)

#print axioms arrive_syn_sent_crossing_spec

/-- A bare SYN that moves the row to SYN-RECEIVED retains its selected ISS clock. -/
theorem crossing_keeps_isn_chosen_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c after : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sackPerm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (mssSize : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok mssSize)
    (positive : mssSize ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sackPerm seg bytes shift =
      ok (.None, after)) :
    after.incarnation.isn_chosen_at = c.incarnation.isn_chosen_at := by
  obtain ⟨heard, agreed, irs, next, _, _, _, _, _, _, _, heardRun, agreeRun, _, arriveRun⟩ :=
    arrive_syn_sent_crossing_spec bR bM eR eM c mss ws sackPerm seg bytes shift mssSize
      noAck noRst synSet room positive shiftBound
  have heardClock : heard.incarnation.isn_chosen_at = c.incarnation.isn_chosen_at := by
    cases (TcpLayerHeard.heard_effect _ _ _ _ _ _ _).mp heardRun with
    | on _ heardRun =>
      rw [TcpEffect.arm_idle_eq] at heardRun
      rw [← TcpLayerArrive.ok_inj heardRun]
    | off => rfl
  let beforeAgree : conn.Conn B E :=
    { heard with
      incarnation.last_ack_sent := next,
      incarnation.recv := { heard.incarnation.recv with next := next, edge := next, irs := irs, urgent := next },
      incarnation.recv_cold.consumed := next }
  change arrive.Conn.agree bR bM eR eM beforeAgree mss ws seg.stamps sackPerm shift = ok agreed
    at agreeRun
  have afterEq := (Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans arriveRun))).2
  rw [afterEq]
  change agreed.incarnation.isn_chosen_at = c.incarnation.isn_chosen_at
  unfold arrive.Conn.agree at agreeRun
  obtain ⟨_, _, agreeRun⟩ := TcpLayerArrive.bind_ok_inv agreeRun
  obtain ⟨⟨_, _, _⟩, _, agreeRun⟩ := TcpLayerArrive.bind_ok_inv agreeRun
  simp only [uncurry_apply_pair] at agreeRun
  obtain ⟨_, _, agreeRun⟩ := TcpLayerArrive.bind_ok_inv agreeRun
  obtain ⟨⟨_, _, _, _⟩, _, agreeRun⟩ := TcpLayerArrive.bind_ok_inv agreeRun
  simp only [uncurry_apply_pair] at agreeRun
  iterate 5 (obtain ⟨_, _, agreeRun⟩ := TcpLayerArrive.bind_ok_inv agreeRun)
  obtain ⟨⟨_, _⟩, _, agreeRun⟩ := TcpLayerArrive.bind_ok_inv agreeRun
  simp only [uncurry_apply_pair] at agreeRun
  iterate 3 (obtain ⟨_, _, agreeRun⟩ := TcpLayerArrive.bind_ok_inv agreeRun)
  obtain ⟨_, maskRun, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [maskRun] at agreeRun
  rw [← TcpLayerArrive.ok_inj agreeRun]
  exact heardClock

/-- The crossing row against the SYN-SENT row it comes from: what the host
step and the row clauses read. -/
theorem arrive_syn_sent_crossing_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) :
    ∃ after : conn.Conn B E,
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
        ok (.None, after) ∧
      after.incarnation.state = .SynReceived ∧
      after.generation = c.generation ∧
      after.incarnation.ends = c.incarnation.ends ∧
      after.bound = c.bound ∧
      after.now = c.now ∧
      after.owes = true ∧
      after.incarnation.ack_owed = true ∧
      after.reset = c.reset ∧
      after.reports = c.reports ∧
      after.incarnation.send.iss = c.incarnation.send.iss ∧
      after.incarnation.send.una = c.incarnation.send.una ∧
      after.incarnation.send.max = c.incarnation.send.max ∧
      after.incarnation.send.fin = c.incarnation.send.fin ∧
      after.incarnation.send.next = c.incarnation.send.iss ∧
      after.incarnation.send.window.val = seg.window.val ∧
      after.incarnation.send.max_window.val = seg.window.val ∧
      after.incarnation.send.wl1.val = seq.CYCLE.val + seg.seq.val ∧
      after.incarnation.send.wl2.val = seq.CYCLE.val + seg.ack.val ∧
      after.incarnation.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      after.incarnation.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      after.incarnation.recv.edge = after.incarnation.recv.next ∧
      after.incarnation.recv.urgent = after.incarnation.recv.next ∧
      after.incarnation.recv.fin = c.incarnation.recv.fin ∧
      after.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧
      after.incarnation.timers.persist = c.incarnation.timers.persist ∧
      after.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      after.incarnation.timers.ack = c.incarnation.timers.ack ∧
      after.incarnation.agreed.send_shift.val ≤ 14 ∧
      after.incarnation.agreed.receive_shift.val ≤ 14 ∧
      after.recv_buffer = c.recv_buffer ∧ after.early = c.early := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, hirs, hnxt, hwnd, hwl2, hheard, hagree, hmask, harr⟩ :=
    arrive_syn_sent_crossing_spec bR bM eR eM c mss ws sack_perm seg bytes shift v noAck noRst
      synSet room positive hshift
  obtain ⟨c1', hh, -, h1ends, h1bnd, h1gen, h1now, h1owes, h1snd, h1rcv, -, -, h1rst, h1rep,
      h1tr, h1tp, h1ttw, h1ta, h1off, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM { c with owes := true } c.now
  rw [hheard] at hh
  obtain rfl := TcpLayerArrive.ok_inj hh
  obtain ⟨c2', ha, -, h2gen, h2ends, h2bnd, h2op, h2re, h2now, h2owes, -, -, -, h2isn, h2rst, h2snd,
      h2rcv, h2sck, h2tm, h2rep, -, -, -, h2ss, h2rs, -, -, -, h2cd, h2sb, h2rb, h2early⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := TcpLayerArrive.ok_inj ha
  obtain ⟨-, -, -, -, h1rb, h1early⟩ := TcpLayerArrive.heard_frame bR bM eR eM _ _ c.now hheard
  have hsnd := h2snd.trans h1snd
  rw [hirs] at hnxt
  refine ⟨_, harr, rfl, h2gen.trans h1gen, h2ends.trans h1ends, h2bnd.trans h1bnd,
    h2now.trans h1now, h2owes.trans h1owes, rfl, h2rst.trans h1rst, h2rep.trans h1rep,
    (congrArg conn.Sending.iss hsnd : c2.incarnation.send.iss = _),
    (congrArg conn.Sending.una hsnd : c2.incarnation.send.una = _),
    (congrArg conn.Sending.max hsnd : c2.incarnation.send.max = _),
    (congrArg conn.Sending.fin hsnd : c2.incarnation.send.fin = _),
    (congrArg conn.Sending.iss hsnd : c2.incarnation.send.iss = _), hwnd, hwnd,
    (congrArg (fun r : conn.Receiving => r.irs.val) h2rcv).trans hirs, hwl2,
    (congrArg (fun r : conn.Receiving => r.irs.val) h2rcv).trans hirs,
    (congrArg (fun r : conn.Receiving => r.next.val) h2rcv).trans hnxt,
    (congrArg conn.Receiving.edge h2rcv).trans (congrArg conn.Receiving.next h2rcv).symm,
    (congrArg conn.Receiving.urgent h2rcv).trans (congrArg conn.Receiving.next h2rcv).symm,
    (congrArg conn.Receiving.fin h2rcv).trans
      (congrArg conn.Receiving.fin h1rcv : c1.incarnation.recv.fin = _),
    (congrArg conn.Timers.retransmit h2tm).trans h1tr, (congrArg conn.Timers.persist h2tm).trans h1tp,
    (congrArg conn.Timers.time_wait h2tm).trans h1ttw, (congrArg conn.Timers.ack h2tm).trans h1ta,
    ?_, ?_, h2rb.trans h1rb, h2early.trans h1early⟩
  · show (if CrossingEcnSetup c2 seg.flags = true then
        ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else c2.incarnation.agreed).send_shift.val ≤ 14
    split <;> exact h2ss
  · show (if CrossingEcnSetup c2 seg.flags = true then
        ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else c2.incarnation.agreed).receive_shift.val ≤ 14
    split <;> exact h2rs

#print axioms arrive_syn_sent_crossing_facts

/-- What the crossing `<SYN>` offers: its window is SND.WND, and once our SYN is out its right edge
from SND.UNA is the highest one. -/
theorem arrive_syn_sent_crossing_edge {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c after : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    after.incarnation.send.taken.val = seg.window.val ∧
      after.incarnation.send.edge = if c.incarnation.send.iss < c.incarnation.send.max then
        core.num.U64.saturating_add c.incarnation.send.una after.incarnation.send.taken
        else c.incarnation.send.edge := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, hwnd, -, hheard, hagree, -, harr⟩ :=
    arrive_syn_sent_crossing_spec bR bM eR eM c mss ws sack_perm seg bytes shift v noAck noRst
      synSet room positive hshift
  rw [run] at harr
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj harr)).2
  obtain ⟨_, hh, -, -, -, -, -, -, h1snd, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM { c with owes := true } c.now
  rw [hheard] at hh
  obtain rfl := TcpLayerArrive.ok_inj hh
  obtain ⟨_, ha, -, -, -, -, -, -, -, -, -, -, -, -, -, h2snd, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := TcpLayerArrive.ok_inj ha
  have hsnd : c2.incarnation.send = c.incarnation.send := h2snd.trans h1snd
  exact ⟨hwnd, by simp only [hsnd]⟩

#print axioms arrive_syn_sent_crossing_edge

/-- The first SYN,ACK can use the same fresh selection after the peer's SYN. -/
theorem crossing_preserves_fresh_iss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c after : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sackPerm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (mssSize : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok mssSize)
    (positive : mssSize ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sackPerm seg bytes shift =
      ok (.None, after))
    {key : Array U8 32#usize} {cutoff : Nat}
    (selected : TcpLayerTopTimersEmitRow.FreshIssSelected key c)
    (before : c.incarnation.isn_chosen_at.val / 1000 ≤ cutoff) :
    TcpLayerTopTimersEmitRow.FreshIssSelected key after ∧ after.incarnation.isn_chosen_at.val / 1000 ≤ cutoff := by
  obtain ⟨native, result, _, _, ends, _, _, _, _, _, _, iss, _⟩ :=
    arrive_syn_sent_crossing_facts bR bM eR eM c mss ws sackPerm seg bytes shift mssSize
      noAck noRst synSet room positive shiftBound
  have same : native = after := (Prod.mk.inj (TcpLayerArrive.ok_inj (result.symm.trans run))).2
  subst native
  have clock := crossing_keeps_isn_chosen_at bR bM eR eM c after mss ws sackPerm seg bytes shift
    mssSize noAck noRst synSet room positive shiftBound run
  exact ⟨selected.frame ends iss clock, by rwa [clock]⟩

#print axioms crossing_preserves_fresh_iss

/-- Nothing waits after a crossing `<SYN>`: our SYN is still unacknowledged. -/
theorem crossing_waits_not {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c after : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sackPerm : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {v : U64}
    (una : c.send.una = c.send.iss) (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false) (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sackPerm seg bytes shift = ok (.None, after)) :
    TcpEffect.waitedRow after = after := by
  obtain ⟨_, run', _, _, _, _, _, _, _, _, _, iss, una', _⟩ :=
    arrive_syn_sent_crossing_facts bR bM eR eM c mss ws sackPerm seg bytes shift v noAck noRst synSet room positive hshift
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run.symm.trans run')
  exact waitedRow_syn (una'.trans (una.trans iss.symm))

/-! ## The host's `take_general` -/

variable {M Bf Rn Rw Ow : Type}

/-- A crossing `<SYN>` on a quiet SYN-SENT row whose SYN was sent: the host's
`take_general` writes the row `arrive_syn_sent` returns (the one
`arrive_syn_sent_crossing_spec` describes), with no reply. -/
theorem take_general_synSent_crossing
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock v : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : row.agreed.receive_shift.val ≤ 14) :
    ∃ (after : conn.Conn Bf Rn) (rows_final : _),
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift = ok (.None, after) ∧
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, arrival⟩ := arrive_syn_sent_crossing_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := clock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive hshift
  obtain ⟨rows_final, take, count, read, other⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_process mem laws s net bytes sy ce
      now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw huna noRst
      (fun ackSet => absurd (noAck.symm.trans ackSet) Bool.false_ne_true) room positive arrival
  rw [crossing_waits_not _ _ _ _ (c := { row with now := clock }) sameUna noAck noRst synSet room positive hshift arrival] at read
  exact ⟨_, rows_final, arrival, take, count, read, other⟩

#print axioms take_general_synSent_crossing

end TcpLayerTopHandshakeSynSentCrossingRow
