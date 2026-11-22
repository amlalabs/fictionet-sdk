import RfcAcceptance
import TcpLayerAcceptable
import TcpLayerUser
import TcpLayerArrive
import TcpLayerSegmentOut
import TcpSegmentCheck
import TcpLayerHost

/-! # RFC acceptance: the TCP layer

The top theorems of `layers/tcp`, each checked against the TCP spec
(`rfc/tcp`, `TcpProtoSpec`). The mutant answers wrong on a segment Table 6
accepts. See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-- An empty ACK with sequence number 0: no data, no SYN, no FIN. -/
def emptyAck : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

#rfc_acceptance TcpLayerAcceptable.acceptable_rfc
  (witness := ⟨4294967296#u64, 0#u64, 0#u32, 0#u64, emptyAck, by decide, by decide, by decide,
    by decide, by decide, by decide, trivial⟩)
  (mutant arrive.acceptable := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    have h := claim 4294967296#u64 0#u64 0#u32 0#u64 emptyAck (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [Result.ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 9164632786231243399)


/-! ## The user calls (`TcpLayerUser`)

Rows for the witnesses and refutations: every field the default of its
type (CLOSED, no FIN), then the state and FIN each case needs. -/

deriving instance Inhabited for fictionet_core.rtt.Interval, fictionet_core.rtt.Estimate,
  fictionet_core.rtt.TcpConfig, fictionet_core.rtt.Tcp, fictionet_proto_tcp.segment.Network,
  conn.State, conn.Opened, conn.Isn, conn.Ends, conn.Bound, conn.Reset, ring.Ring, conn.Fin,
  conn.Sending, assemble.Early, conn.Receiving, conn.Scaling, conn.Stamps, conn.Agreed,
  conn.Timers, congestion.Recovery, congestion.Congestion, conn.Nagle, conn.KeepAlive,
  conn.Answered, conn.Idle, conn.Resend, conn.Conn

/-- A row in ESTABLISHED, no CLOSE. -/
def heldRow : conn.Conn Unit :=
  { (default : conn.Conn Unit) with
    state := .Established, send := { (default : conn.Conn Unit).send with fin := .None } }

/-- A CLOSED row. -/
def closedRow : conn.Conn Unit :=
  { (default : conn.Conn Unit) with
    state := .Closed, send := { (default : conn.Conn Unit).send with fin := .None } }

/-- A row in FIN-WAIT-1 after CLOSE. -/
def closingRow : conn.Conn Unit :=
  { (default : conn.Conn Unit) with
    state := .FinWait1, send := { (default : conn.Conn Unit).send with fin := .Queued } }

/-- An active OPEN to the multicast group 224.0.0.1 (MUST-46's example
class) from 0.0.0.1, port 80. -/
def groupEnds : conn.Ends :=
  { network := .V4 1#u32 3758096385#u32, local_port := 1#u16, remote_port := 80#u16 }

theorem no_refusals (net : TcpProtoSpec.Network) :
    TcpProtoSpec.RefusedOk (Message := Unit) net [] := by
  intro pe h; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at h

#rfc_acceptance TcpLayerUser.calls_sockets
  (witness := ⟨Unit, heldRow, 0, ⟨by simp [heldRow], by simp [heldRow]⟩, by simp [heldRow], trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok (some .ConnectionClosing))
  (refutes := fun claim => by
    have h := (claim heldRow 0 ⟨by simp [heldRow], by simp [heldRow]⟩ (by simp [heldRow])).1
    simp only [heldRow, Sockets.afterCommand] at h
    exact absurd h (by simp))
  (pin := 632710891318009993)

#rfc_acceptance TcpLayerUser.calls_rfc
  (witness := ⟨Unit, Unit, closedRow, .ipv4 0 0, [], 0, no_refusals _, by simp,
    by simp [closedRow], by simp [closedRow], by simp [closedRow], by simp [closedRow],
    by simp [closedRow], [], none, trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok (some .ConnectionClosing))
  (refutes := fun claim => by
    have h := (claim closedRow (.ipv4 0 0) ([] : List (TcpProtoSpec.Entry Unit)) 0 (no_refusals _)
      (by simp) (by simp [closedRow]) (by simp [closedRow]) (by simp [closedRow])
      (by simp [closedRow]) (by simp [closedRow]) [] none).1 .ConnectionClosing rfl
    have := h ([], TcpProtoSpec.Entry.refused 0 (TcpProtoSpec.UserCall.send [] false true)
      TcpProtoSpec.CallError.connectionClosing) (by simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux])
    simp at this)
  (pin := 1691001345469771528)

#rfc_acceptance TcpLayerUser.open_active_rfc
  (witness := ⟨Unit, Unit, closedRow, .ipv4 1 3758096385, [], 0, none, groupEnds, no_refusals _,
    by simp [closedRow], by simp [groupEnds], by simp [groupEnds], rfl, trivial⟩)
  (mutant user.Conn.open_active_refusal := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := (claim closedRow (.ipv4 1 3758096385) ([] : List (TcpProtoSpec.Entry Unit)) 0 none
      groupEnds (no_refusals _) (by simp [closedRow]) (by simp [groupEnds]) (by simp [groupEnds])
      rfl).2 (Or.inl rfl) (by decide)
    simp at h)
  (pin := 3395704396724580614)

#rfc_acceptance TcpLayerUser.send_after_close_rfc
  (witness := ⟨Unit, Unit, heldRow, [], 0, [], by
      intro pe h; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at h,
    by simp, by simp [heldRow, user.Conn.send_refusal], trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok none)
  (refutes := fun claim => by
    have h := claim closingRow [TcpProtoSpec.Entry.user (Message := Unit) 0 .close] 0 []
      (by intro pe hpe; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at hpe; subst hpe; trivial)
      (by simp [closingRow]) rfl
    have := h ([TcpProtoSpec.Entry.user 0 .close],
      TcpProtoSpec.Entry.user 0 (TcpProtoSpec.UserCall.send [] false true))
      (by simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux])
    simp [TcpProtoSpec.Entry.closeCall] at this)
  (pin := 13103234640574530697)
/-! ## The arrival -/

/-- The send and receive buffers of the example rows: slices. -/
def asRef : core.convert.AsRef (Slice U8) (Slice U8) := ⟨fun x => ok x⟩
def asMut : core.convert.AsMut (Slice U8) (Slice U8) := ⟨fun x => ok (x, fun y => y)⟩

/-- An ACK segment with no data: sequence and acknowledgment numbers 0, the
checksum right for IPv4 between 0.0.0.0 and 0.0.0.0. -/
def ackBytes : List U8 := [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
  80#u8, 16#u8, 0#u8, 0#u8, 175#u8, 213#u8, 0#u8, 0#u8]

/-- What `rfc/tcp` decodes `ackBytes` to. -/
def ackSeg : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 0, dstPort := 0, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 0, checksum := 0xAFD5, urgent := 0 },
    options := [], data := [] }

theorem ack_decodes : TcpProtoSpec.decode (TcpProtoSpec.Network.ipv4 (UScalar.bv (0#u32)) (UScalar.bv (0#u32)))
    ((sl ackBytes).val.map (fun b : U8 => UInt8.ofNat (UScalar.val b))) = .ok ackSeg := by
  rw [sl_val]; decide +kernel

/-- An established row whose RCV.NXT is the position of sequence number 1
and whose receive window is closed; nothing else read. -/
def row : conn.Conn (Slice U8) where
  state := .Established
  opened := .Active
  ends := { network := v4, local_port := 0#u16, remote_port := 0#u16 }
  send :=
    { iss := 4294967296#u64, una := 4294967296#u64, «next» := 4294967296#u64,
      «max» := 4294967296#u64, window := 0#u64, wl1 := 4294967296#u64, wl2 := 4294967296#u64,
      max_window := 0#u64, buffer := { storage := sl [], start := 0#usize, len := 0#usize },
      fin := .None }
  recv :=
    { irs := 4294967296#u64, «next» := 4294967297#u64, edge := 4294967297#u64,
      urgent := 4294967297#u64, fin := false,
      buffer := { storage := sl [], start := 0#usize, len := 0#usize },
      early := { starts := Std.Array.repeat 4#usize 0#u64, ends := Std.Array.repeat 4#usize 0#u64,
                 len := 0#usize },
      unacknowledged := 0#u8 }
  agreed :=
    { send_mss := 536#u64, receive_mss := 1460#u64, send_shift := 0#u8, receive_shift := 0#u8,
      stamps := .Off, scaling := .Off }
  ts_recent := 0#u32
  last_ack_sent := 4294967297#u64
  timers := { retransmit := 0#u64, persist := 0#u64, time_wait := 0#u64, ack := 0#u64, idle := 0#u64, wake := 0#u64 }
  rtt := { estimate := none, rto := 0#u128, backoffs := 0#u8, short_syn_timeout := false }
  rtt_config := { granularity := 0#u64, initial_rto := 0#u64, minimum := 0#u64, maximum := none }
  congestion :=
    { cwnd := 0#u64, ssthresh := 0#u64, mss := 0#u64, duplicate_acks := 0#u64,
      recovery := .None, round_end := 0#u64 }
  ack_owed := false
  ack_delay_ms := 0#u64
  nagle := .On
  last_send := 0#u64
  now := 0#u64
  changed := false
  owes := false
  isn := .Seated
  bound := .Any
  reset := .None
  keep_alive_ms := 0#u64
  user_timeout_ms := 0#u64
  last_heard := 0#u64
  keep_alive_from := 0#u64
  probes_unanswered := 0#u8
  keep_alive_owed := .No
  outstanding_since := 0#u64
  probe_answered := .No
  idle := .Off
  resend := .No
  keep_alive_at := 0#u64
  user_timeout_at := 0#u64

/-- Outside TIME-WAIT the FIN-again check leaves the row as it is. -/
theorem time_wait_again_est {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (sg : arrive.Seg)
    (hst : c.state = .Established) :
    arrive.Conn.time_wait_again iR iM c sg = ok c := by
  unfold arrive.Conn.time_wait_again
  rw [hst]
  simp only [bind_ok, TcpLayerArrive.has_fin, TcpLayerArrive.has_syn, uncurry_apply_pair,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [← hst]

theorem arrive_open_refuses {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (sg : arrive.Seg) (bytes : Slice U8)
    (L W : U64) (hL : arrive.segment_length sg = ok L)
    (hW : conn.Conn.receive_window iR iM { c with owes := true } = ok W)
    (hacc : arrive.acceptable c.recv.next W sg.seq L = ok false)
    (hst : c.state = .Established) :
    ∃ r c', arrive.Conn.arrive_open iR iM c sg bytes = ok (r, c') := by
  unfold arrive.Conn.arrive_open
  rw [hL, bind_ok, TcpLayerArrive.paws_rejects_eq, bind_ok, hW, bind_ok, hacc, bind_ok]
  simp only [TcpLayerArrive.has_rst, bind_ok]
  rw [show ∀ x : Bool, (x || decide (¬ false = true)) = true from fun x => by simp]
  simp only [↓reduceIte]
  repeat' split
  all_goals first
    | exact ⟨_, _, rfl⟩
    | (rw [time_wait_again_est iR iM { c with ack_owed := true, owes := true } sg hst, bind_ok]
       exact ⟨_, _, rfl⟩)

theorem seg_of_ok (d : fictionet_proto_tcp.segment.Decoded) (len : Usize)
    (h : 4 * d.fields.data_offset.val ≤ len.val) : arrive.seg_of d len ⦃ _ => True ⦄ := by
  unfold arrive.seg_of
  have hd := d.fields.data_offset.hBounds
  step*
  have hi : i.val = d.fields.data_offset.val := by
    rw [i_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt
    have : d.fields.data_offset.val < 256 := by simpa using hd
    have : 256 ≤ 2 ^ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    omega
  split <;> (simp only [bind_ok]; step*)

/-- `row` takes the octets `ackBytes`: the arrival completes. -/
theorem witness_arrive : ∃ (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn (Slice U8)),
    fictionet_proto_tcp.segment.decode v4 (sl ackBytes) = ok (.Ok d) ∧
    arrive.seg_of d (Slice.len (sl ackBytes)) = ok sg ∧
    arrive.Conn.arrive_open asRef asMut row sg (sl ackBytes) = ok (reply, c') := by
  obtain ⟨r, hr, hm⟩ := TcpSegmentRfc.decode_rfc v4 (sl ackBytes)
  have hdec := ack_decodes
  simp only [v4] at hm hr ⊢
  rw [hdec] at hm
  rcases r with d | e
  · obtain ⟨hh, -⟩ := hm
    have hoff : d.fields.data_offset.val = 5 := by
      have := congrArg TcpProtoSpec.Header.dataOffset hh; simpa [ackSeg] using this.symm
    have hlen : (Slice.len (sl ackBytes)).val = 20 := by simp [sl, ackBytes]
    obtain ⟨sg, hsg, -⟩ := TcpLayerAcceptable.ok_of_spec (seg_of_ok d _ (by rw [hoff, hlen]))
    obtain ⟨gseq, gack, gfl, -, gat, gtext, -, gst⟩ := TcpLayerArrive.seg_of_facts d _ sg hsg
    rw [hlen, hoff] at gtext
    have hseq0 : sg.seq.val = 0 := by
      have := congrArg TcpProtoSpec.Header.seq hh
      simp only [ackSeg] at this
      have e := congrArg UInt32.toNat this
      rw [gseq]
      rw [TcpLayerArrive.ofNat32] at e
      have := d.fields.sequence.hBounds
      simp at this e
      omega
    have hfl : TcpProtoSpec.Flags.ofNat sg.flags.val = TcpProtoSpec.Flags.ofNat 16 := by
      have := congrArg TcpProtoSpec.Header.flags hh
      simp only [ackSeg] at this
      rw [gfl]; exact this.symm
    obtain ⟨L, hL, hLv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerArrive.segment_length_spec sg (by omega))
    rw [hfl] at hLv
    have hL0 : L.val = 0 := by rw [hLv, gtext]; decide
    obtain ⟨W, hW, hWv⟩ := TcpLayerArrive.receive_window_eq asRef asMut { row with owes := true }
    have hW0 : W.val = 0 := by rw [hWv]; rfl
    have hacc := TcpLayerAcceptable.acceptable_rfc row.recv.next W sg.seq L ackSeg (by decide)
      (by decide) (by rw [hW0]; decide) (by rw [hL0]; decide) (by rw [hseq0]; rfl)
      (by rw [hL0]; decide)
    rw [hW0] at hacc
    have hf : TcpProtoSpec.acceptable (UInt32.ofNat row.recv.next.val) 0 ackSeg = false := by
      decide +kernel
    rw [hf] at hacc
    obtain ⟨r, c', ho⟩ := arrive_open_refuses asRef asMut row sg (sl ackBytes) L W hL hW hacc rfl
    exact ⟨d, sg, r, c', hr, hsg, ho⟩
  · exact hm.elim


#rfc_acceptance TcpLayerArrive.arrive_rfc
  (witness := by
    obtain ⟨d, sg, r, c', h1, h2, h3⟩ := witness_arrive
    exact ⟨Slice U8, asRef, asMut, row, v4, sl ackBytes, ackSeg, d, sg, r, c', ack_decodes, h1, h2,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h3,
      trivial⟩)
  (mutant arrive.Conn.arrive_open := fun _ _ c _ _ => ok (.None, c))
  (refutes := fun claim => by
    obtain ⟨d, sg, r, c', h1, h2, -⟩ := witness_arrive
    have h := (claim asRef asMut row v4 (sl ackBytes) ackSeg d sg .None row ack_decodes h1 h2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl).2.1 (by decide +kernel)
    have hr : ackSeg.header.flags.rst = false := by decide
    have h2 := (h.2.2 hr).2 (fun x => by have := x.1; simp [row] at this)
    have := congrArg conn.Conn.owes h2
    simp [row] at this)
  (pin := 813511692432761668)

/-! ## The segment out -/

def rowA : conn.Conn (Slice U8) where
  state := .Established
  opened := .Active
  ends := { network := v4, local_port := 0#u16, remote_port := 0#u16 }
  send :=
    { iss := 4294967296#u64, una := 4294967297#u64, «next» := 4294967297#u64,
      «max» := 4294967297#u64, window := 0#u64, wl1 := 4294967296#u64, wl2 := 4294967296#u64,
      max_window := 0#u64, buffer := { storage := sl [], start := 0#usize, len := 0#usize },
      fin := .None }
  recv :=
    { irs := 4294967296#u64, «next» := 4294967297#u64, edge := 4294967297#u64,
      urgent := 4294967297#u64, fin := false,
      buffer := { storage := sl [], start := 0#usize, len := 0#usize },
      early := { starts := Std.Array.repeat 4#usize 0#u64, ends := Std.Array.repeat 4#usize 0#u64,
                 len := 0#usize },
      unacknowledged := 0#u8 }
  agreed :=
    { send_mss := 536#u64, receive_mss := 1460#u64, send_shift := 0#u8, receive_shift := 0#u8,
      stamps := .Off, scaling := .Off }
  ts_recent := 0#u32
  last_ack_sent := 4294967297#u64
  timers := { retransmit := 0#u64, persist := 0#u64, time_wait := 0#u64, ack := 0#u64, idle := 0#u64, wake := 0#u64 }
  rtt := { estimate := none, rto := 0#u128, backoffs := 0#u8, short_syn_timeout := false }
  rtt_config := { granularity := 0#u64, initial_rto := 0#u64, minimum := 0#u64, maximum := none }
  congestion :=
    { cwnd := 0#u64, ssthresh := 0#u64, mss := 0#u64, duplicate_acks := 0#u64,
      recovery := .None, round_end := 0#u64 }
  ack_owed := true
  ack_delay_ms := 0#u64
  nagle := .On
  last_send := 0#u64
  now := 0#u64
  changed := false
  owes := true
  isn := .Seated
  bound := .Any
  reset := .None
  keep_alive_ms := 0#u64
  user_timeout_ms := 0#u64
  last_heard := 0#u64
  keep_alive_from := 0#u64
  probes_unanswered := 0#u8
  keep_alive_owed := .No
  outstanding_since := 0#u64
  probe_answered := .No
  idle := .Off
  resend := .No
  keep_alive_at := 0#u64
  user_timeout_at := 0#u64

def rowT : conn.Conn (Slice U8) := { rowA with state := .TimeWait }

def ackPlan : output.Plan := { flags := 16#u8, seq := 4294967297#u64, text := 0#u64 }

theorem plan_T : output.Conn.plan asRef asMut rowT = ok (.Segment ackPlan) := by
  simp [output.Conn.plan, output.Conn.plan_ack, output.segment_or_nothing, rowT, rowA, ackPlan,
    arrive.ACK]

theorem sat_sub_val (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  obtain ⟨r, hr, hv⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec a b)
  unfold seq.sub0 at hr
  rw [← TcpLayerArrive.ok_inj hr] at hv
  exact hv

theorem window_field_ok {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (f : U8) (st : Slice U8)
    (hst : iR.as_ref c.recv.buffer.storage = ok st) (hl : c.recv.buffer.len.val ≤ st.length)
    (hsh : c.agreed.receive_shift.val < 64)
    (hk : c.recv.edge.val - c.recv.next.val + c.agreed.send_mss.val ≤ U64.max) :
    output.Conn.window_field iR iM c f ⦃ _ => True ⦄ := by
  unfold output.Conn.window_field conn.Conn.window_offered conn.Conn.receive_window
    conn.Conn.update_step ring.Ring.capacity conn.Conn.room ring.Ring.room seq.sub0 seq.min64
  simp only [hst, bind_ok, lift]
  step*
  all_goals first
    | (split <;> simp <;> done)
    | (have e1 := sat_sub_val c.recv.edge c.recv.next
       have e2 := TcpLayerArrive.cast_usize_u64 x
       split
       all_goals
         try step*
         all_goals
           try split
           all_goals
             try step*
             all_goals (try (split <;> simp)))

theorem options_ok {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (f : U8)
    (hs : c.agreed.stamps = .Off) (hf : f &&& arrive.SYN = 0#u8) :
    output.Conn.options iR iM c f = fictionet_proto_tcp.segment.Summary.absent := by
  unfold output.Conn.options
  simp [hs, hf, lift]

theorem outgoing_ok {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (pl : output.Plan) (st : Slice U8)
    (hst : iR.as_ref c.recv.buffer.storage = ok st) (hl : c.recv.buffer.len.val ≤ st.length)
    (hsh : c.agreed.receive_shift.val < 64)
    (hk : c.recv.edge.val - c.recv.next.val + c.agreed.send_mss.val ≤ U64.max)
    (hs : c.agreed.stamps = .Off) (hf : pl.flags &&& arrive.SYN = 0#u8) :
    ∃ o, output.Conn.outgoing iR iM c pl = ok o ∧
      fictionet_proto_tcp.segment.Summary.absent = ok o.options := by
  unfold output.Conn.outgoing
  simp only [lift, bind_ok, seq.wire]
  obtain ⟨w, hw, -⟩ := TcpLayerAcceptable.ok_of_spec (window_field_ok iR iM c pl.flags st hst hl hsh hk)
  have hopt := options_ok iR iM c pl.flags hs hf
  obtain ⟨ab, hab⟩ : ∃ ab, fictionet_proto_tcp.segment.Summary.absent = ok ab := ⟨_, rfl⟩
  split <;> simp only [bind_ok, uncurry_apply_pair, hw, hopt, hab] <;> exact ⟨_, rfl, rfl⟩

theorem absent_facts (ab : fictionet_proto_tcp.segment.Summary)
    (h : fictionet_proto_tcp.segment.Summary.absent = ok ab) :
    ab.sack_len.val = 0 ∧ TcpSegmentRfc.optBytesR ab = [] := by
  unfold fictionet_proto_tcp.segment.Summary.absent at h
  obtain rfl := TcpLayerArrive.ok_inj h
  simp [TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR, TcpSegmentRfc.wsR, TcpSegmentRfc.tsR,
    TcpSegmentRfc.spR, TcpSegmentRfc.sackR]


theorem build_ok {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (pl : output.Plan) (o : fictionet_proto_tcp.segment.Outgoing)
    (ho : output.Conn.outgoing iR iM c pl = ok o)
    (hab : fictionet_proto_tcp.segment.Summary.absent = ok o.options) (ht : pl.text.val = 0) :
    ∃ b, output.Conn.build iR iM c pl = ok (some b) ∧ b.header.val = 20 := by
  obtain ⟨hs0, hob⟩ := absent_facts _ hab
  unfold output.Conn.build
  rw [ho, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hp⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpSegmentRfc.header_len_spec c.ends.network o 0#usize (UScalar.cast UScalarTy.Usize pl.text))
  rw [hr]
  have hcast : (UScalar.cast UScalarTy.Usize pl.text).val = 0 := by
    rw [UScalar.cast_val_eq, ht]; simp
  rcases r with _ | hl
  · exfalso
    simp only [TcpSegmentRfc.HlOut, hs0, hob, hcast] at hp
    cases hn : c.ends.network <;> simp [hn, TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen] at hp
  · simp only [TcpSegmentRfc.HlOut, hob, hcast] at hp
    refine ⟨{ plan := pl, outgoing := o, header := hl }, by simp only [bind_ok], ?_⟩
    simp only [List.length_nil] at hp
    simp only
    have : (0#usize : Usize).val = 0 := by simp
    omega

theorem copy_text_empty {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (sum : fictionet_codec.checksum.Internet)
    (offset : Usize) (out : Slice U8) (st : Slice U8)
    (hst : iR.as_ref c.send.buffer.storage = ok st) (h0 : out.length = 0) :
    ∃ r, output.Conn.copy_text iR iM c sum offset out = ok r := by
  unfold output.Conn.copy_text ring.Ring.run_at
  have hl : Slice.len out = 0#usize := UScalar.eq_of_val_eq (by simpa using h0)
  simp only [hst, bind_ok, hl, ↓reduceIte, lift, uncurry_apply_pair]
  have he : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
  obtain ⟨⟨sm, back⟩, hsm, hsmv, hsml, -⟩ := TcpLayerAcceptable.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := (Std.Array.empty U8).to_slice.len } out (by simp [he]))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hsm, bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨n, sum1, s1⟩, hc, -⟩ := TcpLayerAcceptable.ok_of_spec
    (CodecMeaning.copy_spec sum (Std.Array.empty U8).to_slice sm (by
      have : sm.val.length = sm.length := rfl
      rw [he, this, hsml]; simp [he]) (by rw [he]; simp only [List.length_nil, Nat.zero_add]; scalar_tac))
  rw [hc, bind_ok]
  simp only [uncurry_apply_pair, core.slice.Slice.is_empty, bind_ok]
  have h0' : ((Std.Array.empty U8).to_slice).length = 0 := by simp [Slice.length, he]
  simp only [h0', decide_true, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem write_ok {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (c : conn.Conn B) (b : output.Built) (out : Slice U8)
    (st : Slice U8) (hst : iR.as_ref c.send.buffer.storage = ok st)
    (ht : b.plan.text.val = 0) (hh : b.header.val = 20) (hout : out.length = 20)
    (hab : fictionet_proto_tcp.segment.Summary.absent = ok b.outgoing.options) :
    ∃ out', output.Conn.write iR iM c b out = ok (true, out') := by
  obtain ⟨hs0, hob⟩ := absent_facts _ hab
  unfold output.Conn.write
  simp only [lift, bind_ok]
  have htc : (UScalar.cast UScalarTy.Usize b.plan.text).val = 0 := by
    rw [UScalar.cast_val_eq, ht]; simp
  obtain ⟨i1, hi1, hi1v⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := b.header) (y := UScalar.cast UScalarTy.Usize b.plan.text) (by
      rw [htc, hh]; scalar_tac))
  rw [hi1, bind_ok]
  have hne : (Slice.len out != i1) = false := by
    simp only [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; rw [hi1v, htc, hh]; exact hout
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨s1, back⟩, hs1, hs1v, hs1l, hback⟩ := TcpLayerAcceptable.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
      (by show b.header.val ≤ out.length; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨o, s2⟩, hbeg, hp⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpSegmentRfc.begin_spec c.ends.network b.outgoing (Std.Array.empty U8).to_slice s1
      (UScalar.cast UScalarTy.Usize b.plan.text))
  rw [hbeg, bind_ok]
  simp only [uncurry_apply_pair]
  have he : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
  have hhl : TcpSegmentRfc.HlOut c.ends.network b.outgoing ((Std.Array.empty U8).to_slice).length
      (UScalar.cast UScalarTy.Usize b.plan.text).val (some (Slice.len s1)) := by
    simp only [TcpSegmentRfc.HlOut, hs0, hob, Slice.len_val, htc, Slice.length, he, List.length_nil]
    have : s1.val.length = 20 := by rw [← hh]; exact hs1l
    rw [this]
    cases hn : c.ends.network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  rcases o with _ | sum
  · exact absurd hhl hp.2
  obtain ⟨-, hs2v, -⟩ := hp
  simp only
  obtain ⟨i2, hi2, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec b.plan.seq c.send.una)
  rw [hi2, bind_ok]
  have hbl : (back s2).length = 20 := by
    show (back s2).val.length = 20
    have hb' : ∀ s', (back s').val = out.val.setSlice! 0 s'.val := hback
    rw [hb', List.length_setSlice!]; exact hout
  obtain ⟨⟨s3, back1⟩, hs3, hs3v, hs3l, hback1⟩ := TcpLayerAcceptable.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header } (back s2)
      (by show b.header.val ≤ (back s2).length; omega))
  rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3, bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨sum1, s4⟩, hct⟩ := copy_text_empty iR iM c sum (UScalar.cast UScalarTy.Usize i2) s3 st hst
    (by rw [hs3l]; simp only; omega)
  rw [hct, bind_ok]
  simp only [uncurry_apply_pair]
  have hb1l : (back1 s4).length = 20 := by
    show (back1 s4).val.length = 20
    have hb' : ∀ s', (back1 s').val = (back s2).val.setSlice! b.header.val s'.val := hback1
    rw [hb', List.length_setSlice!]; exact hbl
  obtain ⟨⟨s5, back2⟩, hs5, hs5v, hs5l, -⟩ := TcpLayerAcceptable.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } (back1 s4)
      (by show b.header.val ≤ (back1 s4).length; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5, bind_ok]
  simp only [uncurry_apply_pair]
  unfold fictionet_proto_tcp.segment.seal
  obtain ⟨v, hv, -⟩ := TcpLayerAcceptable.ok_of_spec (CodecMeaning.value_spec sum1)
  rw [hv, bind_ok]
  obtain ⟨s6, hs6, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpSegmentRfc.put16_spec s5 16#usize v (by simp only at hs5l; rw [hs5l, hh]; simp))
  rw [hs6, bind_ok]
  exact ⟨_, rfl⟩



/-- The plan, header and octets of `rowT`'s ACK, which complete. -/
theorem witness_out : ∃ (b : output.Built) (out' : Slice U8),
    output.Conn.build asRef asMut rowT ackPlan = ok (some b) ∧
    output.Conn.write asRef asMut rowT b (sl (List.replicate 20 0#u8)) = ok (true, out') := by
  obtain ⟨o, ho, hab⟩ := outgoing_ok asRef asMut rowT ackPlan (sl []) rfl (by simp [rowT, rowA])
    (by simp [rowT, rowA]) (by simp only [rowT, rowA]; scalar_tac) rfl
    (by apply UScalar.eq_of_val_eq; simp [ackPlan, arrive.SYN, UScalar.val_and])
  obtain ⟨b, hb, hh⟩ := build_ok asRef asMut rowT ackPlan o ho hab (by simp [ackPlan])
  obtain ⟨hbp, hbo⟩ := TcpLayerSegmentOut.build_facts asRef asMut rowT ackPlan b hb
  rw [hbo] at ho
  obtain rfl := TcpLayerArrive.ok_inj ho
  obtain ⟨out', hw⟩ := write_ok asRef asMut rowT b (sl (List.replicate 20 0#u8)) (sl []) rfl
    (by rw [hbp]; simp [ackPlan]) hh (by simp [Slice.length]) hab
  exact ⟨b, out', hb, hw⟩

#rfc_acceptance TcpLayerSegmentOut.segment_out_rfc
  (witness := by
    obtain ⟨b, out', hb, hw⟩ := witness_out
    exact ⟨Slice U8, asRef, asMut, rowT, ackPlan, b, sl (List.replicate 20 0#u8), out',
      by decide, by decide, by decide, by decide, plan_T, hb, hw, trivial⟩)
  (mutant output.Conn.write := fun _ _ _ _ out => ok (true, out))
  (refutes := fun claim => by
    obtain ⟨b, out', hb, -⟩ := witness_out
    obtain ⟨s, hs, -⟩ := claim asRef asMut rowT ackPlan b (sl (List.replicate 20 0#u8))
      (sl (List.replicate 20 0#u8)) (by decide) (by decide) (by decide) (by decide) plan_T hb rfl
    revert hs
    simp [rowT, rowA, v4, TcpProtoSpec.decode, TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt,
      TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 12136902561254719399)

/-! ## The host (`TcpLayerHost`) -/

/-- A datagram IP hands up with no verdict against it: unicast, no
directed broadcast or anycast source. -/
def plainDatagram : fictionet_interface_datagrams.Datagram (Slice U8) :=
  { packet := ⟨[], by simp⟩, start := 0#u32, «end» := 0#u32,
    specific := .Destination, link := .Unicast, reply_allowed := true,
    directed_broadcast := false, source_directed_broadcast := false, from_outside := true,
    source_anycast := false }

/-- A SYN with no options, ports 1 and 2. -/
def synSeg : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 2, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

/-- MUST-57's example: a SYN from 0.0.0.1 to the multicast group
224.0.0.1 (this host's address in it is a group). -/
def toGroup : fictionet_proto_tcp.segment.Network := .V4 1#u32 3758096385#u32

#rfc_acceptance TcpLayerHost.syn_ignored_rfc
  (witness := ⟨plainDatagram, toGroup, 2#u8, synSeg, rfl, trivial⟩)
  (mutant syn_ignored := fun _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨syns, -, h⟩ := claim plainDatagram toGroup 2#u8 synSeg rfl
    simp [plainDatagram, toGroup, synSeg, TcpProtoSpec.discardsSyn,
      TcpProtoSpec.Network.localGroup] at h)
  (pin := 0)

def unitRef : core.convert.AsRef Unit (Slice U8) := ⟨fun _ => ok ⟨[], by simp⟩⟩
def unitMut : core.convert.AsMut Unit (Slice U8) := ⟨fun _ => ok (⟨[], by simp⟩, fun _ => ())⟩
def noRows : fictionet_core.layer.Rows Unit (conn.Conn Unit) :=
  ⟨fun _ => ok 0#usize, fun _ _ => ok none, fun s _ => ok (none, fun _ => s)⟩

/-- A reset for nothing, as `Tcp::new` fills the queue. -/
def noReset : Owed :=
  { ends := { network := .V4 0#u32 0#u32, local_port := 0#u16, remote_port := 0#u16 },
    seq := 0#u32, ack := 0#u32, flags := 0#u8 }

def noBuilt : output.Built :=
  { plan := { flags := 0#u8, seq := 0#u64, text := 0#u64 },
    outgoing := { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
      acknowledgment := 0#u32, flags := 0#u8, window := 0#u16, urgent := 0#u16,
      options := { mss := none, window_scale := none, timestamps := none, sack_permitted := .No,
        sack := ⟨List.replicate 4 { left := 0#u32, right := 0#u32 }, by simp⟩, sack_len := 0#u8 } },
    header := 0#usize }

/-- A host holding four resets. -/
def fullHost : Tcp Unit Unit :=
  { rows := (), buffers := (), owed := ⟨List.replicate 4 noReset, by simp⟩,
    owed_start := 0#usize, owed_len := 4#usize, key := ⟨List.replicate 32 0#u8, by simp⟩,
    turn := 0#usize, prepared := .Nothing, built := noBuilt }

#rfc_acceptance TcpLayerHost.untaken_while_owed
  (witness := ⟨Unit, Unit, unitRef, unitMut, noRows, fullHost, toGroup, ⟨[], by simp⟩, .Taken,
    0#u64, by simp [fullHost, OWED_MAX], by decide, trivial⟩)
  (mutant Tcp.take := fun _ _ _ s _ _ _ _ => ok (.Dropped, s))
  (refutes := fun claim => by
    have h := (claim (B := Unit) (R := Unit) unitRef unitMut noRows fullHost toGroup ⟨[], by simp⟩
      .Taken 0#u64 (by simp [fullHost, OWED_MAX]) (by decide)).1
    simp at h)
  (pin := 0)

end TcpLayerAcceptance
