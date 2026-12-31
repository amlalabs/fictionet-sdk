import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.TakeSegSpec.Decode
import TcpLayer.Lemmas.DataArrives.OpenText
import TcpLayer.Lemmas.DataArrives.Predicted
import TcpLayer.Lemmas.Handshake.SynSent.Est.AnswerWindow
import TcpLayer.Top.Join.RowTaken

/-! # The answer to a SYN, and text at RCV.NXT, at a row of the host

`RowTaken.answered`: the answer `<SYN,ACK>` to a SYN, with no options and no text, leaves the row that waits for it
CLOSED or with the window of the SYN open. `RowTaken.text_taken`: text at RCV.NXT inside the
window is taken, or the timers closed the row before it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerAnswerWindow TcpLayerDataArrives TcpLayerRowTimers TcpLayerSegmentRead TcpLayerTopInv
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
  {decoded : fictionet_proto_tcp.segment.Decoded} {row next : conn.Conn Bf Rn} {seg : TcpProtoSpec.Segment}
  {sg : arrive.Seg}

/-- What TCP reads of a segment without options. -/
structure ReadBare (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (seg : TcpProtoSpec.Segment)
    (bytes : Slice U8) : Prop where
  unscaled : decoded.options.window_scale = none
  sackless : decoded.options.sack_len = 0#u8
  stampless : sg.stamps = none
  source : seg.header.srcPort = UInt16.ofNat decoded.fields.source_port.val
  destination : seg.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val
  seq : seg.header.seq = UInt32.ofNat sg.seq.val
  ack : seg.header.ack = UInt32.ofNat sg.ack.val
  flags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val
  window : seg.header.window = UInt16.ofNat decoded.fields.window.val
  text : sg.text.val = bytes.length - 20
  data : seg.data = TcpSegmentRfc.tb (bytes.val.drop 20)

theorem read_bare (dec : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok seg)
    (five : seg.header.dataOffset = 5) (plain : seg.options = [])
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (made : arrive.seg_of decoded (Slice.len bytes) = ok sg) : ReadBare decoded sg seg bytes := by
  obtain ⟨seg', accept, header, rep⟩ := TcpLayerCalls.decode_received_rfc_detailed net bytes _ decode
  have accept : TcpProtoSpec.Received (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) (.accept seg') := by
    cases net <;> exact accept
  obtain rfl := (TcpProtoSpec.Wire.received_accept_iff_decode _ _ _ _ dec).mp accept
  rw [plain] at rep
  obtain ⟨seq, ack, flags, -, -, text, -, stamps⟩ := TcpLayerArrive.seg_of_facts _ _ _ made
  obtain ⟨same, -, -, -, -, data⟩ := decoded_parts dec
  rw [TcpProtoSpec.payload, show TcpProtoSpec.headerLen _ = 4 * 5 by rw [← five, same]; rfl,
    TcpSegmentRfc.tb, ← List.map_drop] at data
  rw [header] at five
  replace five : decoded.fields.data_offset.val = 5 := five
  rw [five, Slice.len_val] at text
  exact ⟨Option.map_eq_none_iff.mp rep.ws, (TcpLayerTopDataTakePredictedDecode.rep_nil _ rep).2,
    by rw [stamps, (TcpLayerTopDataTakePredictedDecode.rep_nil _ rep).1]; rfl,
    by rw [header], by rw [header], by rw [header, seq], by rw [header, ack], by rw [header, flags],
    by rw [header], text, data⟩

/-- The answer owes no reset. -/
private theorem answer_wanted {s : Tcp M Bf Rn Rw Ow} {i : Usize} {mss : Option U16} {mtu : U32}
    (answer : NextAnswer row sg)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (owes : Tcp.row_would_owe_reset mem s i sg = ok true ∨ Tcp.syn_would_owe_reset mem s i sg mss net mtu = ok true) :
    False := by
  have flag (bit : U8) : arrive.has sg.flags bit = ok ((18#u8 &&& bit) != 0#u8) := by
    rw [TcpLayerHas.has_eq, answer.flags]
  rcases owes with owes | owes
  · obtain ⟨ack, lifted, above, -, sent⟩ := answer.acks
    have wanted := TcpLayerRowWouldOweReset.of_run mem (.synSent read (by rw [flag, arrive.RST_eq]; rfl) answer.state
      (by rw [flag, arrive.ACK_eq]; rfl) lifted)
    have out := Library.ok_inj (wanted.symm.trans owes)
    simp [TcpLayerRowWouldOweReset.synSentUnacceptable, answer.quiet, not_le_of_gt above, not_lt_of_ge sent] at out
  · unfold Tcp.syn_would_owe_reset at owes
    rw [flag, arrive.SYN_eq, flag, arrive.RST_eq, read] at owes
    simp only [bind_ok, answer.state] at owes
    obtain ⟨_, run, zero⟩ := Library.bind_ok_inv owes
    simp only [Result.ok.injEq, decide_eq_true_eq] at zero
    exact answer.sends (zero ▸ run)

/-- **The answer to a SYN at the row that waits for it.** -/
theorem RowTaken.answered (taken : RowTaken mem net bytes syns decoded row next) (timed : Timed (bufLaw laws) row)
    (answer : NextAnswer row sg) (made : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (unscaled : decoded.options.window_scale = none) (enters : syn_ignored sg.flags syns net = ok false) :
    next.incarnation.state = .Closed ∧ TcpEffect.StaysEmpty row next ∨
      Offered next (2 ^ 32 + sg.seq.val) (min ((bufLaw laws).view row.recv_buffer.storage).length 65535) := by
  induction taken with
  | closed gone empty => exact .inl ⟨gone, empty⟩
  | ignored seg ignore =>
    cases Library.ok_inj (made.symm.trans seg)
    cases Library.ok_inj (ignore.symm.trans enters)
  | refused seg tick slot owes =>
    cases Library.ok_inj (made.symm.trans seg)
    exact (ticked (runsLaw laws) timed tick).imp (⟨·, (ticked_leaves tick).empty⟩) fun ⟨_, kept⟩ =>
      (answer_wanted (answer.kept kept) slot owes).elim
  | taken seg tick live take =>
    cases Library.ok_inj (made.symm.trans seg)
    obtain ⟨timed, kept⟩ := (ticked (runsLaw laws) timed tick).resolve_left live
    rw [← kept.recv_buffer]
    exact (row_answer_opens (runsLaw laws) timed (answer.kept kept) unscaled take).imp_left
      (.imp_right fun empty none_ => empty ((ticked_leaves tick).empty none_))
  | predicted slot _ run =>
    obtain ⟨_, _, read, edit⟩ := laws.rows.1 _ _
    obtain ⟨_, _, _, there⟩ := slot
    cases Library.ok_inj (there.symm.trans read)
    exact (take_predicted_past_syn_sent edit run answer.state).elim
  | again tick live _ answered =>
    obtain ⟨timed, kept⟩ := (ticked (runsLaw laws) timed tick).resolve_left live
    rw [← kept.recv_buffer]
    exact (answered timed (answer.kept kept)).imp_left (.imp_right (· ∘ (ticked_leaves tick).empty))

/-- The checksum base of a row belongs to its sockets, which the timers leave. -/
private theorem tx_ticked (tx : TxChecksumAndMtuOk row)
    (leaves : TcpEffect.TimersLeave row next) : TxChecksumAndMtuOk next := by
  have ends : next.ends = row.ends := congrArg (·.1) leaves.rest
  have sum : next.tx_base_sum = row.tx_base_sum := congrArg (·.2.2.2.1) leaves.rest
  have most : next.tx_max_len = row.tx_max_len := congrArg (·.2.2.2.2) leaves.rest
  unfold TxChecksumAndMtuOk
  rw [ends, sum, most]
  exact tx

/-- **Text at RCV.NXT at its row.** -/
theorem RowTaken.text_taken (taken : RowTaken mem net bytes syns decoded row next) (timed : Timed (bufLaw laws) row)
    (takes : Takes (bufLaw laws) row) (tx : TxChecksumAndMtuOk row)
    (matched : MatchesPeerConn row net decoded.fields.source_port decoded.fields.destination_port)
    (dec : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok seg)
    (made : arrive.seg_of decoded (Slice.len bytes) = ok sg) (read : ReadBare decoded sg seg bytes)
    (text : NextText row sg) :
    next.incarnation.state = .Closed ∧ TcpEffect.StaysEmpty row next ∨ TookText row next sg.text.val := by
  have noSyn : arrive.has sg.flags arrive.SYN = ok false := by
    rw [TcpLayerHas.has_eq]; rcases text.flags with is_ | is_ <;> rw [is_, arrive.SYN_eq] <;> rfl
  induction taken with
  | closed gone empty => exact .inl ⟨gone, empty⟩
  | ignored seg ignore =>
    cases Library.ok_inj (made.symm.trans seg)
    simp [TcpEffect.syn_ignored_eq, noSyn] at ignore
  | refused seg tick slot owes =>
    cases Library.ok_inj (made.symm.trans seg)
    refine (ticked (runsLaw laws) timed tick).imp (⟨·, (ticked_leaves tick).empty⟩) fun ⟨_, kept⟩ => ?_
    have state := (takes.kept kept).state
    rcases owes with owes | owes
    · rw [TcpLayerRowWouldOweReset.synchronized_eq mem slot (by rintro e; simp [e] at state)
        (by rintro e; simp [e] at state) (by rintro e; simp [e] at state) (by rintro e; simp [e] at state)] at owes
      cases Library.ok_inj owes
    · simp [Tcp.syn_would_owe_reset, noSyn] at owes
  | taken seg tick live take =>
    cases Library.ok_inj (made.symm.trans seg)
    obtain ⟨timed, kept⟩ := (ticked (runsLaw laws) timed tick).resolve_left live
    exact (row_takes_text (runsLaw laws) (takes.kept kept) timed (text.kept kept) read.sackless take).imp
      (.imp_right fun empty none_ => empty ((ticked_leaves tick).empty none_))
      fun took => ⟨took.moved.trans (by rw [kept.recv]), took.opened⟩
  | @predicted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ slot words run left =>
    obtain ⟨_, _, there, edit⟩ := laws.rows.1 _ _
    obtain ⟨_, _, _, same⟩ := id slot
    cases Library.ok_inj (same.symm.trans there)
    have size : bytes.length = 20 + (bytes.val.drop 20).length := by
      have := text.some_
      have := read.text
      rw [List.length_drop]
      show bytes.length = 20 + (bytes.length - 20)
      omega
    obtain ⟨_, _, _, _, _, _, words', fits, sum, -⟩ := data_words (sp := decoded.fields.source_port)
      (dp := decoded.fields.destination_port) (window := decoded.fields.window) (seqWire := sg.seq) (ackWire := sg.ack)
      (text := bytes.val.drop 20) (psh := sg.flags = 24#u8) dec
      (by rw [read.source, UInt16.toNat_ofNat_of_lt' decoded.fields.source_port.hBounds])
      (by rw [read.destination, UInt16.toNat_ofNat_of_lt' decoded.fields.destination_port.hBounds])
      (by rw [read.flags]; rcases text.flags with is_ | is_ <;> rw [is_] <;> rfl)
      (by rw [read.data, TcpSegmentRfc.tb, List.map_map]
          exact List.map_congr_left fun x _ => UInt8.toNat_ofNat_of_lt' x.hBounds)
      (by rw [read.window, UInt16.toNat_ofNat_of_lt' decoded.fields.window.hBounds])
      (by rw [read.seq, UInt32.toNat_ofNat_of_lt' sg.seq.hBounds])
      (by rw [read.ack, UInt32.toNat_ofNat_of_lt' sg.ack.hBounds]) size
    obtain rfl := Library.ok_inj (words.w0_ok.symm.trans words'.w0_ok)
    obtain rfl := Library.ok_inj (words.seq_ok.symm.trans words'.seq_ok)
    obtain rfl := Library.ok_inj (words.ack_ok.symm.trans words'.ack_ok)
    obtain rfl := Library.ok_inj (words.w3_ok.symm.trans words'.w3_ok)
    obtain rfl := Library.ok_inj (words.w4_ok.symm.trans words'.w4_ok)
    obtain rfl := Library.ok_inj (words.i3_ok.symm.trans words'.i3_ok)
    obtain rfl := Library.ok_inj (words.i4_ok.symm.trans words'.i4_ok)
    have head := words.len_ok
    rw [words'.offset, five_words] at head
    rw [words'.offset, ← Library.ok_inj head, words'.window_eq] at run
    obtain ⟨a, made, data⟩ := predicted_text laws edit matched tx words' fits sum takes.shift timed.recv_ring
      (by have := text.some_; have := read.text; omega) run
    obtain rfl := SlotSome.unique left ((slot_write laws edit (congrArg Tcp.rows made)).2.2 _ slot).2
    refine .inr ⟨data.next.trans (congrArg _ (by rw [read.text, List.length_drop])), fun _ => ?_⟩
    rw [data.frame]
    rcases takes.state with is | is | is <;> exact fun closed => nomatch is.symm.trans closed
  | again tick live _ taken =>
    obtain ⟨timed, kept⟩ := (ticked (runsLaw laws) timed tick).resolve_left live
    have leaves := ticked_leaves tick
    exact (taken timed (takes.kept kept) (tx_ticked tx leaves) (matched.of_ends kept.state (congrArg (·.1) leaves.rest))
        (text.kept kept)).imp
      (.imp_right (· ∘ leaves.empty)) fun took => ⟨took.moved.trans (by rw [kept.recv]), took.opened⟩

end TcpLayerTopJoin
