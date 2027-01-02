import TcpLayer.Top.Calls.AnswerArrives
import TcpLayer.Top.Calls.WaitsStay

/-! # The call that takes the first text after the answer to a SYN

`text_arrives`: TCP is given the first text for a connection whose row took the answer to its SYN alone. The text can be
read after the call, or the connection is over and nothing waits. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.Lookup TcpLayerTopInv TcpLayerTopJoin TcpLayerRowTimers TcpLayerDataArrives
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}
  {cs : Nat → List (Inc Msg)} {c : Inc Msg} {net : Network} {irs edge offered : Nat}

/-- The row took no FIN of the peer. -/
theorem DialledRow.finless (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (past : TcpEffect.Synchronized row.incarnation.state) (none_ : peerFinSeq c.agreed c.proto = none) :
    row.incarnation.recv.fin = false := by
  obtain ⟨four, begun⟩ := four_of_synchronized past
  obtain ⟨-, -, -, -, -, fin, -⟩ := dialled.active.2.2.2.rcv_sync four begun
  rw [none_] at fin
  exact fin.symm

/-- A row past the handshake that took no FIN of the peer still takes text. -/
private theorem receiving (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (past : TcpEffect.Synchronized row.incarnation.state) (none_ : peerFinSeq c.agreed c.proto = none)
    (waits : TcpLayerTopRowReads.RecvFinState row) :
    row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 := by
  obtain ⟨timeWait_, closing_, lastAck_, -⟩ := dialled.active.2.2.2.state_sync (four_of_synchronized past).1
  have wait := waits.1
  rw [show row.recv.fin = false from dialled.finless past none_] at wait
  obtain ⟨closed, listen, begun, half⟩ := past
  simp only [timeWait, closing, lastAck, none_] at timeWait_ closing_ lastAck_
  change row.state = _ ∨ row.state = _ ∨ row.state = _
  cases is : row.state <;> simp_all

/-- The row that took the answer alone takes text at RCV.NXT. -/
private theorem Answered.takes (answered : Answered row irs edge offered)
    (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net) {x : Rx}
    (answer : AnswerIn c.proto x) (waits : TcpLayerTopRowReads.RecvFinState row) : Takes (bufLaw laws) row := by
  obtain ⟨four, begun⟩ := four_of_synchronized answered.past
  obtain ⟨slot, -, last, matched⟩ := dialled.active
  have whole := last ▸ dialled.rows.slot_wf _ _ slot
  have wf := whole.connected four
  obtain ⟨-, octets, none_⟩ := answer.reads c.agreed
  have open_ := receiving dialled answered.past none_ waits
  refine ⟨open_, ?_, (Prod.mk.inj answered.least.1).2.symm, ?_,
    wf.edge_lt_limit.trans_le (Nat.sub_le _ _) |>.trans_le' wf.next_le_edge, wf.window_limit, wf.window_storage,
    whole.recv_wf (TcpLayerTopDataGeneralGoTakesText.TakesText.held open_), wf.iss_min, lt_of_le_of_ne wf.iss_le_una fun same => ?_, wf.una_le_next.trans wf.next_le_max, wf.max_lt_limit,
    wf.send_shift_le⟩
  · by_contra some_
    have positive : 0 < row.early.len.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
    obtain ⟨r, member⟩ := List.exists_mem_of_length_pos
      (l := TcpLayerSackInv.boardOf ((runsLaw laws).view row.early.rows) row.early.len) (by
        rw [List.length_map, List.length_take]; exact lt_min positive (positive.trans_le whole.early_runs.len_le))
    have held := (matched.recv_early_bytes four begun r member r.1 (le_refl _)
      (TcpLayerTopDataRunsMem.apart_mem_lt whole.early_runs.apart member)).2
    rw [octets] at held
    cases held
  · have := wf.irs_min
    rw [seq.CYCLE_val] at this
    exact this.trans wf.irs_le_next
  · have acks := answered.acks
    rw [← same] at acks
    grind

/-- The octets of the ring, by their places. -/
private theorem ring_is {row : conn.Conn Bf Rn} {data : List UInt8} (wf : RingWf (bufLaw laws) row.recv_buffer)
    (size : row.recv_buffer.len.val = data.length)
    (reads : ∀ k < data.length, data[k]? = some (ringByteAt (bufLaw laws) row.recv_buffer k)) :
    tcpOcts (TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer) = data := by
  have length := TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row.recv_buffer wf
  refine List.ext_getElem (by rw [tcpOcts, List.length_map, length, size]) fun k inside inside' => ?_
  have octet := TcpLayerTopDataRecv.tcpOcts_take_getD (bufLaw laws) row.recv_buffer wf (le_refl _)
    (show k < row.recv_buffer.len.val by omega)
  rw [List.take_of_length_le length.le, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] at octet
  have := reads k inside'
  rw [List.getElem?_eq_getElem inside'] at this
  exact octet.trans (Option.some_inj.mp this).symm

/-- A connection whose row took the answer alone gave its user nothing. -/
private theorem Answered.none_received (answered : Answered row irs edge offered)
    (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net) {x : Rx}
    (answer : AnswerIn c.proto x) : receivedStream (entries c.log) = [] := by
  obtain ⟨four, begun⟩ := four_of_synchronized answered.past
  obtain ⟨nothing, -⟩ := dialled.active.2.2.2.recv_buf_bytes four begun
  rw [(answer.reads _).1] at nothing
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- **No RECEIVE gave octets** of a connection whose row took the answer to its SYN alone. -/
theorem NameAnswered.none_received (answered : NameAnswered mem s nm irs edge offered)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {pair : Lookup.Pair Address} {seq window : Nat}
    (on : DialOn mem s l nm pair 1 seq window) (slot : SlotSome mem s nm.row row)
    (same : row.generation = nm.generation) : Spent row ∨ receivedOn l nm = [] := by
  refine (answered row slot same).imp_right fun was => ?_
  obtain ⟨_, _, _, _, opened⟩ := on.opened
  have one := on.ran rel
  obtain ⟨cs, c, _, dialled, -⟩ := dialledRow_of_open rel opened slot same was.past.1
  obtain ⟨_, _, answer, -⟩ := was.log dialled one
  have none_ := was.none_received dialled (dialled.ran ▸ answer)
  rwa [dialled.log] at none_

/-- What waits on a row whose connection received the first text after the answer: the text. -/
private theorem text_waits (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (past : TcpEffect.Synchronized row.incarnation.state) {p before later : List Event} {x r : Rx}
    (answer : AnswerIn p x) (split_ : c.proto = p ++ before ++ .received r :: later) (early : rxs before = [])
    (quiet : rxs later = []) (given_ : receivedStream (entries c.log) = [])
    (starts : r.seg.firstDataSeq = x.seg.header.seq + 1) (short : r.seg.data.length < 2 ^ 32)
    (finless : peerFinSeq c.agreed c.proto = none)
    (next : row.recv.next.val = row.recv.irs.val + 1 + r.seg.data.length) :
    tcpOcts (TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer) = r.seg.data := by
  obtain ⟨four, begun⟩ := four_of_synchronized past
  obtain ⟨slot, -, last, matched⟩ := dialled.active
  obtain ⟨all, positions, -, octets⟩ := matched.recv_buf_bytes four begun
  have still := answer.still early
  rw [given_, List.length_nil, Nat.zero_add] at all
  simp only [show row.recv.fin = false from dialled.finless past finless, Bool.false_eq_true, ↓reduceIte] at positions
  have size : row.recv_buffer.len.val = r.seg.data.length := by omega
  have held : ¬ LetGo row := LetGo.not_of_live (fun waits => by
    have := (matched.state_sync four).1
    rw [waits] at this
    simp [timeWait, finless] at this) past.1
  refine ring_is ((dialled.rows.slot_wf _ _ slot).recv_wf held) size fun k inside => ?_
  have took := (octets held k (size ▸ inside)).2
  rw [given_, List.length_nil, Nat.zero_add, split_] at took
  exact accepted_next (still.receives _) (still.reads _).1 (still.reads _).2.1 starts short quiet took

/-- Each row that has the name is CLOSED with nothing to read, or `octets` are what waits on it. -/
def NameTaken (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (octets : Bytes) : Prop :=
  ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation →
    Spent row ∨ tcpOcts (TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer) = octets

/-- **The first text after the answer.** -/
theorem text_arrives (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {pair : Lookup.Pair Address} {seq window : Nat} (on : DialOn mem s l nm pair 1 seq window)
    (answered : NameAnswered mem s nm irs edge offered)
    {x : SegmentIn} (brought : Brought mem deviceMtu s s' pair x)
    (flags : (parseHeader x.bytes).flags = Flags.ofNat 16 ∨ (parseHeader x.bytes).flags = Flags.ofNat 24)
    (seqIs : (parseHeader x.bytes).seq = UInt32.ofNat irs + 1)
    (acks : (parseHeader x.bytes).ack = UInt32.ofNat seq + 1)
    (some_ : 20 < x.bytes.length) (fits : irs + 1 + (x.bytes.length - 20) ≤ edge) :
    NameTaken laws s' nm (x.bytes.drop 20) := by
  intro next slot same
  obtain ⟨⟨now, b, a, src, dst, net, seg, evidence, run, reads, pairIs, over, accept, enters⟩, plain⟩ := id brought
  obtain ⟨_, _, _, _, opened⟩ := on.opened
  have one := on.ran rel
  -- The row that took the answer.
  obtain ⟨old, prior, named, onward⟩ := NameKept.of_holders (RunsKept.of_arrive laws run).holders next slot same
  rcases answered old prior named with spent | was
  · exact .inl (onward.spent spent)
  obtain ⟨tx, sent, syn, header, -⟩ := on.sent prior named was.past.1
  rw [← header] at acks
  obtain ⟨cs, c, _, dialled, paired⟩ := dialledRow_of_open rel opened prior named was.past.1
  obtain ⟨y, iss, answer, selected, una, -⟩ := was.log dialled one
  obtain ⟨four, begun⟩ := four_of_synchronized was.past
  have wf := (dialled.active.2.2.1 ▸ dialled.rows.slot_wf _ _ prior).connected four
  have matched := dialled.active.2.2.2
  have finState : TcpLayerTopRowReads.RecvFinState old := by
    obtain ⟨-, _, base, -⟩ := rel
    obtain ⟨_, -, plus, -⟩ := base.witness
    obtain ⟨_, last, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc plus.rows prior four
    exact (plus.reads prior last).recv_fin_state
  have takes := was.takes dialled (dialled.ran ▸ answer) finState
  have timed := dialled.timed four was.past.2.2.2 (TcpLayerTopDataGeneralGoTakesText.TakesText.held takes.state)
  obtain ⟨_, bytes, _, _, sg, _, there, arrival⟩ := rowArrival laws run reads over accept plain
    (by rw [accept.2.2.2.2.2.1]; rcases flags with is | is <;> rw [is] <;> rfl) enters
    (fun net sp dp => TcpLayerFlow.oneConnection_of_rowsInv dialled.rows net sp dp) prior four
    ((matched.pair_eq four).trans (paired.trans pairIs.symm)) timed (by rcases takes.state with is | is | is <;> rw [is] <;> nofun)
  obtain rfl := SlotSome.unique slot there
  have header := accept.2.2.2.2.2.1
  have long : sg.text.val = x.bytes.length - 20 := by
    rw [arrival.read.text, arrival.octets, TcpSegmentRfc.tb, List.length_map]
  have least : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
  have most := accept.2.1
  have text : NextText old sg := by
    refine ⟨?_, ?_, ?_, by omega, by omega, ?_⟩
    · rw [← header, arrival.read.flags] at flags
      exact flags.imp (fun is => UScalar.eq_of_val_eq (flags_octet (n := 16) (by decide) is))
        fun is => UScalar.eq_of_val_eq (flags_octet (n := 24) (by decide) is)
    · obtain ⟨w, wire, value⟩ := TcpLayerArrive.wire_val old.incarnation.recv.next
      rw [wire, UScalar.eq_of_val_eq (value.trans ?_)]
      have := congrArg UInt32.toNat ((arrival.read.seq.symm.trans (congrArg (·.seq) header)).trans seqIs)
      rw [UInt32.toNat_ofNat_of_lt' sg.seq.hBounds] at this
      simpa [UInt32.toNat_add, was.next] using this.symm
    · obtain ⟨w, wire, value⟩ := TcpLayerArrive.wire_val old.incarnation.send.una
      rw [wire, UScalar.eq_of_val_eq (value.trans ?_)]
      have mine := SendStream.syn_seq_iss _ dialled.events tx
        (List.mem_filterMap.mpr ⟨_, dialled.ran ▸ sent, rfl⟩) syn
      rw [dialled.ran, selected] at mine
      obtain rfl := Option.some_inj.mp mine
      have moved := (matched.snd_sync four (dialled.sent four selected)).2.1
      rw [dialled.ran, una] at moved
      have := congrArg UInt32.toNat (((arrival.read.ack.symm.trans (congrArg (·.ack) header)).trans acks).trans moved)
      rw [UInt32.toNat_ofNat_of_lt' sg.ack.hBounds, UInt32.toNat_ofNat'] at this
      exact this.symm
    · have next := was.next
      have room : edge ≤ old.incarnation.recv.edge.val := was.least.2.2.1
      omega
  obtain ⟨nothing, -⟩ := matched.recv_buf_bytes four begun
  rw [dialled.ran, (answer.reads _).1] at nothing
  rcases arrival.taken.text_taken timed takes wf.tx_checksum_mtu arrival.matched arrival.dec arrival.made arrival.read
    text with ⟨gone, keeps⟩ | ⟨moved, opened_⟩
  · exact .inl ⟨gone, fun _ => keeps (UScalar.eq_of_val_eq (by change _ = 0; omega))⟩
  have closed := opened_ (by
    have := was.next
    have := wf.edge_lt_limit
    have : edge ≤ old.recv.edge.val := was.least.2.2.1
    omega)
  -- The log after it.
  obtain ⟨past, least_⟩ := (onward.forward was.past).resolve_left closed
  obtain ⟨four', begun'⟩ := four_of_synchronized past
  have irsKept : old.incarnation.recv.irs.val = next.incarnation.recv.irs.val := congrArg Prod.fst least_.1
  have irsWas : irs = old.incarnation.recv.irs.val := congrArg Prod.fst was.least.1
  obtain ⟨es, _, ran, rel', none_, split_, heard, cs', c', _, dialled', -⟩ := dial_took rel opened brought
    slot same closed
  have joined := dialled'.ran.trans split_
  have nextIs : next.incarnation.recv.next.val = next.incarnation.recv.irs.val + 1 + (x.bytes.length - 20) := by
    rw [moved, was.next, long, ← irsKept, ← irsWas]
  obtain quiet | ⟨r, m, before, later, rfl, early, quiet, rfl, headerIs⟩ := heard
  · obtain ⟨zero, -, finless⟩ := (answer.still quiet).reads c'.agreed
    rw [← joined] at zero finless
    obtain ⟨-, positions, -⟩ := dialled'.active.2.2.2.recv_buf_bytes four' begun'
    simp only [show next.recv.fin = false from dialled'.finless past finless, Bool.false_eq_true, ↓reduceIte, zero]
      at positions
    change next.incarnation.recv.next.val = next.incarnation.recv.irs.val + 1 + 0 at positions
    omega
  rw [← List.append_assoc] at joined
  have recv := (dialled'.events _ (joined ▸ Uniq.mem_withPrefix_split _ _ _)).recv_ok
  have data := plain_data recv.1 plain
  have most : r.bytes.length ≤ maxSegmentLen net := most
  have size : r.seg.data.length = r.bytes.length - 20 := by rw [data, List.length_drop]
  have still := (answer.still early).receives c'.agreed
  have off : r.seg.header.flags.fin = false ∧ r.seg.header.flags.syn = false := by
    rw [headerIs]; rcases flags with is | is <;> rw [is] <;> exact ⟨rfl, rfl⟩
  have given_ : receivedStream (entries c'.log) = [] := by
    have before_ := was.none_received dialled (dialled.ran ▸ answer)
    rw [dialled.log] at before_
    rw [dialled'.log, project_append, toHostLog_append, TcpLayerTopRecoverable.subLog_append, List.map_append,
      TcpLayerTopJoin.entries_append, receivedStream_append', before_]
    exact none_received rel.1 rel'.1 fun _ _ _ inside => (none_ _ inside).elim
  refine .inr ((text_waits dialled' past answer joined early quiet given_ ?_ (by omega)
    (joined ▸ peerFinSeq_next still off.1 quiet) (size ▸ nextIs)).trans data)
  obtain ⟨_, is, same, -⟩ := matched.rcv_sync four begun
  rw [dialled.ran, answer.receives] at is
  cases is
  rw [Segment.firstDataSeq, off.2, headerIs, seqIs]
  refine (?_ : _ = UInt32.ofNat irs + 1).trans ?_
  · simp
  · refine .trans ?_ (same.symm)
    rw [show old.recv.next.val = irs + 1 from was.next, UInt32.ofNat_add]
    rfl

#print axioms NameAnswered.none_received

end TcpTop
