import TcpLayer.Lemmas.Flow.OneConnection
import TcpLayer.Lemmas.Handshake.SynSent.Est.AnswerWindow
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Top.Calls.AnswerRow
import TcpLayer.Top.Calls.ResetOver
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.RowArrival

/-! # The call that takes the answer to a SYN

`answer_arrives`: TCP is given the `<SYN,ACK>` for the SYN of an active OPEN that heard nothing so far. Each row that
has the name of the OPEN is CLOSED with nothing to read after the call, or it took this answer and offers the window of its SYN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.Lookup TcpLayerTopInv TcpLayerTopJoin TcpLayerRowTimers TcpLayerAnswerWindow
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}
  {cs : Nat → List (Inc Msg)} {c : Inc Msg} {net : Network}

/-- An octet is the one with its flags. -/
theorem flags_octet {f : U8} {n : Nat} (small_ : n < 256) (is : Flags.ofNat f.val = Flags.ofNat n) : f.val = n := by
  have small := f.hBounds
  simp only [Flags.ofNat, Flags.mk.injEq] at is
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases low : i < 8
  · interval_cases i <;> simp only [is]
  · have high : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt low)
    rw [Nat.testBit_lt_two_pow (small.trans_le high), Nat.testBit_lt_two_pow (small_.trans_le high)]

/-- The row of a dial can run its timers, unless it is in SYN-RECEIVED. -/
theorem DialledRow.timed (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (four : HasFourTuple row.incarnation.state) (half : row.incarnation.state ≠ .SynReceived) :
    Timed (bufLaw laws) row := by
  obtain ⟨slot, -, last, -⟩ := dialled.active
  have whole := dialled.rows.slot_wf _ _ slot
  have wf := whole.connected four
  exact ⟨half, whole.send_ring, whole.recv_ring, wf.congestion_wf.1, wf.config_valid, wf.estimate_bounded⟩

/-- The text of a segment without options starts behind the 20 octets of its header. -/
theorem plain_data {bytes : Bytes} {seg : Segment} (accept : Received net bytes (.accept seg))
    (plain : optionArea bytes = []) : seg.data = bytes.drop 20 := by
  obtain ⟨-, five, -⟩ := decode_plain accept plain
  obtain ⟨-, -, -, -, -, header, data, -⟩ := accept
  rw [header] at five
  change byteAt bytes 12 / 16 = 5 at five
  rw [data, payload, headerLen, five]

private theorem not_received {p : List Event} (unheard : rxs p = []) (r : Rx) : .received r ∉ p := fun inside => by
  have : r ∈ rxs p := List.mem_filterMap.mpr ⟨_, inside, rfl⟩
  rw [unheard] at this
  cases this

/-- The row of a dial that heard nothing waits in SYN-SENT, and its SYN offered what it can store. -/
theorem DialledRow.waits (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (unheard : rxs (ranIn (toHostLog (project l)) (tcpNameId nm)) = []) {tx : Tx}
    (sent : .sent tx ∈ ranIn (toHostLog (project l)) (tcpNameId nm)) (syn : tx.seg.header.flags.syn = true) :
    row.incarnation.state = .SynSent ∧ row.send.iss.val < row.send.max.val ∧
      tx.seg.header.seq = UInt32.ofNat row.send.iss.val ∧
      tx.seg.header.window.toNat = min ((bufLaw laws).view row.recv_buffer.storage).length 65535 := by
  have matched := dialled.active.2.2.2
  obtain ⟨waits, selected⟩ := synSent_of_unheard dialled.events (not_received (dialled.ran ▸ unheard))
    (dialled.ran ▸ sent) syn
  have state := matched.phase_eq.symm.trans waits
  unfold rowPhase at state
  split at state <;> try cases state
  rename_i is
  split at state <;> [rename_i began; cases state]
  have four : HasFourTuple row.state := by rw [is]; trivial
  refine ⟨is, began, ?_, ?_⟩
  · exact Option.some_inj.mp (selected.symm.trans (matched.snd_sync four began).1)
  · refine (matched.syn_sent_syns is tx.seg (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tx, ?_, rfl⟩, syn⟩)).2.2.2.2.1
    exact List.mem_filterMap.mpr ⟨_, dialled.ran ▸ sent, rfl⟩

/-- The first segment of a dial that heard nothing opened its connection: what the log says then. -/
private theorem opened_log {r : Rx} {p before later : List Event} (dialled : DialledRow laws config key cookieKey
      deviceMtu s l nm row cs c net) (past : TcpEffect.Synchronized row.incarnation.state)
    (ran : c.proto = p ++ (before ++ .received r :: later)) (unheard : rxs p = []) (early : rxs before = [])
    (quiet : rxs later = []) {tx : Tx} (sent : .sent tx ∈ p) (syn : tx.seg.header.flags.syn = true)
    (flags : r.seg.header.flags = Flags.ofNat 18) (acks : r.seg.header.ack = tx.seg.header.seq + 1)
    (plain : optionArea r.bytes = []) (short : r.bytes.length = 20) :
    AnswerIn c.proto r ∧ (sndState c.agreed c.proto).iss = some tx.seg.header.seq ∧
      (sndState c.agreed c.proto).una = tx.seg.header.seq + 1 ∧ tsState c.agreed c.proto = none := by
  have events := dialled.events
  have peer := dialled.peer past
  rw [← List.append_assoc] at ran
  rw [ran] at events peer ⊢
  have none_ : rxs (p ++ before) = [] := by rw [rxs, List.filterMap_append, ← rxs, ← rxs, unheard, early]; rfl
  have recv := (events _ (Uniq.mem_withPrefix_split _ _ _)).recv_ok
  have prior := fun pe inside => events pe (SendStream.withPrefix_append_mem inside)
  obtain ⟨waits, selected⟩ := synSent_of_unheard prior (not_received none_) (List.mem_append_left _ sent) syn
  have opens : (peerSyn (p ++ before ++ [.received r])).isSome := by
    rw [peerSyn, rxs_received, quiet] at peer
    rwa [peerSyn, rxs_received]
  obtain ⟨taken, selected, una⟩ := answer_taken prior recv waits selected opens (by rw [flags]; rfl) acks
  have stamps : r.d.tsVal = none := by
    have := recv.2.2.1
    have none_ : r.seg.tsValues = [] := by rw [Segment.tsValues, (decode_plain recv.1 plain).2.2]; rfl
    rw [none_] at this
    generalize r.d.tsVal = chosen at this
    unfold PawsTsInput at this
    split at this <;> [skip; split at this] <;> cases chosen <;> simp_all [OptionChoice]
  have bare : r.seg.segLen = 1 := by
    rw [Segment.segLen, plain_data recv.1 plain, List.drop_eq_nil_iff.mpr short.le, flags]; rfl
  obtain ⟨selected, una⟩ := una_still selected una quiet
  rw [List.append_assoc, List.singleton_append] at selected una
  refine ⟨answerIn_of_syn none_ quiet recv.2.2.2.2.2.1 taken bare, selected, una, tsState_none fun r' inside => ?_⟩
  rw [rxs_received, none_, quiet] at inside
  obtain rfl := List.mem_singleton.mp inside
  exact stamps

/-- **The answer to the SYN of a dial.** -/
theorem answer_arrives (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {b a}
    (evidence : tcpArrivalEvidence deviceMtu b) (run : (tcpTakes mem).arrive s now b = ok (a, s'))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16}
    {remote : Lookup.Socket Address} {b' : Bool} {route : Option (List Nat)}
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) b' route))⟩ ∈ toHostLog (project l))
    (unheard : rxs (ranIn (toHostLog (project l)) (tcpNameId nm)) = [])
    {src dst : Address} {x : SegmentIn}
    (reads : ∀ done, tcpReadingWithSettle.below done (.record b) = .host (.segment src dst x))
    (pairIs : arrivedFor src dst x.bytes = ⟨⟨here, port⟩, remote⟩)
    {net : Network} (over : network (arrivedFor src dst x.bytes) = some net) {seg : Segment}
    (accept : Received net x.bytes (.accept seg)) (plain : optionArea x.bytes = []) (short : x.bytes.length = 20)
    (enters : ∀ a : Arrival, a.segment.header = parseHeader x.bytes →
      a.broadcastDestination = x.facts.broadcastDestination → a.sourceValid = x.facts.sourceValid →
      discardsIngress a = false)
    {tx : Tx} (sent : .sent tx ∈ ranIn (toHostLog (project l)) (tcpNameId nm)) (syn : tx.seg.header.flags.syn = true)
    (flags : (parseHeader x.bytes).flags = Flags.ofNat 18) (acks : (parseHeader x.bytes).ack = tx.seg.header.seq + 1) :
    NameAnswered mem s' nm (2 ^ 32 + (parseHeader x.bytes).seq.toNat)
      (2 ^ 32 + (parseHeader x.bytes).seq.toNat + 1 + tx.seg.header.window.toNat) := by
  intro next slot same
  -- The row that waited.
  obtain ⟨old, prior, named, onward⟩ := NameKept.of_holders (.of_arrive laws run) next slot same
  have one : (rxs (ranIn (toHostLog (project l)) (tcpNameId nm))).length ≤ 1 := by rw [unheard]; exact Nat.zero_le _
  by_cases open_ : old.incarnation.state = .Closed
  · exact .inl (onward.spent (spent_of_nothing rel opened (.of_one one) (fun _ => nothing_of_unheard unheard) prior
      named open_))
  obtain ⟨cs, c, _, was, paired⟩ := dialledRow_of_open rel opened (.of_one one) prior named open_
  obtain ⟨state, began, iss, window⟩ := was.waits unheard sent syn
  have four : HasFourTuple old.incarnation.state := by rw [state]; trivial
  have clauses := was.rows.rows _ _ prior
  obtain ⟨-, empty, most, -, -⟩ := clauses.pre_sync_clean.2.2 state
  have una := (clauses.syn_una_iss_sync four).1 (.inl state)
  have timed := was.timed four (by rw [state]; nofun)
  have header := accept.2.2.2.2.2.1
  obtain ⟨_, _, _, _, sg, next', there, arrival⟩ := rowArrival laws run reads over accept plain enters
    (fun net sp dp => TcpLayerFlow.oneConnection_of_rowsInv was.rows net sp dp) prior four
    ((was.active.2.2.2.pair_eq four).trans (paired.trans pairIs.symm)) fun _ _ tick => by
      rcases ticked (runsLaw laws) timed tick with is | ⟨-, kept⟩
      · rw [is]; exact ⟨nofun, nofun⟩
      · rw [kept.state, state]; exact ⟨nofun, nofun⟩
  obtain rfl := SlotSome.unique slot there
  have answer : NextAnswer old sg := by
    obtain ⟨-, _, base, -⟩ := rel
    have wf := ((was.active.2.2.1 ▸ was.rows.slot_wf _ _ prior).connected four)
    refine ⟨state, empty, UScalar.eq_of_val_eq (flags_octet (n := 18) (by decide) (by
      rw [← arrival.read.flags, header, flags])), ?_, arrival.read.stampless, ?_, ?_,
      TcpLayerTopHandshakeSynSentProcess.pathRoomOk_of_plus base prior state⟩
    · refine UScalar.eq_of_val_eq (arrival.read.text.trans ?_)
      have := congrArg List.length arrival.octets
      rw [short, TcpSegmentRfc.tb, List.length_map] at this
      exact Nat.sub_eq_zero_of_le this.ge
    · have low := wf.iss_min
      have high := wf.max_lt_limit
      rw [seq.CYCLE_val] at low
      rw [seq.LIMIT_val] at high
      have sum : sg.ack.val = (old.send.iss.val + 1) % 4294967296 := by
        have := congrArg UInt32.toNat ((arrival.read.ack.symm.trans (congrArg (·.ack) header)).trans
          (acks.trans (by rw [iss])))
        rw [UInt32.toNat_ofNat_of_lt' sg.ack.hBounds] at this
        simpa [UInt32.toNat_add] using this
      obtain ⟨p, lift, value⟩ := Library.ok_of_spec (TcpLayerAcceptable.lift_seq_spec old.send.una sg.ack
        (by rw [una]; omega))
      rw [una, sum, TcpLayerAcceptable.lifted, TcpLayerAcceptable.dist] at value
      have next : p.val = old.send.iss.val + 1 := by rw [value]; split <;> omega
      refine ⟨p, lift, ?_, ?_, ?_⟩ <;>
        simp only [una, show old.incarnation.send = old.send from rfl, UScalar.lt_equiv, UScalar.le_equiv] <;> omega
    · rw [was.active.2.2.2.receive_mss_ok four]
      exact TcpLayerCookieAdvertised.deviceMss_pos _ _ base.toRel.clock_inv.device_mtu_range
  rcases arrival.taken.answered timed answer arrival.made arrival.read.unscaled arrival.enters with
    ⟨gone, keeps⟩ | ⟨past, irs, edge⟩
  · exact .inl ⟨gone, fun _ => keeps empty⟩
  have seqIs : (parseHeader x.bytes).seq.toNat = sg.seq.val := by
    rw [← header, arrival.read.seq]; exact UInt32.toNat_ofNat_of_lt' sg.seq.hBounds
  -- The log after it.
  obtain ⟨es, _, ran, rel', -, split_, heard, cs', c', _, dialled, -⟩ := dial_took rel evidence run opened one reads
    pairIs over accept plain enters (by rw [flags]; rfl) slot same past.1
  have joined := dialled.ran.trans split_
  obtain quiet | ⟨r, m, before, later, rfl, early, quiet, rfl, headerIs⟩ := heard
  · have := (received_of_unheard (a := c'.agreed) (p := c'.proto) (by
      rw [joined, rxs, List.filterMap_append, ← rxs, ← rxs, unheard, quiet]; rfl)).2
    exact nomatch this ▸ dialled.peer past
  obtain ⟨answered, selected, acked, none_⟩ := opened_log dialled past joined unheard early quiet sent syn
    (headerIs ▸ flags) (headerIs ▸ acks) plain short
  obtain ⟨four, begun⟩ := four_of_synchronized past
  have stamps : next.incarnation.agreed.stamps = .Off := by
    by_contra on
    have := (dialled.active.2.2.2.ts_sync four (by
      change next.incarnation.agreed.stamps = _
      cases is : next.incarnation.agreed.stamps <;> [exact (on is).elim; rfl])).1 begun
    rw [none_] at this
    cases this
  rw [dialled.ran] at answered selected acked
  exact .inr (.of_log dialled past (irs.trans (congrArg _ seqIs.symm)) stamps (by rw [seqIs, window]; exact edge)
    answered selected acked)

end TcpTop
