import RfcFormTcpHeldListen
import TcpLayer.Lemmas.Data.Align.RecReadsPrefixProtoAlign
import TcpLayer.Top.Calls.AnswerWindow
import TcpLayer.Top.Calls.DialOn
import TcpLayer.Top.Calls.SpentRow

/-! # The row that took the answer to its SYN, and nothing since

`Answered row irs edge window`: what the row says after the `<SYN,ACK>` alone. `Answered.log` and `Answered.of_log`: this is
what the log of its connection says (`AnswerIn`), when the record received one segment. `NameAnswered.still`: the row of
a name says so as long as the record receives nothing more. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}
  {cs : Nat → List (Inc Msg)} {c : Inc Msg} {net : Network} {irs edge window : Nat} {x : Rx}

/-- The row took a SYN at `irs` without timestamps that acknowledges its own SYN, and no octet. It offered the octets up
to `edge`, and the peer `window` octets at most. -/
structure Answered (row : conn.Conn Bf Rn) (irs edge window : Nat) : Prop where
  past : TcpEffect.Synchronized row.incarnation.state
  least : (⟨irs, conn.Stamps.Off, irs + 1, edge, True⟩ : TcpEffect.Received) ≤ TcpEffect.received row
  next : row.incarnation.recv.next.val = irs + 1
  acks : UInt32.ofNat row.incarnation.send.una.val = UInt32.ofNat row.incarnation.send.iss.val + 1
  offers : row.incarnation.send.max_window.val = window

/-- Past the handshake a row has the pair of its connection, and it is not in SYN-SENT. -/
theorem four_of_synchronized {state : conn.State} (past : TcpEffect.Synchronized state) :
    HasFourTuple state ∧ state ≠ .SynSent := by
  obtain ⟨closed, listen, sent, received⟩ := past
  cases state <;> simp_all [HasFourTuple]

/-- Past the handshake the log has the peer's SYN. -/
theorem DialledRow.peer (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (past : TcpEffect.Synchronized row.incarnation.state) : (peerSyn c.proto).isSome := by
  have synchronized : phase c.agreed c.proto = .synchronized := by
    obtain ⟨closed, listen, begun, half⟩ := past
    rw [dialled.active.2.2.2.phase_eq, rowPhase]
    split <;> first | rfl | contradiction
  by_contra none_
  simp [phase, established, none_] at synchronized
  split at synchronized <;> cases synchronized

/-- A record that received one segment did so once. -/
private theorem one_split : ∀ {p : List Event}, rxs p ≠ [] → (rxs p).length ≤ 1 →
    ∃ before x later, p = before ++ .received x :: later ∧ rxs before = [] ∧ rxs later = []
  | [], some_, _ => absurd rfl some_
  | e :: p, some_, one => by
    cases taken : e.rx? with
    | none =>
      obtain ⟨before, x, later, rfl, none_, rest⟩ := one_split (p := p)
        (by simpa [rxs, taken] using some_) (by simpa [rxs, taken] using one)
      exact ⟨e :: before, x, later, rfl, by simpa [rxs, taken] using none_, rest⟩
    | some x =>
      cases e <;> cases taken
      exact ⟨[], x, p, rfl, rfl, by simpa [rxs, Event.rx?] using one⟩

/-- The IP layer bounds a segment, so its SEG.LEN stays below half the sequence space. -/
private theorem short_of_received {bytes : Bytes} {seg : Segment} (received : Received net bytes (.accept seg)) :
    seg.segLen < 2 ^ 31 := by
  obtain ⟨-, fits, -, -, -, -, data, -⟩ := received
  have least : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
  have carried : seg.data.length ≤ bytes.length := by rw [data]; simp [payload]
  simp only [Segment.segLen]
  split <;> split <;> omega

/-- SND.UNA is past an ISS that it acknowledges. -/
private theorem past_of_acks {iss una : Nat} (least : iss ≤ una) (acks : UInt32.ofNat una = UInt32.ofNat iss + 1) : iss < una := by
  refine lt_of_le_of_ne least fun same => ?_
  rw [← same] at acks
  simp [← UInt32.toNat_inj, UInt32.toNat_add] at acks
  omega

/-- **Received nothing, by the row.** The row took a SYN and nothing behind it, so the one segment on the record is that
SYN. It brought nothing else, and it acknowledged the row's own SYN. -/
theorem Answered.log (answered : Answered row irs edge window)
    (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (one : (rxs (ranIn (toHostLog (project l)) (tcpNameId nm))).length ≤ 1) :
    ∃ x iss, AnswerIn (ranIn (toHostLog (project l)) (tcpNameId nm)) x ∧
      (sndState c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))).iss = some iss ∧
      (sndState c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))).una = iss + 1 ∧
      Answers c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm)) iss window := by
  obtain ⟨four, begun⟩ := four_of_synchronized answered.past
  obtain ⟨slot, -, last, matched⟩ := dialled.active
  have wf := (last ▸ dialled.rows.slot_wf _ _ slot).connected four
  have ahead := past_of_acks wf.iss_le_una answered.acks
  have sent := matched.snd_sync four (ahead.trans_le (wf.una_le_next.trans wf.next_le_max))
  obtain ⟨state, is, -, done, -, fin, -⟩ := matched.rcv_sync four begun
  obtain ⟨-, positions, -⟩ := matched.recv_buf_bytes four begun
  have irs_ : irs = row.recv.irs.val := congrArg Prod.fst answered.least.1
  have next : row.recv.next.val = irs + 1 := answered.next
  have finless : row.recv.fin = false := by
    by_contra fin
    simp only [Bool.not_eq_false] at fin
    simp only [fin, ↓reduceIte] at positions
    omega
  simp only [finless, Bool.false_eq_true, ↓reduceIte] at positions fin
  have nothing : rcvdData c.agreed c.proto = 0 := by omega
  have opened : established c.agreed c.proto = true := by
    simp only [established, dialled.peer answered.past, sent.2.2.2.1, ahead, decide_true, Bool.and_self]
  obtain ⟨before, x, later, split_, unheard, quiet⟩ := one_split (p := c.proto) (fun none_ =>
    nomatch is.symm.trans (received_of_unheard none_).1) (dialled.ran ▸ one)
  have recv := (dialled.events _ (split_ ▸ Uniq.mem_withPrefix_split before _ later)).recv_ok
  have una := sent.2.1.trans answered.acks
  have answer : AnswerIn c.proto x := by
    rw [split_] at opened nothing fin is ⊢
    exact answerIn_of_reads unheard quiet recv.2.2.2.2.2.1 (short_of_received recv.1) opened (by rw [is]; rfl) nothing
      (Option.not_isSome_iff_eq_none.mp (by simp [fin]))
  have answers := answer.answers (dialled.peer answered.past) sent.1 una
  rw [← dialled.ran]
  exact ⟨x, _, answer, sent.1, una, by rwa [← answers.reads.2.2.2.2.1, sent.2.2.2.2.1, answered.offers] at answers⟩

/-- The SYN of a row went, once the log has its ISS. -/
theorem DialledRow.sent (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (four : HasFourTuple row.incarnation.state) {iss : UInt32}
    (selected : (sndState c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))).iss = some iss) :
    row.incarnation.send.iss.val < row.incarnation.send.max.val := by
  obtain ⟨slot, -, last, matched⟩ := dialled.active
  have wf := (last ▸ dialled.rows.slot_wf _ _ slot).connected four
  refine lt_of_le_of_ne (wf.iss_le_una.trans (wf.una_le_next.trans wf.next_le_max)) fun same => ?_
  have := SendStream.iss_none_of_ourSyns_nil (a := c.agreed) _ (matched.unsent_syn_no_syns four same.symm).1
  rw [dialled.ran, selected] at this
  cases this

/-- **Received nothing, by the log.** The row of a record that holds the answer alone took no octet. -/
theorem Answered.of_log (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (past : TcpEffect.Synchronized row.incarnation.state)
    (opened : row.incarnation.recv.irs.val = irs) (stamps : row.incarnation.agreed.stamps = .Off)
    (room : edge ≤ row.incarnation.recv.edge.val)
    (answer : AnswerIn (ranIn (toHostLog (project l)) (tcpNameId nm)) x) {iss : UInt32}
    (selected : (sndState c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))).iss = some iss)
    (acks : (sndState c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))).una = iss + 1)
    (offers : (sndState c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))).maxWnd = window) :
    Answered row irs edge window := by
  obtain ⟨four, begun⟩ := four_of_synchronized past
  obtain ⟨slot, -, last, matched⟩ := dialled.active
  have wf := (last ▸ dialled.rows.slot_wf _ _ slot).connected four
  have sent := matched.snd_sync four (dialled.sent four selected)
  obtain ⟨-, -, -, -, -, fin, -⟩ := matched.rcv_sync four begun
  obtain ⟨-, positions, -⟩ := matched.recv_buf_bytes four begun
  obtain ⟨nothing, -, none_⟩ := answer.reads c.agreed
  rw [dialled.ran] at sent fin positions
  rw [none_] at fin
  rw [nothing] at positions
  have first : row.recv.irs.val = irs := opened
  have next : row.recv.next.val = irs + 1 := by
    simp only [← fin, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at positions
    omega
  have ours : UInt32.ofNat row.incarnation.send.una.val = UInt32.ofNat row.incarnation.send.iss.val + 1 := by
    rw [← sent.2.1, acks, Option.some_inj.mp (selected.symm.trans sent.1)]
  exact ⟨past, ⟨by simp only [TcpEffect.received, opened, stamps], next.ge, room, fun _ => past_of_acks wf.iss_le_una ours⟩,
    next, ours, sent.2.2.2.2.1.symm.trans offers⟩

/-- Each row that has the name is CLOSED with nothing to read, or it took the answer alone. -/
def NameAnswered (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (irs edge window : Nat) :
    Prop :=
  ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation →
    Spent row ∨ Answered row irs edge window

/-- **Without a further segment** a row that took the answer alone still has taken nothing more. -/
theorem NameAnswered.still {es : List TcpSettleEv} {more : List LayerEvSettle}
    (answered : NameAnswered mem s nm irs edge window) (kept : NameKept mem s s' nm)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more))
    {pair : Lookup.Pair Address} {seq room : Nat} (on : DialOn mem s l nm pair 1 seq room)
    (quiet : (subLog (tcpNameId nm) (toHostLog (project es))).countP (Heard ·.ev) = 0) :
    NameAnswered mem s' nm irs edge window := by
  intro row slot same
  obtain ⟨_, _, _, _, opened⟩ := on.opened
  have one := on.ran rel
  obtain ⟨old, prior, named, onward⟩ := kept row slot same
  rcases answered old prior named with spent | was
  · exact .inl (onward.spent spent)
  obtain ⟨_, before, _, dialled, -⟩ := dialledRow_of_open rel opened prior named was.past.1
  obtain ⟨x, iss, answer, selected, acks, answers⟩ := was.log dialled one
  have joined : ranIn (toHostLog (project (l ++ es))) (tcpNameId nm) =
      ranIn (toHostLog (project l)) (tcpNameId nm) ++ ranIn (toHostLog (project es)) (tcpNameId nm) := by
    rw [project_append, toHostLog_append, ranIn_append]
  have opened' := List.mem_append_left (toHostLog (project es)) opened
  rw [← toHostLog_append, ← project_append] at opened'
  have quiet := List.length_eq_zero_iff.mp (Nat.le_zero.mp (quiet ▸ dial_ran_heard rel' opened'))
  by_cases closed : row.incarnation.state = .Closed
  · exact .inl (spent_of_nothing rel' opened'
      (fun a => joined ▸ ((answer.still quiet).reads a).1) slot same closed)
  obtain ⟨past, least⟩ := (onward.forward was.past).resolve_left closed
  obtain ⟨_, c, _, dialled, -⟩ := dialledRow_of_open rel' opened' slot same closed
  have offers := (answers.still quiet).agreed c.agreed
  have reads := una_agreed before.agreed c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))
  simp only [Prod.mk.injEq, selected, acks] at reads
  obtain ⟨selected, acks⟩ := una_still reads.1.symm reads.2.2.1.symm quiet
  obtain ⟨first, -, room, -⟩ := was.least.trans least
  obtain ⟨irs_, stamps⟩ := Prod.mk.inj first
  exact .inr (.of_log dialled past irs_.symm stamps.symm room (joined ▸ answer.still quiet) (joined ▸ selected)
    (joined ▸ acks) (joined ▸ offers.reads.2.2.2.2.1))

end TcpTop
