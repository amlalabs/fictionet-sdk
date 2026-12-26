import StackProofs.Top.Accept.AnsweredOver
import StackProofs.Top.Accept.AtRestConnections
import StackProofs.Top.Accept.DialInPoll
import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.DialUnsent
import StackProofs.Top.Accept.FinalOpenStream
import TcpLayer.Top.Calls.AnswerFree
import TcpLayer.Top.Calls.AnswerNow
import TcpLayer.Top.Calls.AnswerText
import TcpLayer.Top.Join.SynOnRecord

/-! # A stack at rest, and the first text of an answered dial

`stream_at_rest`: the field `stream` of `NothingLeft` with no frame refused. The answer is on the record of the dial
(`Stood.answer_held`). After the answer to its SYN alone, a dial that the program gave octets may send at once
(`TcpTop.Answers.text_free`), so in a stack at rest it is held (`connections_at_rest`), or it sent text. The first
text it sent is of the octets that the program gave (`TcpTop.Answers.first_text`, `Stood.given`), in a frame or not.

NOT PROVED: the lemmas of `FinalOpenStream` and `put_off_held`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {clock : Int} {iss : UInt32} {window : Nat}

/-- An answered connection whose text waits may send, and no rule of its own holds it. -/
private theorem may_go {cs : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)}
    (reads : HostReads (tcpHost codeOffsets s) s.tcpKey 0 tcpEndpointConfig
      (toHostLog (TcpLayerTopJoin.project r.tcpLog)) cs (s.cookieKey.map codeOffsets.cookie))
    {nm : Nat} (named : nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog)))
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (member : c ∈ cs nm) (live : ended c.proto = false)
    (answers : TcpTop.Answers c.agreed c.proto iss window) (room : 0 < window) (gave : sendStream (entries c.log) ≠ [])
    (unsent : sentNew c.agreed (entries c.log) = 0) (plain : c.agreed.tsOk = false) {now : Nat} : MayGo c c.log ∧
      ¬ (0 < queued c.agreed (entries c.log) ∧ AwaitsTick c.agreed (entries c.log) now) ∧
      ¬ EcnHeld c.agreed (entries c.log) now := by
  obtain ⟨-, -, opened, offered, -, edge⟩ := answers.reads
  obtain ⟨net, on, free, idle, ahead, waits, rule⟩ := answers.text_free reads named member room gave unsent
  refine ⟨⟨live, .inr ⟨opened, idle, net, _, _, on, free, offered, ?_⟩⟩, fun ⟨_, stamps, _⟩ => ?_, ?_⟩
  · change MaySend _ _ _ (announced c.agreed c.proto window)
    rw [announced, edge, Option.all_some, ahead, ite_eq_left rfl]
    exact .data waits (.inr rule)
  · exact Bool.false_ne_true (plain.symm.trans stamps)
  · rintro ⟨i, x, more, at_, ⟨⟨-, -, marks, -⟩, -⟩, -⟩
    obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
    have split := (List.take_append_drop i (entries c.log)).symm
    rw [List.drop_eq_getElem_cons inside, is] at split
    have parts : c.proto = proj ((entries c.log).take i) ++ .received x :: proj ((entries c.log).drop (i + 1)) :=
      (congrArg proj split).trans (SendStream.proj_append _ _)
    exact Bool.false_ne_true ((parts ▸ answers).unmarked.symm.trans marks)

/-- **What an answered dial was given** on its log is what the program gave. -/
private theorem Stood.given (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (single : (g.got.drop d.got).length = 1) {cs : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)}
    (reads : HostReads (tcpHost codeOffsets s) s.tcpKey 0 tcpEndpointConfig
      (toHostLog (TcpLayerTopJoin.project r.tcpLog)) cs (s.cookieKey.map codeOffsets.cookie))
    (named : tcpNameId d.nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog)))
    {c : Inc fictionet_interface_datagrams.IcmpMessage} {log : List (Ev fictionet_interface_datagrams.IcmpMessage)}
    (now : current (cs (tcpNameId d.nm)) (recordOf r (tcpNameId d.nm)).length = some (c, log))
    (begun : phase c.agreed c.proto ≠ .start ∨ activeOpen c.log = true) :
    sendStream (entries c.log) = tcpOcts (g.gave d.handle) := by
  obtain ⟨_, _, _, _, opened⟩ := stood.with_.records.tcpLog ▸ stood.with_.syns.opened dialled
  have heard : (recordOf r (tcpNameId d.nm)).countP (TcpTop.Heard ·.ev) ≤ 1 := by
    have := stood.with_.heard d dialled
    rw [List.length_drop] at single
    omega
  rw [recordOf, stood.with_.records.tcpLog] at heard
  obtain ⟨-, reads, now⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  rw [stood.cause.ledger.gave _ _ (stood.with_.dials.each d dialled).nm, ← stood.cause.sent, sentLogged,
    stood.with_.records.tcpLog]
  exact TcpTop.dial_given stood.with_.reached.tcp.1 opened heard reads now begun

/-- **The answer on the record of a dial.** The SYN that was answered went out in a frame, and the answer is the one segment
that the connection received. -/
private theorem Stood.answer_held (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (answered : g.answered d.handle = some window) (single : (g.got.drop d.got).length = 1)
    {cs : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)}
    (reads : HostReads (tcpHost codeOffsets s) s.tcpKey 0 tcpEndpointConfig
      (toHostLog (TcpLayerTopJoin.project r.tcpLog)) cs (s.cookieKey.map codeOffsets.cookie))
    (named : tcpNameId d.nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog)))
    {c : Inc fictionet_interface_datagrams.IcmpMessage} {log : List (Ev fictionet_interface_datagrams.IcmpMessage)}
    (now : current (cs (tcpNameId d.nm)) (recordOf r (tcpNameId d.nm)).length = some (c, log))
    (begun : phase c.agreed c.proto ≠ .start ∨ activeOpen c.log = true) (live : ended c.proto = false)
    (took : Took codeOffsets c.agreed c.proto) :
    ∃ syn ∈ g.sent.drop d.sent, ∃ iss : UInt32, CarriesSyn s.medium syn.2 d.toFlow iss.toNat ∧
      TcpTop.Answers c.agreed c.proto iss window ∧ c.agreed.tsOk = false := by
  obtain ⟨time, seq, room, irs, edge, went, held⟩ := stood.with_.answered.known d dialled _ answered single
  have on := stood.with_.dial_on dialled went single.le
  obtain ⟨frame, sent, carries, -⟩ := went
  obtain ⟨-, reads, now⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  exact ⟨_, sent, .ofNat seq, by rwa [UInt32.toNat_ofNat_of_lt' (carries.2.2.2.2 ▸ long_lt ..)],
    TcpTop.NameAnswered.answers (s := tcpAtMtu state.sockets.tcp.host m.base.mtu) stood.with_.reached.tcp.1
      ⟨on.opened, on.heard, on.syn⟩ held reads now begun live (fun _ _ => rfl)
      fun syn more is => (took syn more is).2⟩

/-- **The first text of every answered dial went out, or there is a reason.** -/
theorem stream_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ d ∈ g.dials, StreamGone codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  intro d dialled window answered room gave single
  obtain ⟨cs, c, log, named, reads, now, took, stands⟩ := stood.with_.dial_now dialled
  by_cases over : ended (proj (entries log)) = true
  · have over : Over codeOffsets s r d.nm := ⟨cs, c, _, named, reads, now, took, over⟩
    exact .inr (.inl ⟨over, answered_over stood rest dialled answered single over⟩)
  obtain ⟨ends, begun⟩ := stands.resolve_left over
  have live := Bool.eq_false_iff.mpr over
  obtain ⟨member, rfl⟩ := TcpTop.open_now reads named now
  obtain ⟨syn, went, iss, carries, answers, plain⟩ :=
    stood.answer_held dialled answered single reads named now begun live took
  have given := stood.given dialled single reads named now begun
  have some_ : sendStream (entries c.log) ≠ [] := given ▸ fun none_ => gave (List.map_eq_nil_iff.mp none_)
  by_cases unsent : sentNew c.agreed (entries c.log) = 0
  · obtain ⟨may, noTick, noHold⟩ := may_go reads named member live answers room some_ unsent plain
    refine .inr (.inr (.inr (held_unsent stood rest ends ⟨cs, c, _, named, reads, now, took, rfl⟩ (not_not.mp fun free => ?_))))
    exact connections_at_rest stood rest d.nm ⟨cs, c, _, named, reads, now, took, may, noTick, noHold, free⟩
  obtain ⟨tx, sent, seq, -, ack, rst, text, first⟩ := by
    obtain ⟨named, reads, -⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
    exact answers.first_text stood.with_.reached.tcp.1 reads named member live (option := codeOffsets.option)
      (fun _ _ => rfl) (fun syn more is => (took syn more is).2) unsent
  rw [given] at first
  have next : tx.seg.header.seq.toNat = (iss.toNat + 1) % 2 ^ 32 := by rw [seq, UInt32.toNat_add]; rfl
  refine or_iff_not_imp_left.mpr fun none_ => .inr ?_
  have lost : ∀ data ∈ g.sent.drop d.sent,
      ¬ CarriesFirst s.medium data.2 d.toFlow tx.seg.header.seq.toNat (g.gave d.handle) := fun data sent first =>
    none_ ⟨syn, went, data, sent, _, carries, next ▸ first⟩
  refine FinalOpen.lost_text stood rest dialled ⟨cs, c, _, named, reads, now, took, live, sent⟩ ⟨text, first⟩ lost ?_
  obtain ⟨x, entry, more, is⟩ := stood.dial_sent dialled named reads now sent
  cases stood.with_.sent d dialled x entry tx more is with
  | withheld why => exact why
  | framed wrote unit carries =>
    obtain ⟨frame, went, rfl⟩ := List.mem_map.mp wrote
    have entry := Uniq.mem_subLog entry
    obtain ⟨_, net, pair, encodes, source, destination⟩ := TcpLayerTopJoin.sent_between reads entry is
    obtain rfl := Option.some.inj (pair.symm.trans (stood.sent_pair dialled entry is))
    obtain ⟨_, -, _, _, _, _, -, -, answer, -⟩ := (stood.with_.dials.each d dialled).answered _ answered
    exact (lost _ went (carries.shows_first unit encodes source destination answer.1.2.1 ack rst text first)).elim

#print axioms stream_at_rest

end StackAccept
