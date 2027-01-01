import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Lemmas.Data.Recv.ReceiveRow
import TcpLayer.Lemmas.Close.Spec.Unread

/-! # What a RECEIVE answers, from the last connection log of the name

RFC 9293 3.10.3, in the invariant's reading. The octets acknowledged to the peer and not yet given
come first (`unread`), in every state. With none, the peer's FIN is "connection closing", an open
connection has nothing yet, and one that ended says how, or that nothing is left to say. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpEffect
open fictionet_interface_streams.tcp (TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {slot : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The octets received in order that RECEIVE has not given yet. -/
def unread (a : Agreed) (tr : List (Entry Msg)) : Nat :=
  rcvdData a (proj tr) - (receivedStream tr).length

/-- RECEIVE on the place `who.row`, which holds `row`. The host `t` has the rows of `s`. -/
theorem receive_answer (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {t t' : Tcp M Bf Rn Rw Ow} (same : t.rows = s.rows) {now : U64} {who : TcpName} {count : Usize}
    {answer : TcpHostAnswer} (slot : SlotSome mem s who.row row)
    (run : Tcp.host_receive mem t now who count = ok (answer, t')) :
    (¬ ownsName row who.generation → answer = .Refused .ConnectionDoesNotExist) ∧
    (ownsName row who.generation →
      (∀ e, receiveRefusal row = some e → ∃ told, tcp_error_of e = ok told ∧ answer = .Refused told) ∧
      (receiveRefusal row = none →
        ∃ n, answer = .Received n ∧ n.val = min count.val row.recv_buffer.len.val)) := by
  have holds := slot.choose_spec.2.2
  obtain ⟨given, after, ran, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, found⟩ :=
    TcpLayerTopDataUser.tcp_host_receive_spec mem laws t now who count (by
      intro other read
      rw [same, holds] at read
      obtain rfl := Option.some.inj (Library.ok_inj read)
      exact ⟨fun _ => (rows.slot_wf who.row row slot).recv_wf, TcpLayerTopDataRecv.receive_row rows slot⟩)
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (run.symm.trans ran)
  obtain ⟨stale, owned⟩ := found row (by rw [same]; exact holds)
  refine ⟨fun no => (stale no).1, fun is => ⟨fun e why => ((owned is).1 e why).1, fun none_ => ?_⟩⟩
  obtain ⟨n, -, gives, octets, -⟩ := (owned is).2 none_
  exact ⟨n, gives, octets⟩

/-- In CLOSING, LAST-ACK and TIME-WAIT the peer's FIN was taken. -/
theorem peerFin_of_state (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (state : row.state = .Closing ∨ row.state = .LastAck ∨ row.state = .TimeWait) :
    (peerFinSeq inc.agreed inc.proto).isSome = true := by
  have four : HasFourTuple row.state := by rcases state with is | is | is <;> rw [is] <;> trivial
  obtain ⟨wait, closes, last, -⟩ := active.2.2.2.state_sync four
  rcases state with is | is | is
  · rw [is] at closes
    simp only [closing, Bool.and_eq_true] at closes
    exact closes.1.2
  · rw [is] at last
    simp only [lastAck, Bool.and_eq_true] at last
    exact last.2
  · rw [is] at wait
    simp only [timeWait, Bool.and_eq_true] at wait
    exact wait.2

/-- On an open connection: the octets ready, then the peer's FIN, then nothing yet. -/
theorem receive_open
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc) :
    unread inc.agreed (entries inc.log) = row.recv_buffer.len.val ∧
    (0 < row.recv_buffer.len.val → receiveRefusal row = none) ∧
    (row.recv_buffer.len.val = 0 → receiveRefusal row =
      if (peerFinSeq inc.agreed (proj (entries inc.log))).isSome then some .ConnectionClosing
      else none) := by
  obtain ⟨octets, -, fin⟩ := TcpLayerTopCloseRowEnd.unread_of_slot reads rows active.1 active.2.1
    (List.mem_of_getLast? active.2.2.1) active.2.2.2
  refine ⟨by unfold unread; change rcvdData inc.agreed inc.proto - _ = _; omega, fun some_ => ?_,
    fun zero => ?_⟩
  · unfold receiveRefusal
    exact ite_eq_left (by scalar_tac)
  · change _ = if (peerFinSeq inc.agreed inc.proto).isSome then _ else _
    have refusal : receiveRefusal row = receiveEnd row := by
      unfold receiveRefusal
      exact ite_eq_right (by scalar_tac)
    have open_ : row.incarnation.state ≠ .Closed := active.2.1
    have ends := peerFin_of_state active
    change (row.incarnation.state = _ ∨ row.incarnation.state = _ ∨ row.incarnation.state = _) → _ at ends
    change _ = row.incarnation.recv.fin at fin
    rw [fin] at ends
    rw [refusal, fin]
    unfold receiveEnd
    cases sent : row.incarnation.recv.fin with
    | true => rfl
    | false =>
      rw [sent] at ends
      cases state : row.incarnation.state with
      | Closed => exact absurd state open_
      | Closing => exact Bool.noConfusion (ends (.inl state))
      | LastAck => exact Bool.noConfusion (ends (.inr (.inl state)))
      | TimeWait => exact Bool.noConfusion (ends (.inr (.inr state)))
      | _ => rfl

/-- On a connection that ended and is not given up: the octets left, then the peer's FIN, then how
it ended (`EndReportOk`), or that nothing is left to say (`NothingLeft`). -/
theorem receive_ended (closed : row.state = .Closed)
    (kept : ClosedRowHeld (bufLaw laws) row inc) (after : heldAfterEnd (entries inc.log) = true) :
    unread inc.agreed (entries inc.log) = row.recv_buffer.len.val ∧
    (0 < row.recv_buffer.len.val → receiveRefusal row = none) ∧
    (row.recv_buffer.len.val = 0 → ∃ e told, receiveRefusal row = some e ∧ tcp_error_of e = ok told ∧
      if (peerFinSeq inc.agreed (proj (entries inc.log))).isSome then told = .ConnectionClosing
      else (∃ why, tcpErrorMatches told why ∧ EndReportOk inc.agreed (entries inc.log) why) ∨
        (told = .ConnectionDoesNotExist ∧ NothingLeft inc.agreed (entries inc.log))) := by
  have octets := kept.octets
  refine ⟨by unfold unread; change rcvdData inc.agreed inc.proto - _ = _; omega, fun some_ => ?_,
    fun zero => ?_⟩
  · unfold receiveRefusal
    exact ite_eq_left (by scalar_tac)
  have all : allReceived inc.agreed (entries inc.log) := by
    unfold allReceived
    change _ = rcvdData inc.agreed inc.proto
    omega
  have fin := kept.fin
  have why := kept.why
  have told := kept.told
  change (peerFinSeq inc.agreed (proj (entries inc.log))).isSome = _ at fin
  have refusal : receiveRefusal row = receiveEnd row := by
    unfold receiveRefusal
    exact ite_eq_right (by scalar_tac)
  rw [fin, refusal]
  unfold receiveEnd
  cases sent : row.recv.fin with
  | true =>
    refine ⟨.ConnectionClosing, .ConnectionClosing, ?_, by rw [tcp_error_of_eq], ?_⟩
    · simp
    · simp
  | false =>
    have noFin : (peerFinSeq inc.agreed (proj (entries inc.log))).isNone = true := by
      rw [sent] at fin
      simpa using fin
    change row.incarnation.recv.fin = false at sent
    change row.incarnation.state = .Closed at closed
    cases ended : row.incarnation.ended with
    | some e =>
      rw [ended] at why told
      obtain ⟨e', is, ends⟩ := why
      have report : EndReportOk inc.agreed (entries inc.log) e' := by
        refine ⟨after, all, noFin, ends, List.all_eq_true.mpr fun x member => ?_⟩
        split
        · next t d e'' =>
          cases end_ : e''.isEnd with
          | false => rfl
          | true =>
            have same := told t d e'' member end_
            simp only [Option.bind_some, is, Option.some.injEq] at same
            simp [same]
        · rfl
      cases e <;> cases is
      all_goals
        refine ⟨_, _, by simp [closed]; rfl, by rw [tcp_error_of_eq], ?_⟩
        rw [ite_eq_right Bool.false_ne_true]
        exact .inl ⟨_, by trivial, report⟩
    | none =>
      rw [ended] at why
      refine ⟨.ConnectionDoesNotExist, .ConnectionDoesNotExist, by simp [closed],
        by rw [tcp_error_of_eq], ?_⟩
      rw [ite_eq_right Bool.false_ne_true]
      refine .inr ⟨rfl, fun _ => ⟨all, noFin, ?_⟩⟩
      have none_ := why sent
      change ∀ e, e.isEnd = true → endsWith inc.agreed (proj (entries inc.log)) e = false at none_
      rw [none_ _ rfl, none_ _ rfl, none_ _ rfl]
      rfl

end TcpLayerAnswers
