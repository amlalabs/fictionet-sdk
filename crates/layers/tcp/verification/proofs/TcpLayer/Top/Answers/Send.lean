import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec

/-! # What a SEND answers, from the last connection log of the name

RFC 9293 3.10.2, in the invariant's reading. Before our FIN is queued, the octets written and not yet
acknowledged are those in the send buffer. SEND is taken when they and the new ones fit, and refused
for want of resources when they do not, or when the connection's positions are used up. -/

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

/-- The octets the row's send buffer can hold. -/
noncomputable def sendSize (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) : Nat :=
  ((bufLaw laws).view row.send_buffer.storage).length

/-- SEND on the place `who.row`, which holds `row`. The host `t` has the rows of `s`. -/
theorem send_answer (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {t t' : Tcp M Bf Rn Rw Ow} (same : t.rows = s.rows) {now : U64} {who : TcpName} {count : Usize}
    {urgent : Bool} {answer : TcpHostAnswer} (slot : SlotSome mem s who.row row)
    (run : Tcp.host_send mem t now who count urgent = ok (answer, t')) :
    (¬ ownsName row who.generation → answer = .Refused .ConnectionDoesNotExist) ∧
    (ownsName row who.generation →
      (∀ e, sendRefusal row = some e → ∃ told, tcp_error_of e = ok told ∧ answer = .Refused told) ∧
      (sendRefusal row = none →
        (answer = .Taken ∧ row.send_buffer.len.val + count.val ≤ sendSize laws row) ∨
        (answer = .Refused .InsufficientResources ∧
          (sendSize laws row < row.send_buffer.len.val + count.val ∨
            seq.LIMIT.val ≤ row.send.una.val + sendSize laws row + 4 + seq.CYCLE.val)))) := by
  have holds := slot.choose_spec.2.2
  have ring := (rows.slot_wf who.row row slot).send_ring
  obtain ⟨given, after, ran, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, found⟩ :=
    TcpLayerTopDataUser.tcp_host_send_spec mem laws t now who count urgent (by
      intro other read
      rw [same, holds] at read
      obtain rfl := Option.some.inj (Library.ok_inj read)
      exact ring)
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (run.symm.trans ran)
  obtain ⟨stale, owned⟩ := found row (by rw [same]; exact holds)
  refine ⟨fun no => (stale no).1, fun is => ?_⟩
  obtain ⟨res, row', sent, -, taken, refused⟩ := owned is
  obtain ⟨res', next, sent', -, -, -, -, fails, fits⟩ := TcpLayerTopDataUser.user_send_written_spec
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := if now > row.now then now else row.now } count urgent ring
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (sent.symm.trans sent')
  have held : row.send_buffer.len.val ≤ sendSize laws row := ring.2.1
  simp only [send_refusal_eq, ok.injEq] at fails fits
  change (∀ e, res = .Err e → _ ∧ (sendRefusal row = some e ∨ sendRefusal row = none ∧ _ ∧
    (_ ≤ row.send.una.val + sendSize laws row + 4 + seq.CYCLE.val ∨
      sendSize laws row - row.send_buffer.len.val < count.val))) at fails
  change (res = .Ok () → sendRefusal row = none ∧
    count.val ≤ sendSize laws row - row.send_buffer.len.val ∧ _) at fits
  cases res with
  | Ok _ =>
    obtain ⟨none_, room, -⟩ := fits rfl
    refine ⟨fun e some_ => ?_, fun _ => .inl ⟨taken rfl, by omega⟩⟩
    rw [none_] at some_
    cases some_
  | Err e =>
    obtain ⟨told, said, is⟩ := refused e rfl
    obtain ⟨-, refusal | ⟨none_, rfl, cause⟩⟩ := fails e rfl
    · refine ⟨fun e' some_ => ?_, fun none_ => ?_⟩
      · obtain rfl := Option.some.inj (refusal.symm.trans some_)
        exact ⟨told, said, is⟩
      · rw [refusal] at none_
        cases none_
    · refine ⟨fun e' some_ => ?_, fun _ => .inr ⟨?_, ?_⟩⟩
      · rw [none_] at some_
        cases some_
      · rw [tcp_error_of_eq] at said
        obtain rfl := Library.ok_inj said
        exact is
      · rcases cause with past | full
        · exact .inr past
        · exact .inl (by omega)

/-- SEND in LISTEN is "remote socket unspecified". -/
theorem send_listen (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (listens : row.state = .Listen) :
    sendRefusal row = some .RemoteSocketUnspecified := by
  have none_ := ((rows.pre_sync_clean slot row present).2.1 listens).1
  change row.incarnation.send.fin = _ at none_
  change row.incarnation.state = _ at listens
  unfold sendRefusal
  rw [none_, listens]

/-- SEND on a connection past LISTEN: refused as closing exactly once our FIN is queued or sent.
Before that, the octets written and not acknowledged are those in the send buffer, and the first of
them is `ackedStreamOffset` octets past the ISS and the SYN. -/
theorem send_connected
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc)
    (four : HasFourTuple row.state) :
    (row.send.fin ≠ .None → sendRefusal row = some .ConnectionClosing) ∧
    (row.send.fin = .None → sendRefusal row = none ∧
      written (entries inc.log) - ackedStreamOffset inc.agreed (proj (entries inc.log)) =
        row.send_buffer.len.val ∧
      ackedStreamOffset inc.agreed (proj (entries inc.log)) + row.send.iss.val + 1 =
        textStart row) := by
  have matched := active.2.2.2
  refine ⟨fun some_ => ?_, fun none_ => ?_⟩
  · change row.incarnation.send.fin ≠ _ at some_
    unfold sendRefusal
    cases fin : row.incarnation.send.fin with
    | None => exact absurd fin some_
    | _ => rfl
  have refusal : sendRefusal row = none := by
    have closing := matched.fin_in_closing
    have noFin : ¬ row.send.fin ≠ .None := fun h => h none_
    unfold sendRefusal
    change row.incarnation.send.fin = _ at none_
    rw [none_]
    change HasFourTuple row.incarnation.state at four
    change (row.incarnation.state = _ ∨ row.incarnation.state = _ ∨ row.incarnation.state = _ ∨
      row.incarnation.state = _ ∨ row.incarnation.state = _) → _ at closing
    cases state : row.incarnation.state with
    | Closed | Listen => rw [state] at four; exact four.elim
    | SynSent | SynReceived | Established | CloseWait => rfl
    | FinWait1 => exact absurd (closing (.inl state)) noFin
    | FinWait2 => exact absurd (closing (.inr (.inl state))) noFin
    | Closing => exact absurd (closing (.inr (.inr (.inl state)))) noFin
    | LastAck => exact absurd (closing (.inr (.inr (.inr (.inl state))))) noFin
    | TimeWait => exact absurd (closing (.inr (.inr (.inr (.inr state))))) noFin
  obtain ⟨net, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? active.2.2.1)
  have wf := (rows.slot_wf slot row active.1).connected four
  have bytes := (matched.send_buf_bytes four).1
  have inBuffer := rows.send_max_le_buf slot row active.1 four
  rw [none_] at bytes inBuffer
  dsimp only at bytes inBuffer
  have acked := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
    trace matched.butKarn four (.inl none_) wf.iss_le_una
    (Nat.le_trans wf.una_le_next wf.next_le_max) (span_of_room wf.send_room) inBuffer
  change written (entries inc.log) = _ at bytes
  change ackedStreamOffset inc.agreed (proj (entries inc.log)) = _ at acked
  have above : row.send.iss.val + 1 ≤ textStart row := Nat.le_max_right _ _
  refine ⟨refusal, ?_, ?_⟩
  · rw [bytes, acked]
    omega
  · omega

/-- With an ISS below two sequence cycles, a SEND the row refuses for its positions finds the
stream's last position within reach of the send buffer. -/
theorem positions_used {acked : Nat} (start : acked + row.send.iss.val + 1 = textStart row)
    (iss : row.send.iss.val < 2 * seq.CYCLE.val)
    (past : seq.LIMIT.val ≤ row.send.una.val + sendSize laws row + 4 + seq.CYCLE.val) :
    2 ^ 62 - 3 * 2 ^ 32 - 4 ≤ acked + sendSize laws row := by
  have below : row.send.una.val ≤ textStart row := Nat.le_max_left _ _
  rw [seq.CYCLE_val] at iss past
  rw [seq.LIMIT_val] at past
  omega

end TcpLayerAnswers
