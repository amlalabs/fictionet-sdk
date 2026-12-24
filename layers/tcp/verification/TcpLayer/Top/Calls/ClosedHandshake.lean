import LayerTcpAcceptance.EndedSays
import LayerTcpAcceptance.GivenUpRow
import TcpLayer.Lemmas.Close.FinNeedsClose
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.Calls.TakesFirst
import TcpLayer.Top.Calls.UnnamedRow

/-! # The handshake of a connection that ended with something for its user

`closed_row_handshake`: a CLOSED row with an octet to read, the peer's FIN or a reset to tell had its handshake done,
or its user closed. Before ESTABLISHED the peer's octets and its FIN are not taken (RFC 9293 3.10.7.4), but after a
CLOSE in SYN-RECEIVED they are, and a connection that a reset ends is "refused" (3.10.7.4, second check). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance
open fictionet_interface_streams.tcp (TcpName TcpError)

set_option autoImplicit false

namespace TcpTop

/-- The log of a connection with an octet or the FIN of the peer, or with our SYN acknowledged. -/
private theorem established_or_closeCall {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handedOff cookie)
    (some_ : 0 < rcvdData a (proj tr) ∨ (peerFinSeq a (proj tr)).isSome = true ∨
      (sndState a (proj tr)).synAcked = true) :
    established a (proj tr) = true ∨ tr.any Entry.closeCall = true := by
  suffices either : established a (proj tr) = true ∨ (ourFinSeq (proj tr)).isSome = true from
    either.imp_right (TcpLayerTopCloseFin.closeCall_of_fin trace)
  have done (acked : (sndState a (proj tr)).synAcked = true) : established a (proj tr) = true :=
    Bool.and_eq_true_iff.mpr ⟨SendStream.synAcked_peerSyn _ trace.events_ok acked, acked⟩
  rcases some_ with octets | fin | acked
  · have synced : phase a (proj tr) = .synchronized := by
      by_contra before
      rw [TcpLayerTopHandshakeSynRecv.rcvdData_zero_of_unsynchronized before] at octets
      exact lt_irrefl _ octets
    unfold phase at synced
    split at synced
    · next either => exact (Bool.or_eq_true_iff.mp either).imp_right fun both => (Bool.and_eq_true_iff.mp both).2
    · split at synced
      · cases synced
      · split at synced <;> cases synced
  · unfold peerFinSeq at fin
    cases state : receiveState a (proj tr) with
    | none => rw [state] at fin; cases fin
    | some received =>
      cases taken : received.finDone with
      | false => simp [state, taken] at fin
      | true =>
        exact (TcpLayerTopRowPeerFinSynAcked.synAcked_or_activeClose_of_finDone trace.events_ok received state
          taken).imp done And.right
  · exact .inl (done acked)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName} {row : conn.Conn Bf Rn}

theorem closed_row_handshake (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (numbered : nm.generation ≠ 0#u64)
    (closed : row.incarnation.state = .Closed) {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (waits : first.val ≠ [] ∨ ∃ e : TcpError, stream.Tcp.read_refusal mem s nm = ok (some e) ∧
      (e = .ConnectionClosing ∨ e = .ConnectionReset)) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      established c.agreed (proj (entries log)) = true ∨ userEndedLog log = true := by
  have keeps : 0 < row.recv_buffer.len.val ∨ row.recv.fin = true ∨
      ∃ e, row.incarnation.ended = some e ∧ (e = .ConnectionClosing ∨ e = .ConnectionReset) := by
    rcases waits with octets | ⟨e, refusal, why⟩
    · left
      rw [← (owned_runs rel read owned runs).2, List.length_append]
      exact Nat.add_pos_left (List.length_pos_of_ne_nil octets) _
    · rw [read_refusal_eq read] at refusal
      have refusal := Library.ok_inj refusal
      dsimp only at refusal
      rw [ite_eq_left owned] at refusal
      split at refusal
      · cases refusal
      · unfold readEnd TcpEffect.receiveEnd at refusal
        split at refusal
        · next fin => exact .inr (.inl fin)
        · rw [closed] at refusal
          obtain rfl := Option.some.inj refusal
          cases ended_ : row.incarnation.ended with
          | none => rw [ended_] at why; rcases why with is | is <;> cases is
          | some e =>
            rw [ended_] at why
            refine .inr (.inr ⟨e, rfl, ?_⟩)
            cases e <;> simp_all [toldAs]
  have before := rel
  obtain ⟨-, _, base, -⟩ := before
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [owned.1]
  have named := row_named rel read owned.1 numbered
  have held : ¬ RecordGivenUp (subLog (slotRecordId nm.row row) (toHostLog (project l))) := fun given => by
    obtain ⟨-, empty, noFin, noEnd⟩ := row_of_given_up rel slot (owned.1 ▸ numbered) owned.2 given
    rcases keeps with octets | fin | ⟨_, ended_, -⟩
    · rw [empty] at octets; exact absurd octets (by decide)
    · exact nomatch noFin.symm.trans fin
    · exact nomatch noEnd.symm.trans ended_
  obtain ⟨inc, last, -, held, -⟩ := ended_every_reading own rows base.open_first own slot closed (owned.1 ▸ numbered)
    owned.2 (is ▸ named) held
  rw [is] at last
  obtain ⟨_, _, _, trace⟩ := (own.1 _ named).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length (own.1 _ named).2.2.2.2.2.1
  have now := length ▸ Uniq.current_last _ _ last
  refine ⟨cs, inc, inc.log, named, own, now,
    takes_first own rows (fun l => l.headD 0) (fun _ _ => rfl) _ named inc _ now,
    (established_or_closeCall trace ?_).imp_right userEnded_true_of_close⟩
  rcases keeps with octets | fin | ⟨_, ended_, rfl | rfl⟩
  · exact .inl (Nat.lt_of_lt_of_eq (Nat.add_pos_right _ octets) held.octets.symm)
  · exact .inr (.inl (held.fin.trans fin))
  · have why := held.why
    rw [ended_] at why
    obtain ⟨_, is, -⟩ := why
    cases is
  · exact .inr (.inr (held.reset ended_))

#print axioms closed_row_handshake

end TcpTop
