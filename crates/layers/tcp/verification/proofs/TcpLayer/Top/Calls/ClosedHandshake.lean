import LayerTcpAcceptance.EndedSays
import LayerTcpAcceptance.GivenUpRow
import TcpLayer.Lemmas.HandshakeStays.Taken
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.Calls.TakesFirst
import TcpLayer.Top.Calls.UnnamedRow

/-! # The handshake of a connection that ended with something for its user

`closed_row_handshake`: a CLOSED row with an octet to read, the peer's FIN or a reset to tell had its handshake done.
Before our SYN is acknowledged the peer's octets and its FIN are not taken, also not after a CLOSE in SYN-RECEIVED
(`TcpLayerHandshakeStays.no_octet_taken`), and a connection that a reset ends is "refused" (RFC 9293 3.10.7.4, second
check). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance
open fictionet_interface_streams.tcp (TcpName TcpError)

set_option autoImplicit false

namespace TcpTop

/-- The log of a connection with an octet or the FIN of the peer, or with our SYN acknowledged. -/
private theorem done {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (bound : cfg.boundAckByAcknowledged = true) (check : cfg.rfc5961Ack = true)
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (some_ : 0 < rcvdData a p ∨ (peerFinSeq a p).isSome = true ∨ (sndState a p).synAcked = true) :
    established a p = true := by
  suffices acked : (sndState a p).synAcked = true from
    Bool.and_eq_true_iff.mpr ⟨SendStream.synAcked_peerSyn _ events acked, acked⟩
  by_contra young
  have young := Bool.eq_false_of_not_eq_true young
  rw [TcpLayerHandshakeStays.no_octet_taken bound check events young,
    TcpLayerHandshakeStays.no_fin_taken bound check events young, young] at some_
  simp at some_

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName} {row : conn.Conn Bf Rn}

theorem closed_row_handshake (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (numbered : nm.generation ≠ 0#u64)
    (closed : row.incarnation.state = .Closed) {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (waits : first.val ≠ [] ∨ ∀ e : TcpError, stream.Tcp.read_refusal mem s nm = ok (some e) →
      e = .ConnectionClosing ∨ e = .ConnectionReset) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      established c.agreed (proj (entries log)) = true := by
  have keeps : 0 < row.recv_buffer.len.val ∨ row.recv.fin = true ∨
      ∃ e, row.incarnation.ended = some e ∧ (e = .ConnectionClosing ∨ e = .ConnectionReset) := by
    rcases waits with octets | told
    · left
      rw [← (owned_runs rel read owned runs).2, List.length_append]
      exact Nat.add_pos_left (List.length_pos_of_ne_nil octets) _
    rcases Nat.eq_zero_or_pos row.recv_buffer.len.val with nothing | octets
    · refine .inr (or_iff_not_imp_left.mpr fun more => ?_)
      have ends := told _ ((read_refusal_nothing read owned.1 owned.2 (UScalar.eq_of_val_eq nothing)).trans
        (by rw [readEnd, TcpEffect.receiveEnd, ite_eq_right more, closed]; rfl))
      cases ended_ : row.incarnation.ended with
      | none => rw [ended_] at ends; rcases ends with is | is <;> cases is
      | some e => rw [ended_] at ends; cases e <;> simp_all [toldAs]
    · exact .inl octets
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
  obtain ⟨inc, last, -, held, -⟩ := ended_every_reading own rows base.opened own slot closed (owned.1 ▸ numbered)
    owned.2 (is ▸ named) held
  rw [is] at last
  obtain ⟨_, _, _, trace⟩ := (own.1 _ named).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length (own.1 _ named).2.2.2.2.2.1
  have now := length ▸ Uniq.current_last _ _ last
  refine ⟨cs, inc, inc.log, named, own, now,
    takes_first own rows (fun l => l.headD 0) (fun _ _ => rfl) _ named inc _ now,
    done rfl rfl trace.events_ok ?_⟩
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
