import TcpLayer.Inv.TopInv.RowDefs.RowEnd
import TcpLayer.Lemmas.Data.Recv.SameReceived

/-! # Why a tick closed the connection, on the row and in its log

A tick closes a live row for a timeout, and the row records
`ConnectionTimedOut`, or because TIME-WAIT or the wait for an orphan's FIN is
over, and the row records no end. `rowEnd_of_deleted` gives `RowEnd` for every
deletion the log ends with, which `endsWith` reads the same way. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseEnd

/-- A connection that has not ended has no end to tell. -/
theorem endsWith_of_live {a : Agreed} {p : List Event} (e : CallError)
    (live : ended p = false) : endsWith a p e = false := by
  unfold ended at live
  unfold endsWith
  rw [List.any_eq_false] at live ⊢
  intro pe member told
  have quiet := live pe member
  obtain ⟨q, ev⟩ := pe
  cases ev with
  | received r =>
    simp only [Bool.and_eq_true] at told
    simp [told.1] at quiet
  | sent _ =>
    simp only [Bool.and_eq_true] at told
    exact quiet told.1
  | closed _ _ => simp at quiet
  | _ => cases told

/-- The deletion `cause` is the end `e`, whatever the log before it. An abort is a reset or a refusal too, by whether
our SYN was acknowledged. -/
def tellsEnd (cause : CloseCause) (e : CallError) : Bool :=
  match cause with
  | .timeout => e == .connectionTimedOut
  | .hardIcmp _ => e == .connectionRefused
  | .abort => e == .connectionTimedOut
  | _ => false

/-- What the deletion adds to the ends of a live log. -/
theorem endsWith_closed {a : Agreed} {p : List Event} {t : Nat} {cause : CloseCause}
    (e : CallError) (live : ended p = false) :
    endsWith a (p ++ [.closed t cause]) e =
      (match cause with
        | .timeout => e == .connectionTimedOut
        | .hardIcmp _ => e == .connectionRefused
        | .abort => e == .connectionReset || e == .connectionTimedOut ||
            (e == .connectionRefused && !(sndState a p).synAcked)
        | _ => false) := by
  have before := endsWith_of_live (a := a) e live
  unfold endsWith at before ⊢
  rw [withPrefix_snoc_inv, List.any_append, before, Bool.false_or]
  cases cause <;> simp

/-- A log that ends with a deletion does not go back to LISTEN, except where the deletion says
so. -/
theorem nextStart_closed {inc : Inc Msg} {p : List Event} {t : Nat} {cause : CloseCause}
    (proto : inc.proto = p ++ [.closed t cause]) (notListen : cause ≠ .toListenTimeout)
    (notPassive : cause ≠ .hardIcmp true) : nextStart inc.toConn ≠ .listen := by
  have last : inc.toConn.proto.getLast? = some (.closed t cause) := by
    show inc.proto.getLast? = _
    rw [proto]
    simp
  unfold nextStart
  rw [last]
  cases cause with
  | toListenTimeout => exact (notListen rfl).elim
  | hardIcmp passive =>
    cases passive with
    | false => nofun
    | true => exact (notPassive rfl).elim
  | _ => nofun

section

variable {Bf Rn : Type} {deviceMtu : U32}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat}
  {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc' : Inc Msg}
  {es : List (Entry Msg)} {t : Nat} {cause : CloseCause}

/-- What a live row holds unread, and the peer's FIN, as its log has them
(`held_of_match`; nothing before the peer's SYN, `unread_none`). -/
abbrev Unread (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  rcvdData inc.agreed inc.proto =
      (receivedStream (entries inc.log)).length + row.recv_buffer.len.val ∧
    (¬ LetGo row → ∀ k, k < row.recv_buffer.len.val →
      let at_ := (receivedStream (entries inc.log)).length + k
      let b := ringByteAt lwB row.recv_buffer k
      (peerOctets inc.agreed inc.proto)[at_]? = some (some b) ∧
        (at_, b) ∈ acceptedBytes inc.agreed inc.proto) ∧
    (peerFinSeq inc.agreed inc.proto).isSome = row.recv.fin

theorem ended_closed (p : List Event) (t : Nat) (cause : CloseCause) :
    ended (p ++ [.closed t cause]) = true := by
  unfold ended; rw [withPrefix_snoc_inv]; simp

/-- The deletion `cause` closed the row, after the events `p`, and the row records the end it
is: a timeout, a refusal by ICMP, or none. -/
theorem rowEnd_of_deleted (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (open_ : row.state ≠ .Closed)
    (held : Unread lwB row inc) (buffer : row'.recv_buffer = row.recv_buffer)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (orphaned : row'.orphaned = row.orphaned)
    (same : SameReceived inc inc') (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es)
    {p : List Event} (live : ended p = false) (proto : inc'.proto = p ++ [.closed t cause])
    (last : LastEvent es)
    (quiet : es.any Entry.discards = false)
    (untold : ∀ t d e, Entry.refused t (.receive d) e ∈ entries inc'.log → e.isEnd = false)
    (notListen : cause ≠ .toListenTimeout) (notPassive : cause ≠ .hardIcmp true)
    (why : match row'.incarnation.ended with
      | some e => ∃ e', endError e = some e' ∧ (tellsEnd cause e' = true ∨
          (cause = .abort ∧ e' = if (sndState inc.agreed p).synAcked then .connectionReset else .connectionRefused))
      | none => cause ≠ .timeout ∧ cause ≠ .abort ∧ ∀ b, cause ≠ .hardIcmp b)
    (numbered : row'.generation ≠ 0#u64) (start : inc'.start = inc.start := by rfl) :
    RowEnd lwB row' (init ++ [inc']) := by
  refine .of_closing (begun_of_match hm open_) (released_of_match hm) held same buffer fin orphaned
    (by rw [proto]; exact ended_closed _ _ _) log live proto last quiet untold ?_ ?_
    (nextStart_closed proto notListen notPassive) numbered start
  · cases reason : row'.incarnation.ended with
    | some e =>
      rw [reason] at why
      obtain ⟨e', is, told⟩ := why
      refine ⟨e', is, ?_⟩
      rw [agreed, proto, endsWith_closed _ live]
      rcases told with told | ⟨rfl, rfl⟩
      · unfold tellsEnd at told
        cases cause <;> first | exact told | (dsimp only at told ⊢; rw [told, Bool.or_true]; rfl)
      · cases (sndState inc.agreed p).synAcked <;> rfl
    | none =>
      rw [reason] at why
      intro _ e _
      rw [agreed, proto, endsWith_closed _ live]
      cases cause <;> first | rfl | exact (why.1 rfl).elim | exact (why.2.1 rfl).elim |
        exact (why.2.2 _ rfl).elim
  · intro reset
    rw [reset] at why
    obtain ⟨e', is, told⟩ := why
    cases is
    rcases told with told | ⟨-, is⟩
    · cases cause <;> cases told
    · rw [agreed, proto]
      refine SendStream.sndState_synAcked_append _ _ _ ?_
      by_contra unacked
      rw [ite_eq_right unacked] at is
      cases is

end

#print axioms rowEnd_of_deleted

end TcpLayerTopTimersTickCloseEnd
