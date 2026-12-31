import TcpLayer.Top.Calls.ActiveLog
import TcpLayer.Top.Calls.RowReads
import TcpLayer.Top.Calls.SynAckedRow

/-! # The handshake of a connection, from the state of its row

LISTEN, SYN-SENT and SYN-RECEIVED come before ESTABLISHED, and every later state after it, but for one: a CLOSE in
SYN-RECEIVED goes to FIN-WAIT-1 without it (RFC 9293 3.10.4). There the user closed. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName} {row : conn.Conn Bf Rn}

/-- The states before ESTABLISHED. -/
def BeforeEstablished (state : conn.State) : Prop := state = .Listen ∨ state = .SynSent ∨ state = .SynReceived

theorem open_row_handshake (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      (BeforeEstablished row.incarnation.state → established c.agreed (proj (entries log)) = false) ∧
      (¬ BeforeEstablished row.incarnation.state →
        established c.agreed (proj (entries log)) = true ∨ userEndedLog log = true) := by
  refine active_connectionLog rel read named open_ fun _ inc _ _ active => ?_
  have matched := active.2.2.2
  have stage : phase inc.agreed (proj (entries inc.log)) = rowPhase row := matched.phase_eq
  refine ⟨fun early => ?_, fun late => ?_⟩
  · by_contra done
    rw [phase_synchronized_of_established (Bool.eq_true_of_not_eq_false done)] at stage
    unfold rowPhase at stage
    change _ = (match row.incarnation.state with
      | .Closed | .Listen => _ | .SynSent => _ | .SynReceived => _ | _ => _) at stage
    rcases early with st | st | st <;> rw [st] at stage <;> dsimp only at stage
    · cases stage
    · split at stage <;> cases stage
    · cases stage
  · have synced : phase inc.agreed (proj (entries inc.log)) = .synchronized := by
      rw [stage]
      unfold rowPhase
      change (match row.incarnation.state with
        | .Closed | .Listen => _ | .SynSent => _ | .SynReceived => _ | _ => _) = _
      unfold BeforeEstablished at late
      cases st : row.incarnation.state <;> simp_all
    have four : HasFourTuple row.state := by
      change HasFourTuple row.incarnation.state
      unfold BeforeEstablished at late
      cases st : row.incarnation.state <;> first | trivial | simp_all
    by_contra neither
    obtain ⟨waits, none_⟩ := not_or.mp neither
    have fin : (ourFinSeq (proj (entries inc.log))).isSome = true := by
      unfold phase at synced
      rw [Bool.eq_false_of_not_eq_true waits, Bool.false_or] at synced
      split at synced
      · next both => exact (Bool.and_eq_true _ _ |>.mp both).2
      · split at synced
        · cases synced
        · split at synced <;> cases synced
    refine none_ (userEnded_true_of_close ((matched.fin_called_iff four).mp fun no => ?_))
    have none_ := (matched.fin_sent_iff four).2 (.inl no)
    rw [show ourFinSeq (proj (entries inc.log)) = none from none_] at fin
    cases fin

/-- The handshake of an open connection is done when its own SYN is acknowledged, in whatever state: closed in
SYN-RECEIVED it is in FIN-WAIT-1 without it (RFC 9293 3.10.4). -/
theorem syn_acknowledged_handshake (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) {done : Bool}
    (asked : stream.Tcp.row_syn_acknowledged mem s nm.row = ok done) :
    ConnectionLog config key cookieKey deviceMtu l nm fun c log =>
      established c.agreed (proj (entries log)) = done := by
  obtain rfl := Library.ok_inj ((row_syn_acknowledged_some read).symm.trans asked)
  by_cases listens : row.incarnation.state = .Listen
  · rw [listens]
    exact (open_row_handshake rel read named open_).mono fun _ _ said => said.1 (.inl listens)
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  refine active_connectionLog rel read named open_ fun _ inc reads _ active => ?_
  have four : HasFourTuple row.state ∧ hasSyn row.incarnation.state = true := by
    change HasFourTuple row.incarnation.state ∧ _
    cases st : row.incarnation.state <;> first | exact ⟨trivial, rfl⟩ | exact absurd st listens | exact absurd st open_
  rw [four.2, Bool.true_and]
  exact established_of_active reads rows.rows active four.1

end TcpTop

#print axioms TcpTop.open_row_handshake
