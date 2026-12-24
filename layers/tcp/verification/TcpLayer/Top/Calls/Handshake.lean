import TcpLayer.Top.Calls.IoAnswersCore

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
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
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
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot open_
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
  have inNames : tcpNameId nm ∈ HostForm.names (toHostLog (project l)) := is ▸ active.in_names
  have last : (cs (tcpNameId nm)).getLast? = some inc := is ▸ active.latest
  have record := own.1 _ inNames
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length record.2.2.2.2.2.1
  have now := length ▸ Uniq.current_last _ _ last
  have matched := active.2.2.2
  have stage : phase inc.agreed (proj (entries inc.log)) = rowPhase row := matched.phase_eq
  refine ⟨cs, inc, inc.log, inNames, own, now, takes_first own rows (fun l => l.headD 0) (fun _ _ => rfl) _ inNames inc _ now,
    fun early => ?_, fun late => ?_⟩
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

end TcpTop

#print axioms TcpTop.open_row_handshake
