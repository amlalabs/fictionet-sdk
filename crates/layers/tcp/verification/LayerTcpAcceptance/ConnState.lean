import LayerTcpAcceptance.Reads
import RfcFormTcpUniqAnswers
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Calls.RowReads

/-! # The state of a row is the state of its log

`connState_of_row`: a row past LISTEN that matches its connection log is in the state `connState`
gives of that log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopCloseArriveFinStep (activeClose_of_closeRequested)
open TcpLayerTopCloseArriveRfc (activeClose_false_of_ourFinSeq_none)
open TcpLayerTopDataGeneralGoTakesText (finWait2_recv_fin)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- A CLOSE in the log is a close request of its events. -/
theorem closeRequested_of_closeCall {tr : List (Entry Msg)} (close : tr.any Entry.closeCall = true) :
    ∃ t, Event.closeRequested t ∈ proj tr := by
  obtain ⟨e, mem, close⟩ := List.any_eq_true.mp close
  cases e with
  | user t u =>
    cases u with
    | close => exact ⟨t, List.mem_filterMap.mpr ⟨_, mem, rfl⟩⟩
    | _ => simp [Entry.closeCall] at close
  | _ => simp [Entry.closeCall] at close

/-- Two readings of one connection give one state. -/
theorem connState_same {Message : Type} {a₁ a₂ : Agreed} {tr₁ tr₂ : List (Entry Message)}
    (rel : Uniq.ProtoRel (proj tr₁) (proj tr₂)) (same : Uniq.SaysSame a₁ a₂ (proj tr₁) (proj tr₂)) :
    connState a₁ tr₁ = connState a₂ tr₂ := by
  simp only [connState, closing, lastAck, finWait2, Uniq.phase_eq a₁ a₂ rel, same.timeWait, same.active,
    same.peerFin, Uniq.ourFinAcked_protoRel a₁ a₂ rel, Uniq.ourFinSeq_protoRel rel]
  rfl

/-- A connection past LISTEN is never told as listening. -/
theorem connState_ne_listen {Message : Type} (a : Agreed) (tr : List (Entry Message)) : connState a tr ≠ .Listen := by
  unfold connState
  dsimp only
  split <;> repeat' split
  all_goals nofun

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {deviceMtu : U32} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A row past LISTEN is in the state its log gives. -/
theorem connState_of_row
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (fins : TcpLayerTopRowReads.RecvFinState row)
    (established : row.state = .Established → row.recv.fin = false ∧ row.send.fin = .None ∧
      ∀ t, Event.closeRequested t ∉ inc.proto) :
    TcpTop.stateTold row.state = some (connState inc.agreed (entries inc.log)) := by
  have log : proj (entries inc.log) = inc.proto := rfl
  have stage := matched.phase_eq
  obtain ⟨tw, cl, la, acked⟩ := matched.state_sync four
  have peer : row.state ≠ .SynSent → (peerFinSeq inc.agreed inc.proto).isSome = row.recv.fin :=
    fun past => by obtain ⟨_, _, _, _, _, same, _⟩ := matched.rcv_sync four past; exact same
  have closed : (row.state = .FinWait1 ∨ row.state = .FinWait2) → row.recv.fin = false →
      activeClose inc.agreed inc.proto = true := by
    intro wait open_
    obtain ⟨t, mem⟩ := closeRequested_of_closeCall ((matched.fin_called_iff four).mp
      (matched.fin_in_closing (wait.elim .inl (.inr ∘ .inl))))
    refine activeClose_of_closeRequested _ _ mem ?_
    have none := peer (by rcases wait with h | h <;> simp [h])
    rw [open_] at none
    simpa using none
  simp only [connState, log, stage]
  cases state : row.state <;> simp only [state] at tw cl la acked <;>
    simp only [TcpTop.stateTold, rowPhase, state, tw, cl, la, acked, finWait2]
  case Closed | Listen => simp [state, HasFourTuple] at four
  case SynSent => split <;> first | rfl | (rename_i h; split at h <;> cases h)
  case Established =>
    obtain ⟨noFin, noClose, quiet⟩ := established state
    have none := peer (by simp [state])
    rw [noFin] at none
    have idle := activeClose_false_of_ourFinSeq_none inc.agreed _ ((matched.fin_sent_iff four).2 (.inl noClose))
      quiet
    simp [none, idle]
  case FinWait1 => simp [closed (.inl state) (fins.2 state)]
  case FinWait2 =>
    have none := peer (by simp [state])
    rw [finWait2_recv_fin matched state] at none
    have none : (peerFinSeq inc.agreed inc.proto).isNone = true := by simpa using none
    simp [closed (.inr state) (finWait2_recv_fin matched state), none]
  case CloseWait =>
    have some := peer (by simp [state])
    rw [fins.1 state] at some
    have idle : activeClose inc.agreed inc.proto = false := by simpa [closing, some, acked] using cl
    simp [some, idle]
  all_goals simp

/-- The state of a row past LISTEN is the state of its record's last connection log. -/
theorem connState_of_slot {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {i : Usize}
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.state) :
    TcpTop.stateTold row.state = some (connState inc.agreed (entries inc.log)) :=
  have ⟨slot, _, last, matched⟩ := active
  connState_of_row matched four (rows.reads slot last).recv_fin_state fun state =>
    ⟨rows.rows.est_recv_fin i row slot state, rows.rows.est_fin_none i row slot state,
      TcpLayerTopRecoverable.established_no_close_requested rows.rows reads active state related.toRel⟩

end TcpLayerAcceptance
