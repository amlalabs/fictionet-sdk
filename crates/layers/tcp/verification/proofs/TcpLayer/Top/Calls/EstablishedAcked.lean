import LayerTcpAcceptance.NamedReadings
import TcpLayer.Top.Calls.RowReads
import TcpLayer.Top.Calls.SynAckedRow
import TcpLayer.Top.Join.RowsKept

/-! # A place in ESTABLISHED has its SYN acknowledged

"If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED state" (RFC 9293 3.10.7.4): a connection is in
ESTABLISHED only after the other end acknowledged its SYN. Stated on the two reads by place, for every host the
relation holds of. A later state does not say as much: a CLOSE in SYN-RECEIVED enters FIN-WAIT-1 with the SYN
not acknowledged (3.10.4). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem TcpRel.established_acknowledged (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {slot : Usize} (state : stream.Tcp.row_state mem s slot = ok (some .Established)) :
    stream.Tcp.row_syn_acknowledged mem s slot = ok true := by
  obtain ⟨found, _, read, -⟩ := laws.rows.1 s.rows slot
  cases found with
  | none => cases Library.ok_inj ((row_reads_none read).1.symm.trans state)
  | some row =>
    have est : row.state = .Established := by
      have told := Library.ok_inj ((row_state_some read).symm.trans state)
      change row.incarnation.state = _
      cases st : row.incarnation.state <;> rw [st] at told <;> cases told
    have four : HasFourTuple row.state := by rw [est]; trivial
    obtain ⟨-, _, base, -⟩ := rel
    obtain ⟨cs, own, rows, -⟩ := base.witness
    have present := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
    obtain ⟨inc, active, -⟩ := active_of_open rows.rows present (by rw [est]; nofun)
    have matched := active.2.2.2
    have noFin := (matched.fin_sent_iff four).2 (.inl (rows.rows.est_fin_none slot row present est))
    have synced : phase inc.agreed inc.proto = .synchronized := by
      refine matched.phase_eq.trans ?_
      unfold rowPhase
      rw [est]
    have done : established inc.agreed inc.proto = true := by
      rw [← phase_synchronized_beq_of_no_fin noFin, synced]
      rfl
    have past := of_decide_eq_true ((established_of_active own rows.rows active four).symm.trans done)
    rw [row_syn_acknowledged_some read, show row.incarnation.state = .Established from est,
      decide_eq_true past]
    rfl

end TcpTop

#print axioms TcpTop.TcpRel.established_acknowledged
