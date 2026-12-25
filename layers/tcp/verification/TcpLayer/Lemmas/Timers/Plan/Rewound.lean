import TcpLayer.Lemmas.Emit.OfferedEdgeInv
import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Timers.Plan.ResendGoes

/-! # A row that an expiry took back to SND.UNA has a segment to send

`Rewound` is what `ResendKept` says of a row whose expiry no segment answered yet. In every state the planner then has a
segment (`rewound_sends`): the SYN, text sent before, one octet into a closed window, or the FIN. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {deviceMtu : Aeneas.Std.U32} {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
  {net : Network} {cfg : LocalConfig}

/-- An open window ends past SND.UNA by the highest edge the peer offered (RFC 7323 section 2.4). -/
theorem edge_past_una (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe) (four : HasFourTuple row.state)
    (live : row.state ≠ .TimeWait) (acked : row.send.iss.val < row.send.una.val)
    (ordered : row.send.una.val ≤ row.send.max.val) (open_ : 0 < row.send.window.val) :
    row.send.una.val < row.send.edge.val := by
  obtain ⟨-, una, -, synAcked, -, window, -⟩ := matched.snd_sync four (acked.trans_le ordered)
  have sync := matched.edge_sync four live
  cases set : (sndState inc.agreed inc.proto).wnd with
  | none =>
    have unset := SendStream.synAcked_false_of_wnd_none inc.agreed inc.proto set
    rw [synAcked] at unset
    exact absurd acked (of_decide_eq_false unset)
  | some w =>
    have offered : maxOfferedEdge inc.agreed inc.proto ≠ none := fun none_ => by
      rw [(sync.unset none_).1] at set
      cases set
    have reach := (TcpLayerTopEmitOfferedEdgeInv.inv_of_events _ events).some_eff _ (sync.best_eq offered)
    rw [(window live w.1 w.2.1 w.2.2 set).2.2, una] at reach
    refine Nat.lt_of_le_of_ne (sync.una_le offered) fun same => ?_
    rw [same, TcpLayerTopEmitOfferedEdgeInv.sub_self_toNat] at reach
    omega

/-- **A row that an expiry took back to SND.UNA has a segment to send.** Fast recovery keeps SND.NXT at SND.MAX
(`fast`), and only fast recovery sends a lost segment again (`lost`). -/
theorem rewound_sends (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe) (four : HasFourTuple row.state)
    (live : row.state ≠ .TimeWait)
    (syn : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (issUna : row.send.iss.val ≤ row.send.una.val)
    (finSent : ∀ at' : U64, row.send.fin = .Sent at' →
      (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
      (at'.val < row.send.una.val → row.send_buffer.len.val = 0))
    (buffered : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (floor : TcpLayerTopRowReads.CwndFloor row) (mssPos : TcpLayerTopRowReads.MssPos row)
    (fast : row.congestion.recovery = .Fast → row.send.next = row.send.max)
    (lost : TcpLayerTopRowRecovery.LostFast row) (back : Rewound row) {out : output.Planned}
    (run : output.Conn.plan iR iM eR eM row = ok out) : Sends out := by
  have open_ : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .TimeWait :=
    ⟨fun closed => by rw [closed] at four; exact four, fun listen => by rw [listen] at four; exact four, live⟩
  by_cases start : row.send.una = row.send.iss
  · exact syn_sends (back.next.trans start) open_ run
  have past : row.send.iss.val < row.send.una.val :=
    Nat.lt_of_le_of_ne issUna fun same => start (UScalar.eq_of_val_eq same.symm)
  have out := back.out
  have slow : row.congestion.recovery ≠ .Fast := fun is => by
    have := congrArg UScalar.val (back.next.symm.trans (fast is))
    omega
  have mss := mssPos four
  refine ResendGoes.plan_sends
    { next := back.next, out, stamps := back.stamps, slow
      found := fun is => slow (lost four out is)
      mss := ⟨mss.trans_le (matched.smss_le_send_mss four), ?_⟩
      cwnd := mss.trans_le ((floor four).2.1 (.inl slow))
      edge := edge_past_una matched events four live past out.le
      probe := fun closed => back.probe start (.inl closed)
      fin := fun empty => ?_ } open_ ⟨fun is => start (syn (.inl is)), fun is => start (syn (.inr is))⟩ run
  · exact (TcpLayerTopFrame.send_mss_le_device matched.device_mss_sync four).trans
      (Nat.le_of_lt_succ (TcpEffect.deviceMss_lt_65536 row.ends.network deviceMtu))
  · have none_ : row.send_buffer.len.val = 0 := by rw [empty]; rfl
    unfold textStart at buffered finSent
    show row.send.fin = _
    cases sent : row.send.fin with
    | None | Queued => rw [sent] at buffered; simp only at buffered; omega
    | Sent at' =>
      rw [sent] at buffered
      simp only at buffered
      split at buffered
      · rename_i ahead
        have place := (finSent at' sent).1 ahead
        exact congrArg conn.Fin.Sent (UScalar.eq_of_val_eq (show at'.val = row.send.una.val by omega))
      · omega

end TcpLayerTopTimersPlan
