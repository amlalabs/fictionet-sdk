import TcpLayer.Lemmas.Late.Rest.Plan
import TcpLayer.Lemmas.Late.Rest.Tick
import TcpLayer.Lemmas.Timers.OfferRow.HeldTextKept
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Wake.TextWaited

/-! # `prepare` keeps the time from which text waits

Each write of `prepare` to a row keeps it (`PrepareSteps.rests`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}

private theorem PrepareSteps.rests (laws : TcpStorageLaws mem) : PrepareSteps mem (RestKept (runsLaw laws)) where
  refl := .refl
  trans := .trans
  walked marked row := by
    unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
    split
    · split
      · exact .of_frame {} fun _ _ waits => waits.of_frame fun _ => .inl rfl
      · exact .refl row
    · exact .refl row
  ticked := .of_tick
  planned := .of_plan_row
  reset row owes _ same := by
    by_cases closed : row.incarnation.state = .Closed
    · exact .of_ended (by simp [TcpEffect.Opened, closed])
    · exact .of_frame {} fun _ _ waits => waits.of_frame (.imp_left (same closed).trans)

/-- What the invariant says of a row whose text rests. -/
private theorem textCounts (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (rests : TextRests row) (from_ : TextFrom row since) :
    TextCounts (runsLaw laws) row since := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨own, reads, rows, -, due⟩ := inv.witness
  have open_ : HasFourTuple row.state ∧ row.state ≠ .SynSent ∧ row.state ≠ .SynReceived ∧ row.state ≠ .TimeWait := by
    rcases rests.opened with is | is | is | is | is | is <;> simp [conn.Conn.state, is, HasFourTuple]
  obtain ⟨four, notSyn, notReceived, live⟩ := open_
  have whole := rows.rows.slot_wf i row slot
  have wf := whole.connected four
  obtain ⟨inc, last, matched, -⟩ := wf.matched
  have stands := TcpLayerTopTimersOfferRow.established_of_open four matched rests.acked
    (congrArg UScalar.val rests.una).le notSyn notReceived live
  obtain ⟨-, una, next, -⟩ := matched.snd_sync four (rests.una ▸ rests.acked)
  exact {
    from_ with
    counted := (due.window_waits i row inc ⟨slot, fun closed => by rw [closed] at four; exact four, last, matched⟩).counted live
      ⟨stands, una.trans ((congrArg (UInt32.ofNat ·.val) rests.una).trans next.symm)⟩
    sack := whole.sack_board
    mss := wf.congestion_wf.1
    retry_end := whole.flight.bounds.retry_end_le
    not_fast := TcpLayerTopTimersOfferRow.notFast_of_idle reads last matched four wf rests.una stands
    mss_pos := ((rows.reads slot last).mss_pos four).trans_le (matched.smss_le_send_mss four)
    initial := whole.initial_none }

/-- `prepare`, whatever it answers. -/
theorem TextSince.of_prepare (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {answer : Option (fictionet_core.layer.Header Rd)}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since := by
  refine from_.of_rows rel' waited fun i old row slot slot' _ _ rests waits => ?_
  obtain ⟨_, prior, kept⟩ := ((PrepareSteps.rests laws).prepare (laws := laws)
    (.of_rows (fun _ => .refl) rfl) run).back i row slot'
  obtain rfl := SlotSome.unique slot prior
  obtain ⟨before, keeps⟩ := kept rests
  exact (keeps since (textCounts rel slot before waits)).toTextFrom

end TcpTop
