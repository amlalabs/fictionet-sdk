import TcpLayer.Effect.Tcp.PutsOff
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Plus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.RefusedKept
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.TimerRuns
import TcpLayer.Lemmas.SegmentKept
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.RowUnsent.LossesDue
import TcpLayer.Lemmas.Timers.RowUnsent.Told
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.Segment

/-! # A chosen segment that IP refused, put off

IP has no route for the segment, or may not send from its source. The row keeps the segment as one that IP was not
ready for (`Layer::deferred`), and the log then has the refusal. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (SegmentKept TcpTopInvPlus)
open TcpLayerTopRowsInvPlusPrepare (deferred_slot refused_kept timerRowDeferred_plus timerRuns_put_off)
open TcpLayerTopTimersRowEmit (ChosenRow emitIsnChosenAt)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal)
open TcpLayerTopTimersRowUnsentCond (LossDue LossesDue SegmentTold)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A refusal of a chosen row's segment keeps `TcpTopInvPlus` when the refusal puts the segment off. -/
theorem put_off_step {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h) {f : Nr}
    (waits : TcpEffect.PutsOff s' f) {row : conn.Conn Bf Rn} (slot : SlotSome mem s' at_ row) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'' es', TcpEffect.Tcp.refusedChosen mem s' now f = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
      SegmentTold mem at_ s' s'' es' ∧ LossesDue es' ∧ SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
  intro r
  have chosen := ChosenRow.of_prepare now hd at_ H.toRel prep selected H'.toRel row slot
  obtain ⟨s'', run, waited, atTime, onTime⟩ := timerRowDeferred_plus now hd at_ H prep selected H' H'
  obtain ⟨clock, _, -, slot', -, -, wait⟩ := deferred_slot laws selected slot run
  obtain ⟨cs, reads, rows, notBefore, -⟩ := H'.witness
  obtain ⟨inc, -, matched, -⟩ := ((rows.1.slot_wf at_ row slot).connected chosen.ready.live).matched
  obtain ⟨_, out, seg, -, -, -, -, -, -, text, syn, fin, down⟩ :=
    chosen_segment rows.1 chosen (TcpLayerTopTimersRowEmit.ring_of_text reads rows.1 notBefore slot chosen.span) (matched.pair_eq chosen.ready.live)
  let tx : Tx :=
    { t := s''.clock.val
      seg := seg
      bytes := tcpOcts out.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
      isnChosenAt := emitIsnChosenAt row seg }
  have due : LossesDue _ := .of_crossed (crossed := []) rfl H'.kept (by simpa only [List.append_nil] using waited.kept) (by simp)
  obtain ⟨kept, atRefusal, onRefusal⟩ := refused_kept waited (why := f) (nm := slotRecordId at_ row) (tx := tx) rfl
    down rfl (fun _ _ => by rcases waits.2 with rfl | rfl <;> simp [sizeRefusalOk, tcpRefusalOf, tcpIpRefusalOf]) fun _ reads rows =>
      have ⟨named, runs⟩ := timerRuns_put_off H' chosen run reads rows
      ⟨named, or_iff_not_imp_left.mpr fun occupies => runs (planOccupies_of_segLen text syn fin occupies)⟩
  have quiet {e} (alone : NoSyn [e] = true := by rfl) :
      NoSyn (TcpLayerTopRowsInvPlusPrepare.deferredSteps mem s' now ++ [e]) = true := by
    obtain ⟨_, reads, -⟩ := waited.witness
    rw [NoSyn, List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨noSyn_of_down reads (TcpLayerTopRowsInvPlus.nothing_down H' waited rfl), alone⟩
  have atCall : s''.clock.val = r.clock (l ++ es) now := by
    rw [clock]; exact TcpLayerTopTimersReset.effNow_eq_clock now H'.clock_inv
  rw [atCall] at atRefusal onRefusal
  exact ⟨s'', _ ++ [_], (TcpEffect.Tcp.refused_puts_off waits).trans run,
    List.append_assoc _ _ _ ▸ kept, fun e member => (List.mem_append.mp member).elim (atTime e) (atRefusal e),
    fun recoverable => List.append_assoc _ _ _ ▸ onRefusal (onTime recoverable), ⟨row, slot, .inl ⟨_, slot', wait⟩⟩,
    due.append (by simp [LossesDue, LossDue]),
    fun skips => List.append_assoc _ _ _ ▸ (skips.of_silent H' waited rfl).append waited rfl,
    fun _ => .of_noSyn quiet, fun _ _ => .of_noSyn quiet⟩

end TcpLayerTopAssemblyDischarges
