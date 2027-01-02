import TcpLayer.Lemmas.Queue.RowSent
import TcpLayer.Lemmas.SegmentKept
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal
import TcpLayer.Top.Join.NamesSteps
import TcpLayer.Top.Join.ResetsLead
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.StrictForm
import TcpLayer.Top.Join.WaitersHeld

/-! # A segment that went or was refused keeps `WaitersHeld`

Its row may lose its mark. Then the log has the segment as sent, which ends the wait there too
(`timer_row_emit_told`, `timer_row_unsent_told`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopTimersRowUnsentCond

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem WaitersHeld.of_done {before after : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)}
    (held : WaitersHeld mem before log) (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (rows : RowsRel mem (SegmentDone before.prepared) before after)
    (told : ∀ at_, before.prepared = .Row at_ → SegmentTold mem at_ before after es) :
    WaitersHeld mem after (log ++ es) :=
  held.of_rel quiet rows fun i _ _ prior slot how _ => by
    rcases how with ⟨same, sameMark⟩ | ⟨here, same, -⟩
    · exact ⟨same.toHeldAs, .kept sameMark⟩
    · refine ⟨same, ?_⟩
      obtain ⟨was, first, outcome⟩ := told i here
      obtain rfl := SlotSome.unique first prior
      rcases outcome with ⟨next, there, mark⟩ | sent
      · obtain rfl := SlotSome.unique there slot
        exact .kept mark
      · exact .sent (by rwa [same.id_eq i])

variable {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {settled : Nat → Nat → Prop}

/-- The step of a refused segment over the strict form: `next` after it, `es` its events. -/
def RefusedStep (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (settled : Nat → Nat → Prop) (prepared : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (why : fictionet_interface_datagrams.SendRefusal) (next : Tcp M Bf Rn Rw Ow) (es : List (CallsEv Msg)) :
    Prop :=
  let form := tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled
  (tcpTakes mem).LayerInst.unsent prepared now why = ok next ∧
    WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) next (log ++ es)
      (h ++ [.down (.request hd.requested), .unsent why]) ∧
    form.At (form.clock log now) es ∧ OnTime form log es (form.clock log now) (form.clock log now)

/-- The names stay the host's when a segment went or was refused. -/
private theorem WithNames.of_done (lasting : Lasting settled) {prepared next : Tcp M Bf Rn Rw Ow}
    {log es : List (CallsEv Msg)} {h crossed : List LayerEv} {now : U64} {chosen : Prepared}
    (kept : WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) prepared log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed))
    (quiet : ∀ a ∈ tookAbove tcpReading h crossed, a = .call 0 .abort)
    (rows : RowsRel mem (SegmentDone chosen) prepared next)
    (atTime : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      r.At (r.clock log now) es) :
    WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) next (log ++ es) (h ++ crossed) :=
  ⟨after, kept.2.1.of_quiet lasting kept.1.kept after.kept after.only_logged quiet
    (rows.mono fun _ _ _ => SegmentDone.held) (kept.2.1.opened.of_quiet kept.1.kept after.toRel quiet atTime),
    kept.2.2.of_rows kept.1.pairsOnce (rows.mono fun _ _ _ => (·.pair))⟩

/-- The step of a refused segment, with what the log says of the wait of its row. None is lost for want of a route. -/
theorem refused_told (lasting : Lasting settled) {s prepared : Tcp M Bf Rn Rw Ow}
    {log es : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (read : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, prepared))
    (kept : WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) prepared (log ++ es) h) :
    ∃ next es', RefusedStep mem laws config key cookieKey deviceMtu settled prepared (log ++ es) h
        now hd why next es' ∧
      (∀ at_, prepared.prepared = .Row at_ → SegmentTold mem at_ prepared next es') ∧ LossesDue es' ∧
      SegmentKept mem prepared config key cookieKey deviceMtu (log ++ es) es' ∧ OwedAfter laws prepared next (log ++ es) es' := by
  obtain ⟨next, es', ⟨run, after, atTime, onTime⟩, told⟩ :
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∃ next es', ((tcpTakes mem).LayerInst.unsent prepared now why = ok next ∧
          TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es ++ es')
            (h ++ [.down (.request hd.requested), .unsent why]) ∧
          r.At (r.clock (log ++ es) now) es' ∧
          OnTime r (log ++ es) es' (r.clock (log ++ es) now) (r.clock (log ++ es) now)) ∧
        (∀ at_, prepared.prepared = .Row at_ → SegmentTold mem at_ prepared next es') ∧ LossesDue es' ∧
      SegmentKept mem prepared config key cookieKey deviceMtu (log ++ es) es' ∧ OwedAfter laws prepared next (log ++ es) es' := by
    obtain ⟨_, chosen | ⟨at_, _, chosen, -⟩⟩ :=
      TcpLayerTopTimersBurstHost.prepare_some_spec now hd before.toRel read
    · obtain ⟨-, -, unsent, -⟩ :=
        TcpLayerTopRowsInvPlusPrepare.resetAfterPrepare_plus now hd before read chosen kept.1
      obtain ⟨next, es', run, after, atTime, onTime, due, skips⟩ := unsent why
      exact ⟨next, es', ⟨run, after, atTime, onTime⟩, fun _ row => (nomatch chosen.symm.trans row), due, skips⟩
    · obtain ⟨next, es', run, after, atTime, onTime, told, due, skips⟩ :=
        TcpLayerTopAssemblyDischarges.timer_row_unsent_told now hd at_ before read chosen kept.1 why
      exact ⟨next, es', ⟨run, after, atTime, onTime⟩,
        fun _ row => by cases chosen.symm.trans row; exact told, due, skips, .stays (TcpLayerQueue.stays_of_unsent chosen run)⟩
  have names := kept.of_done lasting after (by simp [tookAbove]) (.of_unsent before.toRel read kept.1.toRel run) atTime
  refine ⟨next, es', ⟨run, names, ?_, ?_⟩, told⟩ <;> simp only [strict_clock]
  · exact atTime
  · exact onTime_strict names.2.1.refused onTime

/-- The step of a segment that goes, with what the log says of the wait of its row. -/
theorem emitted_told (lasting : Lasting settled) {s prepared : Tcp M Bf Rn Rw Ow}
    {log es : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (read : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, prepared))
    (kept : WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) prepared (log ++ es) h)
    (out : Slice U8) (len : out.length = hd.len.val) :
    let form := tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled
    ∃ next out' es', (tcpTakes mem).LayerInst.emit prepared now out = ok (next, out') ∧ out'.length = hd.len.val ∧
      WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) next (log ++ es ++ es')
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      form.At (form.clock (log ++ es) now) es' ∧
      OnTime form (log ++ es) es' (form.clock (log ++ es) now) (form.clock (log ++ es) now) ∧
      (∀ at_, prepared.prepared = .Row at_ → SegmentTold mem at_ prepared next es') ∧
      SegmentKept mem prepared config key cookieKey deviceMtu (log ++ es) es' ∧ OwedAfter laws prepared next (log ++ es) es' := by
  obtain ⟨next, out', es', run, sameLen, after, atTime, onTime, told⟩ :
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∃ next out' es', (tcpTakes mem).LayerInst.emit prepared now out = ok (next, out') ∧
        out'.length = hd.len.val ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es ++ es')
          (h ++ [.down (.unit hd.requested out'.val)]) ∧
        r.At (r.clock (log ++ es) now) es' ∧
        OnTime r (log ++ es) es' (r.clock (log ++ es) now) (r.clock (log ++ es) now) ∧
        (∀ at_, prepared.prepared = .Row at_ → SegmentTold mem at_ prepared next es') ∧
        SegmentKept mem prepared config key cookieKey deviceMtu (log ++ es) es' ∧ OwedAfter laws prepared next (log ++ es) es' := by
    obtain ⟨_, chosen | ⟨at_, _, chosen, -⟩⟩ :=
      TcpLayerTopTimersBurstHost.prepare_some_spec now hd before.toRel read
    · obtain ⟨-, emit, -, -⟩ :=
        TcpLayerTopRowsInvPlusPrepare.resetAfterPrepare_plus now hd before read chosen kept.1
      obtain ⟨next, out', es', run, sameLen, after, atTime, onTime, skips⟩ := emit out len
      exact ⟨next, out', es', run, sameLen, after, atTime, onTime, fun _ row => (nomatch chosen.symm.trans row), skips⟩
    · obtain ⟨next, out', es', run, sameLen, after, atTime, onTime, told, skips⟩ :=
        TcpLayerTopRowsInvPlusPrepare.timer_row_emit_told TcpLayerTopAssemblyDischarges.rowEmitPlusResidual_of_minimal
          now hd at_ before read chosen kept.1 out len
      exact ⟨next, out', es', run, sameLen, after, atTime, onTime, fun _ row => by cases chosen.symm.trans row; exact told, skips,
        .stays (TcpLayerQueue.stays_of_emit chosen run)⟩
  have names := kept.of_done lasting after (by simp [tookAbove]) (.of_emit before.toRel read len run) atTime
  refine ⟨next, out', es', run, sameLen, names, ?_, ?_, told⟩ <;> simp only [strict_clock]
  · exact atTime
  · exact onTime_strict names.2.1.refused onTime

end TcpLayerTopJoin
