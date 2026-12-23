import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal
import TcpLayer.Top.Join.NamesSteps
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.StrictForm
import TcpLayer.Top.Join.WaitersHeld

/-! # A refusal of a segment keeps `WaitersHeld`

The refused row may lose its mark. Then the log has the refusal, which ends the wait there
too (`timer_row_unsent_told`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopTimersRowUnsentCond

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem WaitersHeld.of_refused {before after : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)}
    (held : WaitersHeld mem before log) (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (rows : RowsRel mem (RefusedRow before.prepared) before after)
    (told : ∀ at_, before.prepared = .Row at_ → RefusalTold mem at_ before after es) :
    WaitersHeld mem after (log ++ es) :=
  held.of_rel quiet rows fun i old row prior slot how live => by
    rcases how with same | ⟨here, same, _⟩
    · exact ⟨same.toHeldAs, (same.told i live).2.2⟩
    · refine ⟨same, ?_⟩
      obtain ⟨was, first, outcome⟩ := told i here
      obtain rfl := SlotSome.unique first prior
      rcases outcome with ⟨next, there, mark⟩ | sent
      · obtain rfl := SlotSome.unique there slot
        exact .inl mark
      · exact .inr (.inr (by rwa [same.id_eq i]))

variable {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {settled : Nat → Nat → Prop}

/-- The step of a refused segment over the strict form: `next` after it, `es` its events. -/
def RefusedStep (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (settled : Nat → Nat → Prop) (prepared : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (why : fictionet_interface_datagrams.SendRefusal) (next : Tcp M Bf Rn Rw Ow) (es : List (CallsEv Msg)) :
    Prop :=
  let form := tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled
  (tcpTakes mem).LayerInst.unsent prepared now why = ok next ∧
    WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) next (log ++ es)
      (h ++ [.down (.request hd.requested), .unsent why]) ∧
    form.At (form.clock log now) es ∧ OnTime form log es (form.clock log now) (form.clock log now)

/-- The step of a refused segment, with what the log says of the wait of its row. -/
theorem refused_told (lasting : Lasting settled) {s prepared : Tcp M Bf Rn Rw Ow}
    {log es : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (read : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, prepared))
    (kept : WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) prepared (log ++ es) h)
    (step : ∃ next es', RefusedStep mem laws config key cookieKey deviceMtu settled prepared (log ++ es) h
      now hd why next es') :
    ∃ next es', RefusedStep mem laws config key cookieKey deviceMtu settled prepared (log ++ es) h
        now hd why next es' ∧
      ∀ at_, prepared.prepared = .Row at_ → RefusalTold mem at_ prepared next es' := by
  cases chosen : prepared.prepared with
  | Nothing | Reset => exact step.imp fun _ => .imp fun _ done => ⟨done, fun _ row => by cases row⟩
  | Row at_ =>
    obtain ⟨next, es', run, after, atTime, onTime, told⟩ :=
      TcpLayerTopAssemblyDischarges.timer_row_unsent_told now hd at_ before read chosen kept.1 why
    have quiet : ∀ a ∈ tookAbove tcpReading h [.down (.request hd.requested), .unsent why], a = .call 0 .abort := by
      simp [tookAbove]
    have names := kept.2.of_quiet lasting kept.1.kept after.kept after.only_logged quiet
      ((RowsRel.of_unsent (laws := laws) before.toRel read kept.1.toRel run).mono fun _ _ _ => RefusedRow.held)
      (kept.2.opened.of_quiet kept.1.kept after.toRel quiet atTime)
    refine ⟨next, es', ⟨run, ⟨after, names⟩, ?_, ?_⟩, fun _ row => by cases row; exact told⟩ <;>
      simp only [strict_clock]
    · exact atTime
    · exact onTime_strict names.refused onTime

end TcpLayerTopJoin
