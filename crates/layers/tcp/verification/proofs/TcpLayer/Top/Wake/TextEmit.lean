import TcpLayer.Effect.Tcp.PutsOff
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRowText
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.ResolutionMeets
import TcpLayer.Top.Wake.TextDeferred

/-! # The segment that `prepare` chose goes, or is refused, and text that waits keeps its time

TCP hands the segment to the layer below at the time it chose it. After another call in between, the row can be due
at a later time than the one `emit` gets, and nothing is said of that case here. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies unsentAfterSent_persist)
open TcpLayerTopTimersRowEmit (ChosenRow)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s₀ s s' : Tcp M Bf Rn Rw Ow} {l l' es : List TcpSettleEv} {h h₁ h' : List LayerEvSettle} {now : U64} {nm since : Nat}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}

private theorem resting_then_grown {middle : Tcp M Bf Rn Rw Ow} {chosen : Prepared}
    (first : RowsRel mem (fun _ => Resting) s middle) (laws : TcpStorageLaws mem)
    (run : Tcp.grow_sent mem middle chosen = ok s') : RowsRel mem (fun _ => Resting) s s' :=
  first.comp (.of_grow_sent laws run) fun _ _ _ _ rests ⟨_, _, _, same⟩ => rests.trans
    (SameSend.resting (same ▸ { kept := fun _ waits => waits.of_frame id }))

/-- `emit`, which writes the segment that `prepare` chose at the same time, keeps the time of each row. -/
private theorem emit_rows (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s)) {out out' : Slice U8}
    (len : out.length = hd.len.val) (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out')) :
    RowsRel mem (fun _ => Resting) s s' := by
  obtain ⟨middle, run, grow⟩ := TcpEffect.Tcp.layer_emit_ok.mp run
  refine resting_then_grown ?_ laws grow
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, _, again, chose⟩ := tcp_prepare_keeps now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans prep)
  obtain ⟨-, -, readChosen⟩ := TcpLayerTopTimersBurstHost.prepare_retry_flight_spec now base.toRel prep
  rcases readChosen hd rfl with reset | ⟨at_, _, selected, -, -⟩
  · exact .of_rows (fun _ => .refl) (TcpLayerTopTimersBurst.write_chosen_reset_progress mem _ middle now out out' reset run).rows
  obtain ⟨_, _, _, _, native, -, present, present', count, others, -, sent, -⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_exec_spec now hd at_ out base.toRel prep selected chose.toRel len
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans run)
  have resting := (ChosenRow.of_prepare now hd at_ base.toRel prep selected chose.toRel _ present).resting chose.toRel sent
  obtain ⟨_, _, _, read⟩ := present
  obtain ⟨_, _, _, read'⟩ := present'
  refine .of_reads (fun _ => .refl) count fun i => ?_
  by_cases here : i = at_
  · subst here; exact .inr ⟨_, _, read, read', resting⟩
  · exact .inl (others i here)

/-- The segment that `prepare` chose goes at the same time. -/
theorem TextSince.of_emit (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s)) {out out' : Slice U8}
    (len : out.length = hd.len.val) (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l' ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l' es nm) : TextSince mem s' nm since :=
  from_.of_resting rel' waited (emit_rows rel prep len run)

theorem TextTimed.of_emit (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s)) {out out' : Slice U8}
    (len : out.length = hd.len.val) (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out'))
    (mid : TcpRel mem laws config key cookieKey deviceMtu s l' h₁)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l' ++ es) h') : TextTimed mem s' :=
  timed.of_resting mid rel' (congrArg Prod.snd (TcpEffect.PathLesson.emit_keeps_aside mem run)) (emit_rows rel prep len run)

private theorem SameSend.of_limited {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {old row : conn.Conn Bf Rn} {cap : U32}
    (run : icmp.Conn.limit_segment iR iM eR eM old (.Segment cap) 0#u16 0#u16 = ok row) : SameSend old row := by
  cases TcpLayerSizeRefusal.limit_segment_effect iR iM eR eM old cap _ _ row run with
  | small _ => exact .refl _
  | written _ _ _ _ =>
    exact { kept := fun _ waits => waits.of_frame (.imp_left fun owes => by
      simp only [TcpEffect.pathWritten, owes, ite_self]) }

/-- A sent row that the layer below then refused. -/
private theorem Resting.of_refused {occ : Bool} {sent : conn.Conn Bf Rn}
    (ordered : sent.send.una.val ≤ sent.send.next.val ∧ sent.send.next.val ≤ sent.send.max.val) :
    Resting sent (unsentAfterSent occ sent) := fun rests => by
  have idle : sent.send.una.val = sent.send.max.val := congrArg UScalar.val rests.una
  refine ⟨⟨rests.opened, rests.acked, rests.una, UScalar.eq_of_val_eq ?_, rests.text, rests.window⟩, fun _ waits =>
    waits.of_frame id (persist := ?_)⟩
  · simp only [conn.Conn.send] at *; omega
  · rcases unsentAfterSent_persist (occ := occ) ordered.2 with kept | ⟨-, moved⟩
    · exact (congrArg UScalar.val kept).le
    · have next : (unsentAfterSent occ sent).send.next.val = sent.send.una.val := congrArg UScalar.val rests.next
      exact absurd moved (by rw [next]; exact lt_irrefl _)

/-- `unsent`, by which the layer below refuses the segment that `prepare` chose at the same time. -/
private theorem unsent_rows (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    {why : fictionet_interface_datagrams.SendRefusal} (run : (tcpTakes mem).LayerInst.unsent s now why = ok s') :
    RowsRel mem (fun _ => Resting) s s' := by
  obtain ⟨_, run, grow⟩ := TcpEffect.Tcp.layer_unsent_ok.mp run
  refine resting_then_grown ?_ laws grow
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, _, again, chose⟩ := tcp_prepare_keeps now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prep.symm.trans again)
  by_cases off : TcpEffect.PutsOff s why
  · exact deferred_rows laws chose.toRel.clock_inv.row_now_le ((TcpEffect.Tcp.refused_puts_off off).symm.trans run)
  have refused := RowsRel.of_refused off base.toRel prep chose.toRel run
  have one {i : Usize} {old row : conn.Conn Bf Rn} (slot : SlotSome mem s i old) (shape : RefusedSent mem s i old row) :
      Resting old row := by
    rcases shape with rfl | ⟨_, limited⟩ | ⟨selected, marks, sent, native, rfl⟩
    · exact .refl _
    · exact (SameSend.of_limited limited).resting
    · have chosen := ChosenRow.of_prepare now hd i base.toRel prep selected chose.toRel old slot
      have marked : SameSend sent (marks.sent.row sent) :=
        { kept := fun _ waits => waits.of_frame id }
      have ordered := chosen.ordered chose.toRel native
      exact ((chosen.resting chose.toRel native).trans marked.resting).trans (Resting.of_refused ordered)
  exact ⟨fun i row slot => (refused.back i row slot).imp fun _ prior => ⟨prior.1, one prior.1 prior.2⟩,
    fun i old slot => (refused.forth i old slot).imp fun _ next => ⟨next.1, one slot next.2⟩, refused.count⟩

/-- The layer below refuses the segment that `prepare` chose. -/
theorem TextSince.of_unsent (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    {why : fictionet_interface_datagrams.SendRefusal} (run : (tcpTakes mem).LayerInst.unsent s now why = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l' ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l' es nm) : TextSince mem s' nm since :=
  from_.of_resting rel' waited (unsent_rows rel prep run)

theorem TextTimed.of_unsent (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    {why : fictionet_interface_datagrams.SendRefusal} (run : (tcpTakes mem).LayerInst.unsent s now why = ok s')
    (mid : TcpRel mem laws config key cookieKey deviceMtu s l' h₁)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l' ++ es) h') : TextTimed mem s' :=
  timed.of_resting mid rel' (congrArg Prod.snd (TcpEffect.PathLesson.unsent_keeps_aside mem run)) (unsent_rows rel prep run)

end TcpTop
