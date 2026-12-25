import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRowText
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.ResolutionMeets
import TcpLayer.Top.Wake.TextDeferred
import TcpLayer.Top.Wake.TextWaited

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
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s₀ s s' : Tcp M Bf Rn Rw Ow} {l l' es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}

/-- `emit`, which writes the segment that `prepare` chose at the same time. -/
theorem TextSince.of_emit (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s)) {out out' : Slice U8}
    (len : out.length = hd.len.val) (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l' ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l' es nm) : TextSince mem s' nm since := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, _, again, chose⟩ := tcp_prepare_keeps now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans prep)
  refine from_.of_rows rel' waited fun i old row slot slot' _ _ rest waits => ?_
  obtain ⟨-, -, readChosen⟩ := TcpLayerTopTimersBurstHost.prepare_retry_flight_spec now base.toRel prep
  rcases readChosen hd rfl with reset | ⟨at_, _, selected, -, -⟩
  · have same := (TcpLayerTopTimersBurst.write_chosen_reset_progress mem _ s' now out out' reset run).rows
    obtain rfl := SlotSome.unique slot (by simpa only [SlotSome, same] using slot')
    exact waits
  obtain ⟨_, _, _, _, native, -, present, present', count, others, -, sent, -⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_exec_spec now hd at_ out base.toRel prep selected chose.toRel len
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans run)
  by_cases here : i = at_
  · subst here
    obtain rfl := SlotSome.unique slot present
    obtain rfl := SlotSome.unique slot' present'
    exact (ChosenRow.of_prepare now hd i base.toRel prep selected chose.toRel _ slot).textFrom chose.toRel waits sent
      rest.una.symm rest.waits
  · obtain rfl := SlotSome.unique slot (by simpa only [SlotSome, count, others i here] using slot')
    exact waits

private theorem textFrom_limited {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {old row : conn.Conn Bf Rn} {cap : U32} (waits : TextFrom old since)
    (run : icmp.Conn.limit_segment iR iM eR eM old (.Segment cap) 0#u16 0#u16 = ok row) : TextFrom row since := by
  cases TcpLayerSizeRefusal.limit_segment_effect iR iM eR eM old cap _ _ row run with
  | small _ => exact waits
  | written _ _ _ _ =>
    refine waits.of_frame (.imp_left fun owes => ?_)
    simp only [TcpEffect.pathWritten, owes, ite_self]

/-- `unsent`, by which the layer below refuses the segment that `prepare` chose at the same time. -/
theorem TextSince.of_unsent (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    {why : fictionet_interface_datagrams.SendRefusal} (run : (tcpTakes mem).LayerInst.unsent s now why = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l' ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l' es nm) : TextSince mem s' nm since := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, _, again, chose⟩ := tcp_prepare_keeps now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans prep)
  by_cases off : TcpEffect.PutsOff _ why
  · exact from_.of_put_off laws chose.toRel.clock_inv.row_now_le ((TcpEffect.Tcp.layer_unsent_puts_off off).symm.trans run)
  refine from_.of_rows rel' waited fun i old row slot slot' _ _ rest waits => ?_
  obtain ⟨_, there, refused⟩ := (RowsRel.of_unsent_sent off base.toRel prep chose.toRel run).forth i old slot
  obtain rfl := SlotSome.unique slot' there
  rcases refused with rfl | ⟨_, limited⟩ | ⟨selected, marks, sent, native, rfl⟩
  · exact waits
  · exact textFrom_limited waits limited
  have chosen := ChosenRow.of_prepare now hd i base.toRel prep selected chose.toRel old slot
  obtain ⟨una_next, next_max⟩ := chosen.ordered chose.toRel native
  have idle : sent.send.una.val = sent.send.max.val := congrArg UScalar.val rest.una
  have next : _ = sent.send.una.val := congrArg UScalar.val rest.next
  have went := chosen.textFrom chose.toRel waits native rest.una.symm
    (rest.waits.of_frame rfl rfl (UScalar.eq_of_val_eq (by simp only [conn.Conn.send] at *; omega)) rfl)
  refine went.of_frame id (persist := ?_)
  rcases unsentAfterSent_persist (occ := planOccupies _)
    (sent := { marks.row sent with incarnation.wait_v6 := 0#u64 }) next_max with kept | ⟨-, moved⟩
  · exact (congrArg UScalar.val kept).le
  · exact absurd moved (by change ¬ sent.send.una.val < _; simp only [conn.Conn.send] at *; omega)

end TcpTop
