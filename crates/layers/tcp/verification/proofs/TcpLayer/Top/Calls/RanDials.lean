import TcpLayer.Top.Calls.LogSteps
import TcpLayer.Top.Calls.OpenActiveRan
import TcpLayer.Top.Calls.RanNames

/-! # The calls of a run give a dial no number

After the calls of the application the connection of an active OPEN has no number, whether it was opened before them
(`CallsRan.unnumbered`) or by one of them (`CallsRan.opens_unnumbered`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpRan (RowStep)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : Tcp M Bf Rn Rw Ow} {calls : Ran} {log : List TcpSettleEv} {events : List LayerEvSettle} {nm : TcpName}
  {pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address}

private theorem DialClock.of_rows_held {rows : Rw} (clock : DialClock mem host nm none)
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws host rows) : DialClock mem { host with rows } nm none := by
  rintro _ ⟨n, counted, inside, read⟩
  obtain ⟨old, prior, _, rfl, -⟩ := held.back _ _ read
  exact clock old ⟨n, held.count.symm.trans counted, inside, prior⟩

private theorem dial_step {one : Ran} {next : Tcp M Bf Rn Rw Ow} {es : List TcpSettleEv}
    (did : RowStep mem laws deviceMtu opens now host one next)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (after : TcpRel mem laws config key cookieKey deviceMtu next (log ++ es) (events ++ callEvents one))
    (marked : DialsMarked mem host) (on : DialTo log nm pair) (clock : DialClock mem host nm none) :
    DialClock mem next nm none := by
  cases did with
  | call _ _ ran => exact clock.of_host_call marked live on after ran
  | room held => exact clock.of_rows_held held
  | sent room place owned ran written same =>
    obtain ⟨_, sent, -⟩ := send_in_place_open now _ (live.of_rowsHeld room) place owned ran written
    exact ((clock.of_rows_held room).of_send_in_place place ran rfl (marked.of_rows_held room) sent on.append).of_rows_held same
  | received place _ _ _ consumed => exact clock.of_consume_in_place place consumed rfl marked after on.append
  | refused _ _ same =>
    have clock : DialClock mem { host with clock := effNow host now } nm none := clock
    exact clock.of_rows_held same

/-- The calls give no number to a dial that has none. -/
theorem CallsRan.unnumbered (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) (marked : DialsMarked mem host)
    (on : DialTo log nm pair) (clock : DialClock mem host nm none) : DialClock mem last nm none :=
  ran.walk live (P := fun host log _ _ => DialsMarked mem host → DialTo log nm pair → DialClock mem host nm none →
      DialClock mem last nm none) (fun _ _ _ => id)
    (fun live did made onward _ ih marked on clock =>
      ih (made.marked live marked) on.append (dial_step did live onward.after marked on clock)) marked on clock

/-- **The connection of each active OPEN** among the calls has no number after them. -/
theorem CallsRan.opens_unnumbered (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) (marked : DialsMarked mem host)
    {place : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16} {data : Slice U8} {out : List U8}
    (asked : (.inl (.OpenActive place la lp ra rp, data), .inl (.Named nm, out)) ∈ calls) :
    DialClock mem last nm none := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem asked
  obtain ⟨_, _, _, _, first, there, step, onward, rest⟩ := ran.split live
  cases step with
  | call _ _ run =>
  have opened := open_active_ran run
  exact rest.unnumbered onward.after ((first.marked live marked).of_host_call there run)
    (OpenQuiet.of_open there onward.after opened).dialTo (.of_open there opened)

#print axioms CallsRan.opens_unnumbered

end TcpTop
