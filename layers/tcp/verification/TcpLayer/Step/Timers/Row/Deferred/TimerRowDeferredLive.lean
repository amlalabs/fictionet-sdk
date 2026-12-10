import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Reset.DeferredRowRel
import TcpLayer.Lemmas.Timers.Row.Deferred.ChooseRowsColdLoopRowDeferredFacts
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offerTail offer_reset_facts offer_none_facts
  choose_len_loop1_eq_loop0 choose_len_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowDeferred

variable {cookieKey : Option TcpCookieKey}

/-! # Phase 4: `timerRowDeferred` discharge (`TcpLayerTopTimersRowDeferred`)

Discharges the `timerRowDeferred` hypothesis of
`TcpLayerTopAssemblyDischarges.prepareStep_live` and
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`:
when `Layer.prepare s now = ok (some hd, s')` selects `s'.prepared = .Row at_`,
`Layer.deferred s' now` succeeds and preserves `TcpTopRel`, `r.At`, and `OnTime`.
-/

/-- Arming a lower deferral and marking the row keeps the fresh ISS
equation along with its recorded selection time. -/
theorem deferRow_keeps_fresh_iss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {key : Array U8 32#usize} {row armed : conn.Conn B E} {plan : output.Plan} {now : U64}
    {cutoff : Nat}
    (selected : TcpLayerTopTimersEmitRow.FreshIssSelected key row)
    (before : row.incarnation.isn_chosen_at.val ≤ cutoff)
    (arm : output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed) :
    TcpLayerTopTimersEmitRow.FreshIssSelected key (TcpLayerTopTimersChosen.deferRow armed) ∧
      (TcpLayerTopTimersChosen.deferRow armed).incarnation.isn_chosen_at.val ≤ cutoff := by
  obtain ⟨_, ends, iss, clock⟩ :=
    TcpLayerTopTimersChosen.deferRow_keeps_isn_selection bR bM eR eM row armed plan now arm
  exact ⟨selected.frame ends iss clock, by rwa [clock]⟩

section Main

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharges the `timerRowDeferred` hypothesis of
`TcpLayerTopAssemblyDischarges.prepareStep_live` and
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`. -/
theorem timerRowDeferred_live
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    [noCookie : NoCookieKey cookieKey] :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
      TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ es') h ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro m r
  obtain ⟨hdef_at, row, hslot, hlive, hclk_le, _⟩ := prepare_row_deferred_facts rel prep selected
  obtain ⟨heffc, htw⟩ := TcpLayerTopTimersRowTwLive.prepare_row_tw_live rel prep selected
  obtain ⟨s'', es', hdef, hRel'', hAt, hOn, _, _, _⟩ :=
    TcpLayerTopTimersReset.deferred_row_rel now at_ row rel' selected hslot hlive hclk_le hdef_at
      (by rw [heffc]; exact htw row hslot)
  exact ⟨s'', es', hdef, hRel'', hAt, hOn⟩

end Main

#print axioms timerRowDeferred_live

end TcpLayerTopTimersRowDeferred
