import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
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
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.ClearDeferredKeepsWithReads
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

open TcpLayerTopInv

open TcpLayerTopRowsInvPlus

open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)

open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)

open TcpLayerTopRowPath (RowPathCong)

open TcpLayerTopRowSack (RowSackCong)

open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)

open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey}

section StepClockAndUnblocked

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `Tcp.step_clock` preserves `RecordsStep` and `RowsInvPlus` at the same witness `cs`. -/
theorem step_clock_rel_with_reads_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (now : U64) (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInvPlus mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    [noCookie : NoCookieKey cookieKey] :
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) ∧
    (stepped s now).rows = s.rows ∧
    (stepped s now).clock = effNow s now ∧
    (effNow s now).val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now ∧
    TcpTopInvPlus mem laws config key cookieKey (stepped s now) (l ++ es) h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey) ∧
    RowsInvPlus mem laws config key cookieKey (stepped s now) cs (l ++ es) ∧
    NotBeforeInv mem laws (stepped s now) cs (l ++ es) ∧
    DueInv mem laws (stepped s now) cs (l ++ es) ∧
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  obtain ⟨hstep, hrows_eq, hclk_eq, heff, hRel', hR', hRows', hnb', hdue', hAt, hOn⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now hRel hR hRows.1 hnb hdue
  have hRec' : RecordsInv laws (stepped s now) cs := recordsInv_of_rows_eq hRows.2 hrows_eq
  have hPlus : TcpTopInvPlus mem laws config key none (stepped s now) _ h :=
    ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
      ⟨cs, hR', ⟨hRows', hRec'⟩, hnb', hdue'⟩, hRel'.no_wire_close, hRel'.no_rtt_cleared, hRel'.open_first⟩
  exact ⟨hstep, hrows_eq, hclk_eq, heff, hPlus, hR', ⟨hRows', hRec'⟩, hnb', hdue', hAt, hOn⟩

/-- Unconditional `TcpTopInvPlus` preservation across `Tcp.step_clock`. -/
theorem step_clock_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    [noCookie : NoCookieKey cookieKey] :
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    TcpTopInvPlus mem laws config key cookieKey (stepped s now) (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨_, _, _, _, hPlus, _, _, _, _, hAt, hOn⟩ :=
    step_clock_rel_with_reads_plus now H.toRel hR hRows hnb hdue
  exact ⟨hPlus, hAt, hOn⟩

/-- Unconditional `TcpTopInvPlus` preservation across `Tcp.clear_deferred`. -/
theorem clear_deferred_keeps_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    [noCookie : NoCookieKey cookieKey] :
    ∃ s', Tcp.clear_deferred mem s = ok s' ∧ TcpTopInvPlus mem laws config key cookieKey s' l h := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨s', hcd, hPlus, _, _, _⟩ :=
    clear_deferred_keeps_with_reads H.toRel hR hRows hnb hdue
  exact ⟨s', hcd, hPlus⟩

/-- **Unconditional `Layer.unblocked` step over `TcpTopInvPlus`.** -/
theorem unblocked_step_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    [noCookie : NoCookieKey cookieKey] :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopInvPlus mem laws config key cookieKey s' l h := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  rw [TcpLayerTopTimersDeferred.unblocked_spec]
  split
  · exact clear_deferred_keeps_plus H
  · exact ⟨s, rfl, H⟩

/-- **Unconditional discharge of `RecordsPreserved.unblocked`.** -/
theorem unblocked_records_preserved {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hunb : (tcpTakes mem).LayerInst.unblocked s = ok s')
    (_hRel' : TcpTopRel mem laws config key cookieKey s' l h)
    [noCookie : NoCookieKey cookieKey] :
    TcpTopInvPlus mem laws config key cookieKey s' l h := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨s₁, hs₁, hPlus₁⟩ := unblocked_step_plus H
  obtain rfl := ok_inj (hs₁.symm.trans hunb)
  exact hPlus₁

end StepClockAndUnblocked

#print axioms step_clock_plus

#print axioms clear_deferred_keeps_plus

#print axioms unblocked_step_plus

#print axioms unblocked_records_preserved

end TcpLayerTopRowsInvPlusPrepare
