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
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareFullDeferredOwedResetStep
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersColdReset

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- Provides the reset fallback continuation for `TcpLayerTopAssemblyDischarges`. -/
theorem timerResetColdFallback_live
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    [noCookie : NoCookieKey cookieKey] :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    TcpTopRel mem laws config key cookieKey s l h →
    (s.owed_len = 0#usize ∨
      ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
        s.deferred_at = TcpLayerStepClock.effNow s now)) →
    m.LayerInst.prepare s now = ok (some hd, s') →
    s'.prepared = .Reset →
    TcpTopRel mem laws config key cookieKey s' (l ++ es) h →
    hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ es')
          (h ++ [.down (.unit hd.requested out'.val)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
      TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ es') h ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro m r rel _ run hreset kept
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have hprep :
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some hd, s') := run
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep
  simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      simp only [hp] at hprep
      cases (Prod.mk.inj (ok_inj hprep)).1
    | Row at_ =>
      simp only [hp] at hprep
      obtain ⟨o_row, _, hprep⟩ := bind_ok_inv hprep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some _ =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨_, _⟩, _, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, hs'⟩ := Prod.mk.inj (ok_inj hprep)
        rw [← hs'] at hreset
        cases hreset
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      obtain ⟨hpos, hdef, head, headAt, lenEq⟩ :=
        choose_len_reset_facts mem laws s s1 now len count counted rel.clock_inv.clock_lt_far hcl hreset
      obtain ⟨hd', run', limit, emit, unsent, deferred⟩ :=
        TcpLayerTopTimersProgressWrap.prepare_selected_reset mem now len hcl kept hreset
          hpos hdef head headAt lenEq
      obtain ⟨hhd, _⟩ := Prod.mk.inj (ok_inj (run.symm.trans run'))
      obtain rfl := Option.some.inj hhd
      exact ⟨limit, emit, unsent, deferred⟩

#print axioms timerResetColdFallback_live

end TcpLayerTopTimersColdReset
