import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.StatusSet.StepConn
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeStatusSet: Phase1Handshake.call_status -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow (refresh_cold_mask_spec)

/-! ## Complete `Phase1Handshake.call_status` -/

variable {M Bf Rn Rw Ow : Type}

theorem call_status_impl {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Status nm, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hwf_s1 : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer := by
    intro row ho
    obtain ⟨_, _, hrows0, _, _⟩ := hRel.witness
    obtain ⟨n, hn, _⟩ := hrows0.count_ok
    have hlt : nm.row.val < n.val := by
      by_contra hge
      have hnone := laws.rows.2.2.1 s.rows n nm.row hn (Nat.le_of_not_lt hge)
      rw [ho] at hnone; cases ok_inj hnone
    exact (hrows0.slot_wf nm.row row ⟨n, hn, hlt, ho⟩).send_ring
  obtain ⟨ans, hans, hcases⟩ := host_status_spec laws s1 nm hwf_s1
  rcases hcases with ⟨row, ho, owned, hne_cl, st, _, status, _, rfl⟩ | ⟨href, _⟩
  · obtain ⟨cs, reads, hrows, hnb, due⟩ := hRel.witness
    obtain ⟨n, hn, _⟩ := hrows.count_ok
    have hlt : nm.row.val < n.val := by
      by_contra hge
      have hnone := laws.rows.2.2.1 s.rows n nm.row hn (by omega)
      rw [ho] at hnone; cases ok_inj hnone
    have hslot : SlotSome mem s nm.row row := ⟨n, hn, hlt, ho⟩
    have hnm_eq : slotRecordId nm.row row = tcpNameId nm := by
      unfold slotRecordId; rw [owned.1]
    have hcall : (tcpHostApi mem).call s now (.Status nm, data) =
        ok ((.Status status, []), s1) :=
      tcpHostApi_call_eq (by
        simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1, hans, bind_ok])
    have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
    have hstep_stat := rowStepOk_of_clock (t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      hrows hnb hslot (Nat.le_refl row.now.val)
    obtain ⟨hRel', hAt, hOT, _⟩ := step_same_state_user_conn (s' := s1)
      (xs := [.above (.call (.Status nm, data)), .up (.answer (.Status status, []))])
      now eff nm.row row row .status hRel reads hrows hnb due heff hslot hne_cl owned.2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
      (fun j => by by_cases hji : j = nm.row <;> simp [hji, s1, ho, sameStateUserRow_of_ne_release .status row (by decide)])
      hstep_stat (hrows.ts_offset_sync nm.row row hslot)
      (Nat.le_refl _) (Nat.le_trans (hRel.clock_inv.row_now_le nm.row row hslot) hclk_le)
      (Or.inl trivial)
      (fun _ tr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [nagleOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h1
        · simp only [cubicOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h2
        · simp only [r2Now, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h3
        · simp only [userTimeoutNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h4
        · simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h5
        · intro hne; simp only [keepAliveNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h6 hne
        · simp only [reportsOn, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h7
        · simp only [diffservNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h8
        · simp only [ttlNow, settingsNow, Settings.read]; rw [lastCall_snoc_none _ _ _ _ rfl]; exact h9)
      (fun _ tr prior => settingsReads_snoc_other rfl (by simp [Entry.setting, UserCall.isSetting]) prior)
      (by simp [tookBelow])
      (by simp [tookAbove, tcpReading, hnm_eq, UserCall.toAsk])
      (by simp only [ups, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
      (by simp [downs]) (by intro eq; cases eq) rfl
    exact ⟨(.Status status, []), s1, _, hcall, hRel', hAt, hOT⟩
  · exact call_status_refused now nm data hRel href

end TcpLayerTopHandshakeStatusSet
