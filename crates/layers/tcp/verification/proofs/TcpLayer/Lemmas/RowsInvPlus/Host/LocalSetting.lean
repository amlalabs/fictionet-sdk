import TcpLayer.Lemmas.Handshake.StatusSet.StepLocal.StepLocalSetting
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A local setting keeps the protocol log and gives only the named slot a later clock
and new idle settings. -/
theorem step_local_setting_bump_plus
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data : Slice U8)
    (row row' : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hslot : SlotSome mem s nm.row row)
    (hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = nm.row then ok (some row') else
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (shape : row' = rowWithIdleSettings row row'.now row'.settings.keep_alive_intvl_ms
      row'.settings.keep_alive_probes row'.timers.idle row'.timers.wake row'.keep_alive_at row'.user_timeout_at)
    (hwf : TcpLayerTopHandshakeStatusSet.SettingWf { row with now := row'.now } row' setting)
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (hask : tcpSettingAsk setting = .setLocal)
    (hhost_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
    let xs : List LayerEv := [.above (.call (.Set nm setting, data)), .up (.answer (.Taken, []))]
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  obtain ⟨cs, reads, ⟨rows, records⟩, notBefore, due⟩ := H.witness
  have offset : TsOffsetSync key row' := by
    rw [shape]
    exact rows.ts_offset_sync nm.row row hslot
  obtain ⟨rel, atTime, onTime, newReads, newRows, newNotBefore, newDue⟩ :=
    TcpLayerTopHandshakeStatusSet.step_local_setting (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev) now eff nm setting data row row'
      H.toRel (cs := cs) ⟨reads, rows, notBefore, due⟩ heff hslot hgen hne_cl hfields
      hcnt_eq hrow_eq hwf offset hnow_ge hnow_le hask
      (by rw [shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [shape]) (by rw [shape]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [shape]) hhost_gen
  refine ⟨?_, atTime, onTime⟩
  apply TcpTopInvPlus.of_step rel _ records
  refine ⟨cs, newReads, newRows, newNotBefore, newDue, fun records => ?_⟩
  refine recordsInv_step records hcnt_eq (fun j different => by rw [hrow_eq, ite_eq_right different])
    (fun _ _ => rfl) hslot (by rw [hrow_eq, ite_eq_left rfl]) ?_
    (fun _ => .of_open (by rw [shape]; exact hne_cl))
  intro old
  rw [shape]
  exact lastRecords_of_bump _ hnow_ge old _ _ _ _ _ _

end TcpLayerTopRowsInvPlusHost
