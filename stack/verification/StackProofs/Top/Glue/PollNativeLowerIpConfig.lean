import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollNativeOwedExpireConfig
import StackProofs.Top.Glue.PollNativeLowerIpFrame
import StackProofs.Top.Glue.PollNativeOwedPrepareExpire

/-! The native lower stack leaves the IP config untouched. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect (StackIp)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem tick_keeps_config {before after : StackHost R MB} {now eff : U64}
    (ran : Host.tick (ipMem R MB) before now = ok (eff, after)) :
    after.config = before.config := by
  obtain ⟨_, _, tick⟩ := IpLayerHost.host_tick_val (ipMem R MB) before now
  cases (Library.ok_pair_inj (tick.run.symm.trans ran)).2
  rw [tick.host_eq]

private theorem mtu_clock_keeps_config {before after : StackHost R MB} {now : U64}
    (ran : Host.path_mtu_clock (ipMem R MB) before now = ok after) :
    after.config = before.config := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact tick_keeps_config tick
  · cases Library.ok_inj ran
    rfl

private theorem settle_keeps_config {before after : StackHost R MB} {now : U64}
    (ran : Host.settle_owed (ipMem R MB) before now = ok after) :
    after.config = before.config := by
  unfold Host.settle_owed at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    have same := tick_keeps_config tick
    exact same
  · cases Library.ok_inj ran
    rfl

private theorem prepare_keeps_config
    {before after : StackIp R MB} {now : U64}
    {offer : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (ran : (ipTakes R MB).LayerInst.prepare before now = ok (offer, after)) :
    after.host.config = before.host.config := by
  obtain ⟨_, aged, settled, expired, _, _, frame, settle, expiry, _, _, _, host, _⟩ :=
    native_owed_prepare_expiry_fields ran
  have settledConfig : settled.config = aged.config := by
    split at settle
    · exact settle_keeps_config settle
    · cases Library.ok_inj settle
      rfl
  have expiryConfig : expired.host.config = settled.config := by
    unfold nativePrepareExpireCall at expiry
    split at expiry
    · obtain ⟨_, _, expiry⟩ := Library.bind_ok_inv expiry
      obtain ⟨_, _, expiry⟩ := Library.bind_ok_inv expiry
      split at expiry
      · exact native_ip_expire_keeps_config expiry
      · cases Library.ok_inj expiry
        rfl
    · cases Library.ok_inj expiry
      rfl
  rw [host, expiryConfig, settledConfig, frame.config]

private theorem progress_keeps_config {before after : StackIp R MB}
    (ran : (ipTakes R MB).LayerInst.lower_progress before = ok after) :
    after.host.config = before.host.config := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
    (ipMem R MB) before = _ at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  split at ran
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at ran
    cases Library.ok_inj ran
    rfl
  · cases Library.ok_inj ran
    rfl

private theorem defer_keeps_config {before after : StackIp R MB} {now : U64} {retry : layer.Retry}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) before now retry = ok after) :
    after.host.config = before.host.config := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at ran
  obtain ⟨staged, deferred, ran⟩ := Library.bind_ok_inv ran
  have kept : staged.host = before.host := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at deferred
    obtain ⟨_, _, deferred⟩ := Library.bind_ok_inv deferred
    split at deferred <;> (cases Library.ok_inj deferred; rfl)
  obtain ⟨front, _, ran⟩ := Library.bind_ok_inv ran
  cases front <;> (cases Library.ok_inj ran; rw [kept])

private theorem emit_keeps_config {before after : StackIp R MB} {now : U64} {buf bytes : Slice U8}
    (ran : (ipTakes R MB).LayerInst.emit before now buf = ok (after, bytes)) :
    after.host.config = before.host.config := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    (ipMem R MB) before now buf = _ at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at ran
  obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).1
  have same := tick_keeps_config tick
  exact same

private theorem unsent_keeps_config {before after : StackIp R MB} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (ran : (ipTakes R MB).LayerInst.unsent before now why = ok after) :
    after.host.config = before.host.config := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    (ipMem R MB) before now why = _ at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  rfl

private theorem configLowerKeeper
    (config : Config) : IpLowerKeeper (fun ip : StackIp R MB => ip.host.config = config) where
  lower_progress ran held := (progress_keeps_config ran).trans held
  emit ran held := (emit_keeps_config ran).trans held
  unsent ran held := (unsent_keeps_config ran).trans held
  prepare ran held := (prepare_keeps_config ran).trans held
  path_mtu_clock ran held := (mtu_clock_keeps_config ran).trans held

/-- Every literal lower return preserves IP configuration, including either
value of any_ip, independently of the device's loan or the resulting answer. -/
theorem native_lower_step_keeps_config {D : Type}
    {driver : device.Device D} {now : time.Instant}
    {before after : Stack R MB} {dev dev' : D} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, after, dev')) :
    after.ip.host.config = before.ip.host.config :=
  native_lower_step_keeps_ip_property (configLowerKeeper before.ip.host.config)
    (fun _ _ _ _ _ told held => (defer_keeps_config told).trans held) ran rfl

/-- A finite lower drain preserves the setting through every successful
write and through the final native device answer. -/
theorem native_lower_drain_keeps_config {D : Type}
    {driver : device.Device D} {now : time.Instant}
    {before after : Stack R MB} {dev dev' : D} {changed continues marked : Bool}
    (ran : LowerDrain driver now before dev changed after dev' continues marked) :
    after.ip.host.config = before.ip.host.config := by
  induction ran with
  | idle step | blocked step | retry step => exact native_lower_step_keeps_config step
  | sent step _ ih => exact ih.trans (native_lower_step_keeps_config step)

#print axioms native_lower_step_keeps_config
#print axioms native_lower_drain_keeps_config

end StackGlue.Poll
