import StackProofs.Top.Glue.PollNativeOwedExpireSlots
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Effect.Stack.DrainNotice
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop

/-! The actual settlement and expiration stages inside one native prepare. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open StackEffect (StackIp)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

local notation "IpState" => StackIp R MB

/-- The expiry subcall of prepare, with the literal stored reassembly wake
and the effective clock from the host after settlement. -/
def nativePrepareExpireCall (clock : U64) (entry : IpState) : Result IpState :=
  if entry.reasm.earliest != core.num.U64.MAX then do
    let eff ← if clock > entry.host.now then ok clock else ok entry.host.now
    let wake ← reasm.Reassembly.wake (ipMem R MB) entry.reasm
    if wake ≤ eff then Ip.expire (ipMem R MB) entry eff else ok entry
  else ok entry

/-- A native prepare expiry either skips with its actual guard, or runs
the exact ordered slot scan after normalizing the selected clock. -/
inductive NativePrepareExpireScan (clock : U64) (entry : IpState) : IpState → Prop
  | idle (empty : entry.reasm.earliest = core.num.U64.MAX) :
      NativePrepareExpireScan clock entry entry
  | waits (scheduled : entry.reasm.earliest ≠ core.num.U64.MAX) {wake : U64}
      (read : reasm.Reassembly.wake (ipMem R MB) entry.reasm = ok wake)
      (later : ¬ wake ≤ (if clock > entry.host.now then clock else entry.host.now)) :
      NativePrepareExpireScan clock entry entry
  | expires {after : IpState} (scheduled : entry.reasm.earliest ≠ core.num.U64.MAX)
      {wake scanClock : U64}
      (read : reasm.Reassembly.wake (ipMem R MB) entry.reasm = ok wake)
      (due : wake ≤ (if clock > entry.host.now then clock else entry.host.now))
      (time : layer.call_time (if clock > entry.host.now then clock else entry.host.now) = ok scanClock)
      (scan : NativeOwedExpireSlots scanClock 0#usize entry after) :
      NativePrepareExpireScan clock entry after

theorem native_prepare_expire_scan {clock : U64} {entry after : IpState}
    (run : nativePrepareExpireCall clock entry = ok after) :
    NativePrepareExpireScan clock entry after := by
  unfold nativePrepareExpireCall at run
  split at run
  · rename_i scheduled
    obtain ⟨chosen, clockRead, run⟩ := Library.bind_ok_inv run
    have atTime : chosen = (if clock > entry.host.now then clock else entry.host.now) := by
      split at clockRead <;> rename_i later
      · rw [ite_eq_left later]
        exact (Library.ok_inj clockRead).symm
      · rw [ite_eq_right later]
        exact (Library.ok_inj clockRead).symm
    subst chosen
    obtain ⟨wake, read, run⟩ := Library.bind_ok_inv run
    by_cases due : wake ≤ (if clock > entry.host.now then clock else entry.host.now)
    · rw [ite_eq_left due] at run
      obtain ⟨_, time, slots⟩ := native_ip_expire_slots run
      exact .expires (by simpa using scheduled) read due time slots
    · rw [ite_eq_right due] at run
      cases Library.ok_inj run
      exact .waits (by simpa using scheduled) read due
  · rename_i idle
    cases Library.ok_inj run
    exact .idle (UScalar.eq_of_val_eq (by simpa using idle))

/-- The two queue-changing stages and the physical front they produce.
Retry handling retains the host and reassembly of that same output. -/
structure NativeOwedPrepareExpiry (before after : IpState) (now : U64)
    (offer : Option (layer.Header (fictionet_interface_packets.Frame U32))) : Prop where
  stages : ∃ (clock : U64) (aged settled : StackHost R MB) (afterExpiry : IpState)
      (front : Option (layer.Header (fictionet_interface_packets.Frame U32))),
    layer.call_time now = ok clock ∧
    aged.icmp = before.host.icmp ∧
    (if aged.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) aged clock else ok aged) = ok settled ∧
    nativePrepareExpireCall clock { before with host := settled } = ok afterExpiry ∧
    NativePrepareExpireScan clock { before with host := settled } afterExpiry ∧
    icmp.Icmp.front (ipMem R MB) afterExpiry.host.icmp = ok front ∧
    (offer = none ∨ offer = front) ∧
    after.host = afterExpiry.host ∧ after.reasm = afterExpiry.reasm

/-- What the pre-settlement work preserves: the owned ring, both address counts, the settings, the
largest payloads, and a clock short of the last instant. -/
structure NativePrepareHostFrame (before after : StackHost R MB) : Prop where
  ring : after.icmp = before.icmp
  len4 : after.v4_len = before.v4_len
  len6 : after.v6_len = before.v6_len
  config : after.config = before.config
  payload : after.payload_max = before.payload_max
  clock : before.now.val < U64.max → after.now.val < U64.max

theorem NativePrepareHostFrame.refl (host : StackHost R MB) : NativePrepareHostFrame host host :=
  ⟨rfl, rfl, rfl, rfl, rfl, id⟩

theorem NativePrepareHostFrame.trans {first middle last : StackHost R MB}
    (a : NativePrepareHostFrame first middle) (b : NativePrepareHostFrame middle last) :
    NativePrepareHostFrame first last :=
  ⟨b.ring.trans a.ring, b.len4.trans a.len4, b.len6.trans a.len6, b.config.trans a.config,
    b.payload.trans a.payload, b.clock ∘ a.clock⟩

theorem tick_preserves_frame {before after : StackHost R MB} {now eff : U64}
    (ran : Host.tick (ipMem R MB) before now = ok (eff, after)) :
    NativePrepareHostFrame before after := by
  obtain ⟨_, _, tick⟩ := IpLayerHost.host_tick_val (ipMem R MB) before now
  cases (Library.ok_pair_inj (tick.run.symm.trans ran)).2
  rw [tick.host_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun short => by rw [tick.eff_val]; omega⟩

private theorem set_now_preserves_frame {before after : StackHost R MB} {now : U64}
    (ran : Host.set_now (ipMem R MB) before now = ok after) :
    NativePrepareHostFrame before after := by
  unfold Host.set_now at ran
  rw [Machines.call_time_eq, bind_ok] at ran
  have called : (Machines.callNow now).val < U64.max := by rw [Machines.callNow_val]; scalar_tac
  split_ifs at ran <;>
    (simp only [bind_ok] at ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl, rfl, rfl, fun short => by first | exact called | exact short⟩)

theorem mtu_clock_preserves_frame {before after : StackHost R MB} {now : U64}
    (ran : Host.path_mtu_clock (ipMem R MB) before now = ok after) :
    NativePrepareHostFrame before after := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact tick_preserves_frame tick
  · cases Library.ok_inj ran
    exact .refl _

private theorem unblocked_keeps_host_reasm {before after : IpState}
    (ran : (ipTakes R MB).LayerInst.unblocked before = ok after) :
    after.host = before.host ∧ after.reasm = before.reasm := by
  change ok { before with deferred_at := core.num.U64.MAX, retry := none } = ok after at ran
  cases Library.ok_inj ran
  exact ⟨rfl, rfl⟩

/-- Read the native stages for any returned prepare and either answer. An IP that waits for nothing offers
the front. -/
theorem native_owed_prepare_expiry_fields {before after : IpState} {now : U64}
    {offer : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (ran : (ipTakes R MB).LayerInst.prepare before now = ok (offer, after)) :
    ∃ (clock : U64) (aged settled : StackHost R MB) (afterExpiry : IpState)
      (front : Option (layer.Header (fictionet_interface_packets.Frame U32))),
      layer.call_time now = ok clock ∧
      NativePrepareHostFrame before.host aged ∧
      (if aged.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) aged clock else ok aged) = ok settled ∧
      nativePrepareExpireCall clock { before with host := settled } = ok afterExpiry ∧
      NativePrepareExpireScan clock { before with host := settled } afterExpiry ∧
      icmp.Icmp.front (ipMem R MB) afterExpiry.host.icmp = ok front ∧
      (offer = none ∨ offer = front) ∧
      after.host = afterExpiry.host ∧ after.reasm = afterExpiry.reasm ∧
      (afterExpiry.retry = none → afterExpiry.deferred_at = core.num.U64.MAX →
        after.retry = none ∧ after.deferred_at = core.num.U64.MAX ∧
          (afterExpiry.host.now.val < U64.max → offer = front ∧ after = afterExpiry)) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) before now = _ at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at ran
  obtain ⟨clock, callTime, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨host0, setNow, ran⟩ := Library.bind_ok_inv ran
  have frame0 : NativePrepareHostFrame before.host host0 := by
    split at setNow
    · have same := set_now_preserves_frame setNow
      exact ⟨same.ring, same.len4, same.len6, same.config, same.payload, same.clock⟩
    · cases Library.ok_inj setNow
      exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
  obtain ⟨_, tickStage, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨aged, agedRun, ran⟩ := Library.bind_ok_inv ran
  have frameAged : NativePrepareHostFrame before.host aged := by
    refine NativePrepareHostFrame.trans ?_ (mtu_clock_preserves_frame agedRun)
    split at tickStage
    · split at tickStage
      · obtain ⟨⟨_, _⟩, tick, packed⟩ := Library.bind_ok_inv tickStage
        simp only [uncurry_apply_pair] at packed
        cases Library.ok_inj packed
        have fields := tick_preserves_frame tick
        exact frame0.trans ⟨fields.ring, fields.len4, fields.len6, fields.config, fields.payload, fields.clock⟩
      · split at tickStage
        · obtain ⟨⟨_, _⟩, tick, packed⟩ := Library.bind_ok_inv tickStage
          simp only [uncurry_apply_pair] at packed
          cases Library.ok_inj packed
          have fields := tick_preserves_frame tick
          exact frame0.trans ⟨fields.ring, fields.len4, fields.len6, fields.config, fields.payload, fields.clock⟩
        · cases Library.ok_inj tickStage
          exact ⟨frame0.ring, frame0.len4, frame0.len6, frame0.config, frame0.payload, frame0.clock⟩
    · cases Library.ok_inj tickStage
      exact ⟨frame0.ring, frame0.len4, frame0.len6, frame0.config, frame0.payload, frame0.clock⟩
  obtain ⟨settled, settle, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨afterExpiry, expiry, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨front, read, ran⟩ := Library.bind_ok_inv ran
  have scan := native_prepare_expire_scan (entry := { before with host := settled }) expiry
  refine ⟨clock, aged, settled, afterExpiry, front, callTime, frameAged, settle, expiry, scan, read, ?_⟩
  cases front with
  | none =>
    obtain ⟨answer, state⟩ := Library.ok_pair_inj ran
    cases state
    exact ⟨Or.inl answer.symm, rfl, rfl, fun open_ never => ⟨open_, never, fun _ => ⟨answer.symm, rfl⟩⟩⟩
  | some _ =>
    obtain ⟨eff, clocked, ran⟩ := Library.bind_ok_inv ran
    cases waiting : afterExpiry.retry with
    | none =>
      rw [waiting] at ran
      dsimp only at ran
      split at ran
      · rename_i now_
        obtain ⟨answer, rfl⟩ := Library.ok_pair_inj ran
        refine ⟨Or.inl answer.symm, rfl, rfl, fun _ never => ⟨waiting, never, fun short => ?_⟩⟩
        have called := Machines.callNow_val now
        rw [Machines.call_time_eq] at callTime
        have last := congrArg UScalar.val (never.symm.trans now_)
        rw [← Library.ok_inj clocked, ← Library.ok_inj callTime, core.cmp.impls.OrdU64.max_val, called,
          IpLayerReassemble.u64_max_val] at last
        have some_ : 0 < U64.max := by scalar_tac
        omega
      · obtain ⟨answer, rfl⟩ := Library.ok_pair_inj ran
        exact ⟨Or.inr answer.symm, rfl, rfl, fun _ never => ⟨waiting, never, fun _ => ⟨answer.symm, rfl⟩⟩⟩
    | some pending =>
      rw [waiting] at ran
      obtain ⟨_, retry⟩ := pending
      dsimp only at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · cases retry with
        | At _ =>
          dsimp only at ran
          split at ran
          · obtain ⟨_, unblocked, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨answer, rfl⟩ := Library.ok_pair_inj ran
            have same := unblocked_keeps_host_reasm unblocked
            exact ⟨Or.inr answer.symm, same.1, same.2, nofun⟩
          · obtain ⟨answer, rfl⟩ := Library.ok_pair_inj ran
            exact ⟨Or.inl answer.symm, rfl, rfl, nofun⟩
        | OnLowerProgress =>
          obtain ⟨answer, rfl⟩ := Library.ok_pair_inj ran
          exact ⟨Or.inl answer.symm, rfl, rfl, nofun⟩
      · obtain ⟨_, unblocked, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨answer, rfl⟩ := Library.ok_pair_inj ran
        have same := unblocked_keeps_host_reasm unblocked
        exact ⟨Or.inr answer.symm, same.1, same.2, nofun⟩

/-- Read the native stages for any returned prepare and either answer. -/
theorem native_owed_prepare_expiry {before after : IpState} {now : U64}
    {offer : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (ran : (ipTakes R MB).LayerInst.prepare before now = ok (offer, after)) :
    NativeOwedPrepareExpiry before after now offer := by
  obtain ⟨clock, aged, settled, expired, front, callTime, beforeSettle, settle, expiry, scan,
    read, offered, host, reasm, -⟩ := native_owed_prepare_expiry_fields ran
  exact ⟨clock, aged, settled, expired, front, callTime, beforeSettle.ring, settle, expiry, scan, read,
    offered, host, reasm⟩

#print axioms native_prepare_expire_scan
#print axioms native_owed_prepare_expiry_fields
#print axioms native_owed_prepare_expiry

end StackGlue.Poll
