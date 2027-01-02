import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync

/-! # The probes of a closed window, when the layer below puts a segment off

`Conn::arm_deferred_first` starts the count of the probes, and the log counts from the same time (`windowProbes`). -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersReset

variable {Bf Rn M : Type} {row : conn.Conn Bf Rn} {plan : output.Plan} {now : U64} {a : Agreed} {log : List (Entry M)}

/-- A row whose timer or count may start has no unanswered probe in its log. -/
theorem windowProbes_of_arms (kept : ProbeStall row a log) (why : TcpEffect.ArmsDeferred row plan) :
    windowProbes a log = (0, 0, none) := by
  have since (far : row.retrans.probe_since = seq.FAR) := windowProbes_eq_none (kept.first.trans (ite_eq_left far))
  cases handoff : row.retrans.first_handoff with
  | None => exact (why.first handoff).2.elim (fun zero => windowProbes_eq_none (kept.unprobed handoff zero)) (since ·.2)
  | Deferred => exact since (why.again handoff).2

theorem probing_put_off : TcpEffect.probing (TcpEffect.armDeferredRow row now) = TcpEffect.probing row := rfl

private theorem unprobed_put_off (asks : Asks row) : (TcpEffect.armDeferredRow row now).retrans.probe_ms = 0#u64 :=
  TcpEffect.armDeferredRetrans_unprobed now fun again =>
    not_not.mp fun probed => nomatch again.symm.trans (asks.handoff probed)

/-- The first segment or probe put off starts the count on the row and in the log. -/
theorem windowProbeSync_put_off (kept : WindowProbeSync row a log) (why : TcpEffect.ArmsDeferred row plan)
    (early : now ≠ seq.FAR) (asks : Shut a log → TcpEffect.probing row = true ∧ windowWaits a log = true)
    (y : UInt32) (syn : Bool) :
    WindowProbeSync (TcpEffect.armDeferredRow row now) a (log ++ [.lowerDeferred now.val y syn]) := by
  have fields : probeFields (TcpEffect.armDeferredRow row now) = ((TcpEffect.armDeferredRetrans row now).probe_ms,
      (if TcpLayerRetransmitTimeout.zeroWindow row then now else row.retrans.probe_since), 0#u8, .Deferred,
      row.retrans.probe_owed) := rfl
  have quiet : (TcpEffect.armDeferredRow row now).retrans.r1_advised = false := rfl
  have state : (TcpEffect.armDeferredRow row now).state = row.state := rfl
  have probing := probing_put_off (row := row) (now := now)
  have unprobed (four : HasFourTuple row.state) (up : row.state ≠ .TimeWait) :=
    unprobed_put_off (now := now) (kept.asks four up)
  generalize TcpEffect.armDeferredRow row now = after at fields quiet state probing unprobed ⊢
  simp only [probeFields, Prod.mk.injEq] at fields
  obtain ⟨-, since, count, handoff, owed⟩ := fields
  rw [← state] at unprobed
  refine ⟨fun four up => ⟨fun probes => probing.trans ((kept.asks (state ▸ four) (state ▸ up)).probing (.inr ?_)),
      absurd (unprobed four up)⟩, fun four up => absurd (unprobed four up), fun four up =>
      (kept.told (state ▸ four) (state ▸ up)).snoc (fun _ _ is => by cases is) fun t timeout => by simp [expiry_iff, Expiry] at timeout,
    fun four up shut => ?_, fun four up next => (kept.next (state ▸ four) (state ▸ up) (owed.symm.trans next)).append _⟩
  · exact owed ▸ probes.resolve_left (not_not.mpr (unprobed four up))
  have shut : Shut a log := by rwa [Shut, proj_snoc_lowerDeferred] at shut
  have ⟨probes, waits⟩ := asks shut
  rw [ite_eq_left (TcpEffect.zeroWindow_of_probing probes)] at since
  have counted : windowProbes a (log ++ [.lowerDeferred now.val y syn]) = (0, 0, some now.val) := by
    rw [windowProbes_snoc, windowProbes_of_arms (kept.stall (state ▸ four) (state ▸ up) shut) why]
    simp [waits]
  constructor <;> try rw [counted]
  · exact fun none_ => nomatch handoff.symm.trans none_
  · rw [count]; rfl
  · rw [since, ite_eq_right early]
  · exact fun told => nomatch quiet.symm.trans told
  · exact fun _ three => absurd three (Nat.not_succ_le_zero 2)
  · exact fun _ => probing.trans probes

end TcpLayerTopTimersReset
