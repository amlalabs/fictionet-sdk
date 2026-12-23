import TcpLayer.Lemmas.Refusals.OwedRow
import TcpLayer.Lemmas.Timers.Finished.WakeFarFacts
import TcpLayer.Lemmas.Timers.Quiet.PrepareNoneOnTime
import TcpLayer.Lemmas.Timers.Wake.Step.WakeStep

/-! # The answers to segments PAWS refused, when TCP rests

`prepare` that sends nothing leaves none due at its clock, `wake` comes before the next is due, and a
host that asks for no wake owes none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRefusals

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {s s' : Tcp M Bf Rn Rw Ow}
  {l es : List (CallsEv Msg)} {h h' : List LayerEv}

/-- After a `prepare` that sends nothing, an answer after its clock is still in time. -/
theorem refusalsDue_of_prepared {now : U64} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (now_ : RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es)
      (tcpCookieTags cookieKey) s'.clock.val) :
    RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es)
      (tcpCookieTags cookieKey) (max s.clock.val (callTime now) + 1) := by
  obtain ⟨cs, reads, rows, -, due⟩ := rel'.witness
  exact refusalsDue_of_quiet rel'.clock_inv reads rows due
    (TcpLayerTopTimersQuiet.prepare_none_acks now rel prepared rel'.host_queue rows) now_

/-- The host wakes before an answer is too late. -/
theorem wake_before_refusals (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {w : U64}
    (wake : (tcpTakes mem).LayerInst.wake s = ok w)
    (now_ : RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
      (tcpCookieTags cookieKey) s.clock.val) {t : Nat}
    (late : ¬ RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
      (tcpCookieTags cookieKey) t) : w.val ≠ U64.max ∧ w.val < t := by
  obtain ⟨cs, reads, rows, timed, due⟩ := rel.witness
  obtain ⟨w', wake', quiet⟩ := TcpLayerTopTimersWakeStep.wake_quiet rel.host_queue rows timed
  obtain rfl := Library.ok_inj (wake.symm.trans wake')
  rcases quiet with rfl | quiet
  · refine ⟨by scalar_tac, Nat.pos_of_ne_zero fun zero => late ?_⟩
    exact now_.earlier (by rw [zero]; exact Nat.zero_le _)
  · have not_ (soon : w.val = U64.max ∨ t ≤ w.val) : False :=
      late (refusalsDue_of_quiet rel.clock_inv reads rows due (quiet t soon) now_)
    exact ⟨fun far => not_ (.inl far), Nat.lt_of_not_le fun le => not_ (.inr le)⟩

/-- When `prepare` sends nothing and the host asks for no wake, every answer went. -/
theorem refusalsAnswered_of_rest {now w : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (wake : (tcpTakes mem).LayerInst.wake s' = ok w) (none_ : w.val = U64.max)
    (now_ : RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es)
      (tcpCookieTags cookieKey) s'.clock.val) :
    RefusalsAnswered (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es)
      (tcpCookieTags cookieKey) := by
  obtain ⟨cs, reads, rows, timed, due⟩ := rel'.witness
  have far : w = seq.FAR := UScalar.eq_of_val_eq (none_.trans TcpLayerTopTimersFinished.u64_max_eq_far)
  have released := TcpLayerTopTimersWakeStep.wake_far_no_deferred mem rows rel'.host_queue (far ▸ wake)
  obtain ⟨-, slots⟩ := TcpLayerTopTimersFinished.wake_far_facts mem now w rel prepared rows timed due wake
    none_ released
  exact refusalsAnswered_of_idle rel'.clock_inv reads rows due
    (fun i row slot live => (slots i row slot).not_ready live) now_

end TcpLayerTopRefusals
