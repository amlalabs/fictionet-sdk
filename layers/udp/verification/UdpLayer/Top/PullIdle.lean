import UdpLayer.Effect.Pull
import UdpLayer.Inv.Sim

/-! # A UDP pull with no refusal owed

It selects a row, and either leaves every queue as it was or calls `Udp::unsendable` on the selected
head. The statement names native calls only. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

abbrev udpPull (mem : memory.Memory UM U P Rows Addr) :=
  (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    mem).pull

/-- The sender selection `prepare` and `pull` share. -/
abbrev udpSelectSender (mem : memory.Memory UM U P Rows Addr) (s : UdpState) (now : U64) :
    Result (UdpState × Option Usize) :=
  if s.deferred_at = core.num.U64.MAX then do
    let at1 ← Udp.next_sender mem s
    ok (s, at1)
  else do
    let (at1, u2) ← Udp.next_sender_maybe_deferred mem s now
    ok (u2, at1)

/-- `Udp::pull` with no SEND error waiting: it selects a sender, then leaves the
selected head alone, sendable as it stands, or calls `Udp::unsendable` on it. -/
theorem udpPull_idle_cases {mem : memory.Memory UM U P Rows Addr}
    {s s' : UdpState} {now : U64} {ans : fictionet_core.layer.Pulled Ab}
    (idle : s.send_error = none) (run : udpPull mem s now = ok (ans, s')) :
    ∃ s1 o, udpSelectSender mem s now = ok (s1, o) ∧
      ((ans = .Nothing ∧ s' = s1 ∧ ∀ at_ m, o = some at_ → Udp.first mem s1 at_ = ok (some m) →
          unspecified_source mem m s1.bootstrap = ok false → Udp.sendable mem s1 m = ok true) ∨
       ∃ at_ m, o = some at_ ∧ Udp.first mem s1 at_ = ok (some m) ∧
          (unspecified_source mem m s1.bootstrap = ok false → Udp.sendable mem s1 m = ok false) ∧
          Udp.unsendable mem s1 at_ now = ok (ans, s')) := by
  cases pulls_of_pull mem run with
  | owed owes => cases idle.symm.trans owes
  | idle _ turn => exact ⟨_, _, turn.select mem, .inl ⟨rfl, rfl, fun _ _ h => by cases h⟩⟩
  | empty _ turn first =>
    refine ⟨_, _, turn.select mem, .inl ⟨rfl, rfl, fun at' m h hm => ?_⟩⟩
    obtain rfl := Option.some.inj h
    cases Library.ok_inj (first.symm.trans hm)
  | ready _ turn first can =>
    refine ⟨_, _, turn.select mem, .inl ⟨rfl, rfl, fun at' m h hm own => ?_⟩⟩
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans hm))
    cases can with
    | acquiring source _ => cases Library.ok_inj (source.symm.trans own)
    | sourced _ sendable => exact sendable
  | judged _ turn first cannot verdict =>
    refine ⟨_, _, turn.select mem, .inr ⟨_, _, rfl, first, fun own => ?_, unsendable_of_run mem verdict⟩⟩
    cases cannot with
    | acquiring source _ => cases Library.ok_inj (source.symm.trans own)
    | sourced _ sendable => exact sendable

#print axioms udpPull_idle_cases

end UdpLayerTop
