import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsentNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads

/-! # Native UDP `prepare` and `deferred` when no cold wildcard is sent

With nothing to send, or with an ordinary packet first on the chosen row, the
queues, the tracked indices and the ordinary run stay. Only the deferral marks
and the sender selection change. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyNoSendFrame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
/-- A `prepare` that answered nothing only forgot the choice after its selection. -/
private theorem prepare_chose_none {mem : memory.Memory UM U P Rows Addr} {n : Usize} {s s1 s' : UdpState}
    {now : U64} {r : Option Usize} (noError : s.send_error = none) (sel : UdpSelectRun mem n s now s1 r)
    (run : udpPrepare mem s now = ok (none, s')) : s' = { s1 with chosen := core.num.Usize.MAX } := by
  have hSelect := sel.run
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [noError] at run
  rw [hSelect] at run
  simp only [bind_ok, Std.uncurry_apply_pair] at run
  cases r with
  | none => exact (Prod.mk.inj (Library.ok_inj run)).2.symm
  | some i =>
    obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
    cases o with
    | none => exact (Prod.mk.inj (Library.ok_inj run)).2.symm
    | some m =>
      obtain ⟨unspecified, _, run⟩ := Library.bind_ok_inv run
      cases unspecified with
      | true =>
        simp only [↓reduceIte] at run
        unfold Udp.prepare_unspecified at run
        obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
        cases b with
        | false => exact (Prod.mk.inj (Library.ok_inj run)).2.symm
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Prod.mk.inj (Library.ok_inj run)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
        cases b with
        | false => exact (Prod.mk.inj (Library.ok_inj run)).2.symm
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Prod.mk.inj (Library.ok_inj run)).1

/-- While a SEND error is owed, `prepare` only forgets the choice. -/
private theorem prepare_of_owed {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (owed : s.send_error ≠ none) (run : udpPrepare mem s now = ok (o, s')) :
    o = none ∧ s' = { s with chosen := core.num.Usize.MAX } := by
  cases hErr : s.send_error with
  | none => exact (owed hErr).elim
  | some _ =>
    simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hErr] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, rfl⟩

end ColdWildcardManyNoSendFrame

end StackGlue.Poll
