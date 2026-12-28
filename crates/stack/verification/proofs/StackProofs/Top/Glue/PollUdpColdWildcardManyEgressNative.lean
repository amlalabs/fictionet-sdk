import StackProofs.Top.Glue.PollUdpColdWildcardElim
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked
import StackProofs.Top.Glue.PollUdpRetainedSourceHead

/-! # Native `Udp.prepare` and `Udp.emit` on a cold wildcard at the head of its row

Read back from the native runs and the one row's queue; no table relation is
used. `prepare` takes the wildcard when its source check held, and also when it
is still unchecked and the host has a source in its family. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardEgressNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
/-- A `prepare` that answers a SEND took the row the sender selection chose. -/
theorem prepare_chose {mem : memory.Memory UM U P Rows Addr} {n : Usize} {s s1 s' : UdpState}
    {now : U64} {r : Option Usize}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (noError : s.send_error = none) (sel : UdpSelectRun mem n s now s1 r)
    (run : udpPrepare mem s now = ok (some header, s')) :
    ∃ i, r = some i ∧ s' = { s1 with chosen := i } := by
  have hSelect := sel.run
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [noError] at run
  rw [hSelect] at run
  simp only [bind_ok, Std.uncurry_apply_pair] at run
  cases r with
  | none => cases (Prod.mk.inj (Library.ok_inj run)).1
  | some i =>
    refine ⟨i, rfl, ?_⟩
    obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
    cases o with
    | none => cases (Prod.mk.inj (Library.ok_inj run)).1
    | some m =>
      obtain ⟨unspecified, _, run⟩ := Library.bind_ok_inv run
      cases unspecified with
      | true =>
        simp only [↓reduceIte] at run
        unfold Udp.prepare_unspecified at run
        obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
        cases b with
        | false => cases (Prod.mk.inj (Library.ok_inj run)).1
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact (Prod.mk.inj (Library.ok_inj run)).2.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
        cases b with
        | false => cases (Prod.mk.inj (Library.ok_inj run)).1
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact (Prod.mk.inj (Library.ok_inj run)).2.symm

end ColdWildcardEgressNative

end StackGlue.Poll
