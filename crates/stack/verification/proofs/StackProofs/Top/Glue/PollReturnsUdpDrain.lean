import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.SocketUdpDrains
import StackProofs.Acceptance.PublicProfile
import UdpLayer.Top.PullWork

/-! # The drain of UDP's refusals ends

A sync pulls until UDP owes no refusal. Each pull takes the refusal that is owed, and a new one
takes a datagram out of a send queue, so `pullWork` falls and the drain ends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem udp_send_error_drain_returns {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (storage : StackEffect.StorageSliceVec.UdpStorageLaws mem) {n : Usize} (now : U64) {u : Udp UM U P Rows Addr} (table : TableReads mem n u) :
    ∃ reports last, UdpRefusalPulls mem now u reports last ∧ TableReads mem n last ∧ last.send_error = none := by
  generalize size : pullWork mem n now u = k
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    cases owed : u.send_error with
    | none => exact ⟨_, u, .done owed, table, owed⟩
    | some why =>
      obtain ⟨_, next, pull, after, _, less | ⟨rfl, _⟩⟩ :=
        udp_pull_work storage.metas storage.payload storage.rows table now
      · obtain ⟨_, last, rest, done⟩ := ih _ (size ▸ less) after rfl
        exact ⟨_, last, .step owed pull rest, done⟩
      · -- A pull with a refusal owed answers it.
        have ran := (pull_ip_refusal_effect mem u now owed).symm.trans pull
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        cases (Library.ok_pair_inj ran).1

#print axioms udp_send_error_drain_returns

end StackGlue.Poll
