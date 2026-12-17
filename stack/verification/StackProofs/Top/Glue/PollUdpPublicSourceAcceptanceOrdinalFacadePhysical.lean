import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryRead

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Preserve the physical FIFO of an original live ordinary ordinal, with
both native queue views and the checked original payload at the same index. -/
theorem PublicUdpOrdinalAlignment.ordinary_ordinal_preserved
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {before : Sockets} {after : UdpSocks} {history : PublicSourceHistory} {ledger : List PublicUdpOrdinalEntry}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (initial : PublicSourceState (udpMemOf udp) c₀ facts₀ n before.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    {id : Nat} {entry : PublicUdpOrdinalEntry} {slot : Usize} {packet : Udp.Host.PendingSend}
    (accepted : ledger[id]? = some entry) (ordinary : entry.ordinaryAt slot = some packet)
    (preserve : ∀ old, (udpRowsOf udp).row before.udp.udp.rows slot = ok (some old) →
      ∃ next, (udpRowsOf udp).row after.udp.rows slot = ok (some next) ∧ next.tx = old.tx ∧
        next.wait_v6 = old.wait_v6) :
    ∃ (old next : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8) (k : Nat) (m : Meta),
      (udpRowsOf udp).row before.udp.udp.rows slot = ok (some old) ∧
      (udpRowsOf udp).row after.udp.rows slot = ok (some next) ∧
      next.tx = old.tx ∧ next.wait_v6 = old.wait_v6 ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst old.tx es met pay ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst next.tx es met pay ∧
      es[k]? = some m ∧ publicSourceAt history.entries slot k = false ∧
      RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet ∧
      (publicOrdinaryFrom history.entries slot 0 (es.take k)).length =
        ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length := by
  obtain ⟨old, es, met, pay, k, m, _, row, view, atNative, classification, bytes, count, _⟩ :=
    aligned.ordinary_ordinal_native_read initial accepted ordinary
  obtain ⟨next, reached, tx, wait⟩ := preserve old row
  exact ⟨old, next, es, met, pay, k, m, row, reached, tx, wait, view, by rw [tx]; exact view,
    atNative, classification, bytes, count⟩

#print axioms PublicUdpOrdinalAlignment.ordinary_ordinal_preserved

end StackGlue.Poll
