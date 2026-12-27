import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState

/-! # New size limits. An entry that does not fit them stays queued -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Sizes

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem PublicSourceBody.with_sizes {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (z4 z6 : Usize) :
    PublicSourceBody mem { c with z4 := z4, z6 := z6 } { s with size4_max := z4, size6_max := z6 } q ups n tagged
      entries lookups refusal :=
  { b with
    config := ⟨b.config.source4, b.config.source6, rfl, rfl, b.config.addresses, { b.config.cfg_ok with }⟩
    boot := ⟨b.boot.mode, fun p => by
        rw [b.boot.ports p]
        constructor <;> rintro ⟨i, sock, hb, hp⟩ <;>
          exact ⟨i, sock, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hb.boot⟩, hp⟩,
      b.boot.acquiring⟩
    queuedPhase := fun e he => by
      have old := b.queuedPhase e he
      cases e <;> exact old
    report := b.report
    fifo := fun i sock hi hR => by
      obtain ⟨handle, ⟨esR, metR, payR, rx⟩, es, met, pay, tx⟩ := b.fifo i sock hi hR
      exact ⟨handle, ⟨esR, metR, payR, ⟨rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩⟩,
        es, met, pay, tx.view, tx.cap, tx.tracked, tx.ordinary.imp fun _ _ sent => sent.with_sizes, tx.plain, tx.packed⟩ }

end Sizes

end StackGlue.Poll
