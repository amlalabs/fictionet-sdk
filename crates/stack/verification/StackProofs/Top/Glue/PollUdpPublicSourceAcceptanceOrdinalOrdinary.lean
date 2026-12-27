import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinals

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicUdpOrdinalEntry.ordinaryAt (slot : Usize) (entry : PublicUdpOrdinalEntry) :
    Option Udp.Host.PendingSend :=
  entry.ordinaryEntry.bind fun p => if p.1 = slot then some p.2 else none

private theorem head_filterMap_id {A B : Type} (f : A → Option B) {l : List A} {b : B}
    (found : (l.filterMap f).head? = some b) :
    ∃ (i : Nat) (entry : A), l[i]? = some entry ∧ f entry = some b ∧
      ∀ (j : Nat) (earlier : A), j < i → l[j]? = some earlier → f earlier = none := by
  induction l with
  | nil => cases found
  | cons entry rest ih =>
    cases h : f entry with
    | none =>
      obtain ⟨i, selected, read, selectedPacket, prior⟩ := ih (by simpa [h] using found)
      refine ⟨i + 1, selected, read, selectedPacket, ?_⟩
      intro j earlier before readBefore
      cases j with
      | zero => obtain rfl : entry = earlier := Option.some.inj readBefore; exact h
      | succ j => exact prior j earlier (Nat.lt_of_succ_lt_succ before) readBefore
    | some packet =>
      have samePacket : packet = b := Option.some.inj (by simpa [h] using found)
      exact ⟨0, entry, rfl, h.trans (congrArg some samePacket), fun _ _ before => (Nat.not_lt_zero _ before).elim⟩

theorem PublicUdpOrdinalAlignment.ordinary_head_id {ledger : List PublicUdpOrdinalEntry}
    {history : PublicSourceHistory} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {packet : Udp.Host.PendingSend} (first : (pendingAtRow slot tagged).head? = some packet) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧
      entry.ordinaryAt slot = some packet ∧
      ∀ (j : Nat) (earlier : PublicUdpOrdinalEntry),
        j < id → ledger[j]? = some earlier → earlier.ordinaryAt slot = none := by
  rw [← aligned.ordinary, pendingAtRow, List.filterMap_filterMap] at first
  exact head_filterMap_id (PublicUdpOrdinalEntry.ordinaryAt slot) first

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Read the actual native head at FIFO zero, its matched ordinary model packet,
and the original ordinal of the first ordinary acceptance still on that row. -/
theorem publicSource_ordinary_head_ordinal {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {set : Sockets}
    {history : PublicSourceHistory} {ledger : List PublicUdpOrdinalEntry}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState (udpMemOf udp) c₀ facts₀ n set.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged) {slot : Usize} {sock : Socket U P}
    (inside : slot.val < n.val) (row : (udpRowsOf udp).row set.udp.udp.rows slot = ok (some sock))
    (nonempty : sock.tx.len ≠ 0#usize) (ordinary : publicSourceAt history.entries slot 0 = false) :
    ∃ (es : List Meta) (met : Slice Meta) (pay : Slice U8) (head : Meta)
      (packet : Udp.Host.PendingSend) (id : Nat) (entry : PublicUdpOrdinalEntry),
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
      es[0]? = some head ∧ (pendingAtRow slot tagged).head? = some packet ∧
      RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val head packet ∧
      ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
      ∀ (j : Nat) (earlier : PublicUdpOrdinalEntry),
        j < id → ledger[j]? = some earlier → earlier.ordinaryAt slot = none := by
  obtain ⟨es, met, pay, tx⟩ := (state.body.fifo slot sock inside row).tx
  have heads := state.body.heads slot sock inside row nonempty
  rw [ordinary] at heads
  obtain ⟨packet, first, _⟩ := heads
  obtain ⟨id, entry, read, selected, earlier⟩ := aligned.ordinary_head_id first
  have covers := tx.ordinary
  cases es with
  | nil =>
    cases h : pendingAtRow slot tagged with
    | nil => rw [h] at first; cases first
    | cons => rw [h] at covers; cases covers
  | cons head rest =>
    change List.Forall₂ _ (publicOrdinaryFrom history.entries slot 0 ([head] ++ rest)) _ at covers
    rw [publicOrdinaryFrom_append, publicOrdinaryFrom_one, ordinary] at covers
    cases h : pendingAtRow slot tagged with
    | nil => rw [h] at first; cases first
    | cons front others =>
      have eq : front = packet := Option.some.inj (by simpa [h] using first)
      subst front
      rw [h] at covers
      exact ⟨head :: rest, met, pay, head, packet, id, entry, tx.view, rfl, rfl,
        (List.forall₂_cons.mp covers).1, read, selected, earlier⟩

#print axioms PublicUdpOrdinalAlignment.ordinary_head_id
#print axioms publicSource_ordinary_head_ordinal

end StackGlue.Poll
