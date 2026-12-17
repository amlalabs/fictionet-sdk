import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinary
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalSync

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private theorem filterMap_index {A B : Type} (f : A → Option B) {entries : List A}
    {rank : Nat} {item : B} (read : (entries.filterMap f)[rank]? = some item) :
    ∃ (i : Nat) (entry : A), entries[i]? = some entry ∧ f entry = some item ∧
      (entries.take i |>.filterMap f).length = rank := by
  induction entries generalizing rank with
  | nil => cases read
  | cons head rest ih =>
    cases h : f head with
    | none =>
      obtain ⟨i, entry, at_, data, before⟩ := ih (by simpa [h] using read)
      exact ⟨i + 1, entry, at_, data, by simpa [h] using before⟩
    | some current =>
      cases rank with
      | zero =>
        have matchPacket : current = item := Option.some.inj (by simpa [h] using read)
        exact ⟨0, head, rfl, h.trans (congrArg some matchPacket), rfl⟩
      | succ rank =>
        obtain ⟨i, entry, at_, data, before⟩ := ih (rank := rank) (by simpa [h] using read)
        exact ⟨i + 1, entry, at_, data, by simp [h, before]⟩

/-- A descriptor at physical FIFO index k is ordinary at the rank equal to
the number of ordinary descriptors before it. -/
theorem publicOrdinaryFrom_get_at_rank {entries : List PublicSourceEntry} {slot : Usize}
    {es : List Meta} {k : Nat} {m : Meta} (at_ : es[k]? = some m)
    (ordinary : publicSourceAt entries slot k = false) :
    (publicOrdinaryFrom entries slot 0 es)[(publicOrdinaryFrom entries slot 0 (es.take k)).length]? = some m := by
  obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp at_
  let pre := es.take k
  have length : pre.length = k := by simp [pre, Nat.min_eq_left (Nat.le_of_lt inside)]
  have nativeSplit : es = pre ++ ([m] ++ es.drop (k + 1)) := by
    have split := List.take_append_drop (k + 1) es
    rw [List.take_succ_eq_append_getElem inside, read, List.append_assoc] at split
    exact split.symm
  have ordinarySplit : publicOrdinaryFrom entries slot 0 es =
      publicOrdinaryFrom entries slot 0 pre ++ m :: publicOrdinaryFrom entries slot (k + 1) (es.drop (k + 1)) := by
    calc
      publicOrdinaryFrom entries slot 0 es =
          publicOrdinaryFrom entries slot 0 (pre ++ ([m] ++ es.drop (k + 1))) :=
        congrArg (publicOrdinaryFrom entries slot 0) nativeSplit
      _ = _ := by
        rw [publicOrdinaryFrom_append, length, Nat.zero_add, publicOrdinaryFrom_append, publicOrdinaryFrom_one, ordinary]
        rfl
  change (publicOrdinaryFrom entries slot 0 es)[(publicOrdinaryFrom entries slot 0 pre).length]? = _
  rw [ordinarySplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Recover the ordinary identity of an actual descriptor at a native FIFO
index using the exact tagged witness of this returned state. -/
theorem publicSource_ordinary_rank_ordinal {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {set : Sockets}
    {history : PublicSourceHistory} {ledger : List PublicUdpOrdinalEntry}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState (udpMemOf udp) c₀ facts₀ n set.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    {k : Nat} {m : Meta}
    (inside : slot.val < n.val) (row : (udpRowsOf udp).row set.udp.udp.rows slot = ok (some sock))
    (view : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (read : es[k]? = some m) (ordinary : publicSourceAt history.entries slot k = false) :
    let rank := (publicOrdinaryFrom history.entries slot 0 (es.take k)).length
    ∃ (packet : Udp.Host.PendingSend) (id : Nat) (entry : PublicUdpOrdinalEntry),
      (pendingAtRow slot tagged)[rank]? = some packet ∧
      RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet ∧
      ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
      ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length = rank := by
  obtain ⟨es', met', pay', tx⟩ := (state.body.fifo slot sock inside row).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
  obtain ⟨bounds, recorded⟩ := List.getElem?_eq_some_iff.mp (publicOrdinaryFrom_get_at_rank read ordinary)
  have packetBounds : (publicOrdinaryFrom history.entries slot 0 (es.take k)).length < (pendingAtRow slot tagged).length := by
    rw [← tx.ordinary.length_eq]
    exact bounds
  let rank := (publicOrdinaryFrom history.entries slot 0 (es.take k)).length
  let packet := (pendingAtRow slot tagged)[rank]'packetBounds
  have picked : (pendingAtRow slot tagged)[(publicOrdinaryFrom history.entries slot 0 (es.take k)).length]? =
      some packet := List.getElem?_eq_getElem packetBounds
  have exactMeta := tx.ordinary.get bounds packetBounds
  change RetainedSendOf _ _ _ _ ((publicOrdinaryFrom history.entries slot 0 es)[rank]'bounds) packet at exactMeta
  rw [recorded] at exactMeta
  have projected := picked
  rw [← aligned.ordinary, pendingAtRow, List.filterMap_filterMap] at projected
  obtain ⟨id, entry, orig, selected, priorCount⟩ := filterMap_index (PublicUdpOrdinalEntry.ordinaryAt slot) projected
  exact ⟨packet, id, entry, picked, exactMeta, orig, selected, priorCount⟩

#print axioms publicOrdinaryFrom_get_at_rank
#print axioms publicSource_ordinary_rank_ordinal

end StackGlue.Poll
