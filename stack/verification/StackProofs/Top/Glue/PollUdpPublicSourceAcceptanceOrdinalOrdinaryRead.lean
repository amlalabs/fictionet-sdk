import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryDistinct

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private theorem filterMap_at_original_index {A B : Type} (read : A → Option B)
    {xs : List A} {id : Nat} {entry : A} {packet : B}
    (atId : xs[id]? = some entry) (chosen : read entry = some packet) :
    (xs.filterMap read)[((xs.take id).filterMap read).length]? = some packet := by
  induction xs generalizing id with
  | nil => simp at atId
  | cons head rest ih =>
    cases id with
    | zero =>
      obtain rfl : head = entry := Option.some.inj atId
      simp [chosen]
    | succ id =>
      have tail := ih (id := id) atId
      cases current : read head <;> simpa [List.filterMap_cons, current] using tail

/-- Read a physical FIFO position for a descriptor already selected by its
ordinary rank, with the exact count of earlier ordinary descriptors. -/
theorem publicOrdinaryFrom_rank_position {entries : List PublicSourceEntry} {slot : Usize}
    {es : List Meta} {start rank : Nat} {m : Meta}
    (read : (publicOrdinaryFrom entries slot start es)[rank]? = some m) :
    ∃ i, es[i]? = some m ∧ publicSourceAt entries slot (start + i) = false ∧
      (publicOrdinaryFrom entries slot start (es.take i)).length = rank := by
  induction es generalizing start rank with
  | nil => simp [publicOrdinaryFrom] at read
  | cons head tail ih =>
    have appended : publicOrdinaryFrom entries slot start (head :: tail) =
        publicOrdinaryFrom entries slot start [head] ++ publicOrdinaryFrom entries slot (start + 1) tail := by
      exact publicOrdinaryFrom_append entries slot start [head] tail
    rw [appended, publicOrdinaryFrom_one] at read
    cases tracked : publicSourceAt entries slot start with
    | false =>
      simp only [tracked, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at read
      cases rank with
      | zero =>
        obtain rfl : head = m := Option.some.inj read
        exact ⟨0, rfl, by simpa using tracked, rfl⟩
      | succ rank =>
        obtain ⟨i, found, belongs, count⟩ := ih (start := start + 1) (rank := rank) read
        refine ⟨i + 1, found, by rwa [show start + (i + 1) = (start + 1) + i by omega], ?_⟩
        change (publicOrdinaryFrom entries slot start ([head] ++ tail.take i)).length = rank + 1
        rw [publicOrdinaryFrom_append, publicOrdinaryFrom_one, tracked]
        simp [count]
    | true =>
      simp only [tracked, ↓reduceIte, List.nil_append] at read
      obtain ⟨i, found, belongs, count⟩ := ih (start := start + 1) read
      refine ⟨i + 1, found, by rwa [show start + (i + 1) = (start + 1) + i by omega], ?_⟩
      change (publicOrdinaryFrom entries slot start ([head] ++ tail.take i)).length = rank
      rw [publicOrdinaryFrom_append, publicOrdinaryFrom_one, tracked]
      simpa using count

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Read the native occupied row, physical FIFO position, descriptor and bytes
of a live ordinary acceptance by its original ledger ID. -/
theorem PublicUdpOrdinalAlignment.ordinary_ordinal_native_read
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {ss : Sockets} {history : PublicSourceHistory} {ledger : List PublicUdpOrdinalEntry}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    (state : PublicSourceState (udpMemOf udp) c₀ facts₀ n ss.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    {id : Nat} {entry : PublicUdpOrdinalEntry} {slot : Usize} {packet : Udp.Host.PendingSend}
    (accepted : ledger[id]? = some entry) (ordinary : entry.ordinaryAt slot = some packet) :
    ∃ (sock : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8) (k : Nat) (m : Meta),
      slot.val < n.val ∧ (udpRowsOf udp).row ss.udp.udp.rows slot = ok (some sock) ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
      es[k]? = some m ∧ publicSourceAt history.entries slot k = false ∧
      RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet ∧
      (publicOrdinaryFrom history.entries slot 0 (es.take k)).length =
        ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length ∧
      ∀ (j : Nat) (other : Meta), es[j]? = some other → publicSourceAt history.entries slot j = false →
        (publicOrdinaryFrom history.entries slot 0 (es.take j)).length =
          ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length → k = j := by
  have kind : entry.ordinaryEntry = some (slot, packet) := by
    unfold PublicUdpOrdinalEntry.ordinaryAt at ordinary
    cases read : entry.ordinaryEntry with
    | none => simp [read] at ordinary
    | some data =>
      rw [read] at ordinary
      rcases data with ⟨i, pkt⟩
      by_cases here : i = slot
      · subst i
        obtain rfl : pkt = packet := by simpa using ordinary
        rfl
      · simp [here] at ordinary
  have present : (slot, packet) ∈ tagged := by
    rw [← aligned.ordinary]
    exact List.mem_filterMap.mpr ⟨entry, List.mem_iff_getElem?.mpr ⟨id, accepted⟩, kind⟩
  obtain ⟨inside, sock, row⟩ := state.body.tagPresent (slot, packet) present
  obtain ⟨es, met, pay, tx⟩ := (state.body.fifo slot sock inside row).tx
  let rank := ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length
  have pending : (pendingAtRow slot tagged)[rank]? = some packet := by
    rw [← aligned.ordinary, pendingAtRow, List.filterMap_filterMap]
    exact filterMap_at_original_index _ accepted ordinary
  obtain ⟨packetBound, exactPacket⟩ := List.getElem?_eq_some_iff.mp pending
  have metadataBound : rank < (publicOrdinaryFrom history.entries slot 0 es).length := by
    rw [tx.ordinary.length_eq]
    exact packetBound
  let m := (publicOrdinaryFrom history.entries slot 0 es)[rank]'metadataBound
  have actualMeta : (publicOrdinaryFrom history.entries slot 0 es)[rank]? = some m :=
    List.getElem?_eq_getElem metadataBound
  obtain ⟨k, descriptor, classification, priorCount⟩ := publicOrdinaryFrom_rank_position actualMeta
  have retained := tx.ordinary.get metadataBound packetBound
  change RetainedSendOf _ _ _ _ m ((pendingAtRow slot tagged)[rank]'packetBound) at retained
  rw [exactPacket] at retained
  have nativeOrdinary : publicSourceAt history.entries slot k = false := by simpa using classification
  refine ⟨sock, es, met, pay, k, m, inside, row, tx.view, descriptor, nativeOrdinary, retained, priorCount, ?_⟩
  intro j other read ordinary' count'
  exact (publicOrdinary_native_rank_unique (mem := udpMemOf udp)
    row row tx.view tx.view descriptor read nativeOrdinary ordinary' accepted accepted ordinary ordinary
    priorCount.symm count'.symm).2

#print axioms publicOrdinaryFrom_rank_position
#print axioms PublicUdpOrdinalAlignment.ordinary_ordinal_native_read

end StackGlue.Poll
