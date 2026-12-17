import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryRank

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private theorem filterMap_rank_unique {A B : Type} (f : A → Option B) {xs : List A}
    {i j : Nat} {a b : A} (left : xs[i]? = some a) (right : xs[j]? = some b)
    (readA : (f a).isSome = true) (readB : (f b).isSome = true)
    (count : ((xs.take i).filterMap f).length = ((xs.take j).filterMap f).length) : i = j := by
  induction xs generalizing i j with
  | nil => simp at left
  | cons head rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have h : head = a := Option.some.inj left
        cases first : f head with
        | none => simp [← h, first] at readA
        | some value => simp [first] at count
    | succ i =>
      cases j with
      | zero =>
        have h : head = b := Option.some.inj right
        cases first : f head with
        | none => simp [← h, first] at readB
        | some value => simp [first] at count
      | succ j =>
        apply congrArg Nat.succ (ih left right ?_)
        cases first : f head <;> simpa [first] using count

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Native synchronization removes this exact ordinary acceptance occurrence
from the original row, including when two accepted datagrams have identical bytes. -/
theorem PublicSourceSynced.ordinary_drop_ordinal
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory}
    {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState (udpMemOf udp) c₀ facts₀ n ss.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    {k : Nat} {d : PublicSourceDrop}
    (inside : slot.val < n.val) (row : (udpRowsOf udp).row ss.udp.udp.rows slot = ok (some sock))
    (view : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (dropped : (publicSourceDropsAt (pre ++ post) slot)[k]? = some d) (ordinary : d.occ = none) :
    let rank := (publicOrdinaryFrom history.entries slot 0 (es.take k)).length
    d.slot = slot ∧ d.pos = k ∧ es[k]? = some d.entry ∧
    ∃ (packet : Udp.Host.PendingSend) (id : Nat) (entry : PublicUdpOrdinalEntry),
      (pendingAtRow slot tagged)[rank]? = some packet ∧
      RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val d.entry packet ∧
      ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
      ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length = rank ∧
      ∀ (j : Nat) (other : PublicUdpOrdinalEntry), ledger[j]? = some other →
        (other.ordinaryAt slot).isSome = true →
        ((ledger.take j).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length = rank → id = j := by
  obtain ⟨sameSlot, sameRank, classification⟩ := synced.drop_original_position dropped
  have origin : publicSourceAt history.entries slot k = false := by
    rw [← publicSourceOccAt_isSome, ← classification, ordinary]
    rfl
  obtain ⟨_, left, _, _, _, split, _⟩ := synced.table.row slot sock es met pay row view
  have metadata :
      (coldWildcardDropsAt ((pre ++ post).map fun d' => ⟨d'.slot, d'.entry, none, d'.report⟩) slot).map
        (·.entry) = (publicSourceDropsAt (pre ++ post) slot).map (·.entry) := by
    simp only [coldWildcardDropsAt, publicSourceDropsAt, List.filter_map, List.map_map, Function.comp_def]
  rw [metadata] at split
  have atMeta : es[k]? = some d.entry := by
    have within : k < ((publicSourceDropsAt (pre ++ post) slot).map (·.entry)).length := by
      simpa using (List.getElem?_eq_some_iff.mp dropped).1
    rw [split, List.getElem?_append_left within, List.getElem?_map, dropped]
    rfl
  obtain ⟨packet, id, entry, read, retained, accepted, packetAt, count⟩ :=
    publicSource_ordinary_rank_ordinal state aligned inside row view atMeta origin
  exact ⟨sameSlot, sameRank, atMeta, packet, id, entry, read, retained, accepted, packetAt, count,
    fun j other accepted' ordinary' count' => filterMap_rank_unique _ accepted accepted'
      (by simp [packetAt]) ordinary' (count.trans count'.symm)⟩

#print axioms PublicSourceSynced.ordinary_drop_ordinal

end StackGlue.Poll
